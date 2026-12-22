/-!
EXT-SUPPORT: EXT-004 — the material graph programs of LightRT's spectral path tracer.

`spt_graph.c` turns a MaterialX graph into a list of values (each an operation on earlier values)
and then into register instructions, which `spt_graph.h`, its CUDA build and `vk/spt_graph.comp`
run. This module models both forms and a checker that compares them:

* `evalGraph` evaluates the values, `runWords` runs the instruction words;
* `check` walks the two together and tracks which value each register holds;
* `check_sound`: a program that passes writes what its graph says, whatever the operations compute.

The compiler itself is not modelled: `Check/GraphProgram.lean` runs `check` on its output. Not
covered: the step from MaterialX nodes to values, rounding, and the C and GLSL code of the
operations, which are tested against the node vectors and LightRT's evaluator.
-/
namespace MtlxSpec.GraphProgram
set_option autoImplicit false

/-- SPEC: LightRT spt_graph_ops.h — what an operation is, apart from its operands: opcode, `ext`,
`imm`, and the first texel for the texture operations. -/
structure Tag where
  (op ext imm texel : Nat)
deriving DecidableEq, Repr

/-- The bits of a vec4 constant. -/
abbrev Bits := Nat × Nat × Nat × Nat

/-- An operand of a value: the value it reads, its second half (the upper coefficients of a spectral
texel), and whether lane x fills all lanes. -/
structure Src where
  (id : Nat) (second splat : Bool)
deriving DecidableEq, Repr

inductive Val
  | const (c : Bits)
  | op (t : Tag) (args : List Src)
deriving DecidableEq, Repr

/-- What the operations compute, left open: `α` is a vec4. Every operation returns two results; only
`TEXS` uses the second. `fn` also stands for the hit, the textures and the constant pool. -/
structure Sem (α : Type) where
  const : Bits → α
  splat : α → α
  fn : Tag → List α → α × α

def isOut (op : Nat) : Bool := 60 ≤ op

/-- SPEC: LightRT spt_graph_ops.h SPT_G_TEXS — writes `dst` and `dst + 1`. -/
def isPair (op : Nat) : Bool := op == 52

section
variable {α : Type}

def upd {β : Type} (f : Nat → β) (i : Nat) (v : β) : Nat → β := fun j => if j = i then v else f j

def half (second : Bool) (p : α × α) : α := if second then p.2 else p.1
def splatIf (S : Sem α) (b : Bool) (x : α) : α := if b then S.splat x else x

/-! ### The value graph -/

def readSrc (S : Sem α) (env : Nat → α × α) (s : Src) : α := splatIf S s.splat (half s.second (env s.id))

/-- The results a graph writes, in order: each output operation with its operands. Value `i` is the
`i`-th element of the list. -/
def evalFrom (S : Sem α) : Nat → (Nat → α × α) → List Val → List (Tag × List α)
  | _, _, [] => []
  | i, env, .const c :: vs => evalFrom S (i+1) (upd env i (S.const c, S.const c)) vs
  | i, env, .op t args :: vs =>
    let a := args.map (readSrc S env)
    if isOut t.op then (t, a) :: evalFrom S (i+1) env vs
    else evalFrom S (i+1) (upd env i (S.fn t a)) vs

def evalGraph (S : Sem α) (d : α × α) (vs : List Val) : List (Tag × List α) :=
  evalFrom S 0 (fun _ => d) vs

/-! ### The register program -/

structure Operand where
  (const splat : Bool) (index : Nat)
deriving DecidableEq, Repr

structure Instr where
  (tag : Tag) (dst : Nat) (args : List Operand)
deriving DecidableEq, Repr

/-- SPEC: LightRT spt_graph.h spt_g_src — bit 15 selects the constants, bit 14 splats lane x. -/
def decodeOperand (s : Nat) : Operand :=
  let c := s / 32768 % 2 == 1
  ⟨c, s / 16384 % 2 == 1, if c then s % 16384 else s % 32⟩

/-- SPEC: LightRT spt_graph.h spt_g_run — how many operands an operation reads. -/
def arity (op : Nat) : Nat :=
  if op = 0 then 0
  else if op ≤ 8 then 2        -- ADD SUB MUL DIV MIN MAX POW ATAN2
  else if op ≤ 21 then 1       -- SIN .. ROUND
  else if op ≤ 24 then 4       -- SELGT SELGE SELEQ
  else if op ≤ 27 then 3       -- CLAMP MIX LERP
  else match op with
    | 32 | 33 => 2             -- DOT CROSS
    | 34 => 1                  -- SWIZ
    | 35 => 4                  -- PACK
    | 36 | 37 | 40 | 41 => 1   -- RGB2HSV HSV2RGB NOISE2 NOISE3
    | 42 | 43 => 4             -- FRACT2 FRACT3
    | 44 | 45 => 1             -- CELL2 CELL3
    | 46 | 51 | 53 => 2        -- WORLEY TEX NORMALMAP
    | 52 | 60 | 61 => 1        -- TEXS OUT OUTRGB
    | 62 => 2                  -- OUTS8
    | _ => 0                   -- GEOM OUTTAB

/-- SPEC: LightRT spt_graph_ops.h — the four words of an instruction. -/
def decode (w : Bits) : Instr :=
  let (w0, w1, w2, w3) := w
  let op := w0 % 256
  let tex := op == 51 || op == 52
  { tag := ⟨op, w0 / 65536, w3, if tex then w2 else 0⟩
    dst := w0 / 256 % 32
    args := ([w1 % 65536, w1 / 65536, w2 % 65536, w2 / 65536].take (arity op)).map decodeOperand }

def readOperand (S : Sem α) (pool : List Bits) (regs : Nat → α) (o : Operand) : α :=
  splatIf S o.splat (if o.const then S.const (pool.getD o.index (0, 0, 0, 0)) else regs o.index)

def run (S : Sem α) (pool : List Bits) : (Nat → α) → List Instr → List (Tag × List α)
  | _, [] => []
  | regs, i :: is =>
    let a := i.args.map (readOperand S pool regs)
    if isOut i.tag.op then (i.tag, a) :: run S pool regs is
    else
      let r := S.fn i.tag a
      let regs1 := upd regs i.dst r.1
      run S pool (if isPair i.tag.op then upd regs1 ((i.dst + 1) % 32) r.2 else regs1) is

def runWords (S : Sem α) (pool : List Bits) (regs : Nat → α) (code : List Bits) : List (Tag × List α) :=
  run S pool regs (code.map decode)

end

/-! ### The checker -/

/-- Which value (and which half) each register holds, and the constants among the values. -/
structure Known where
  (reg : Nat → Option (Nat × Bool)) (con : Nat → Option Bits)

def argOk (pool : List Bits) (k : Known) (s : Src) (o : Operand) : Bool :=
  s.splat == o.splat &&
    if o.const then
      match k.con s.id, pool[o.index]? with
      | some c, some c' => c == c'
      | _, _ => false
    else k.reg o.index == some (s.id, s.second)

def argsOk (pool : List Bits) (k : Known) : List Src → List Operand → Bool
  | [], [] => true
  | s :: ss, o :: os => argOk pool k s o && argsOk pool k ss os
  | _, _ => false

/-- The registers after value `i` was written by an instruction. -/
def Known.write (k : Known) (i : Nat) (ins : Instr) : Known :=
  let r := upd k.reg ins.dst (some (i, false))
  { k with reg := if isPair ins.tag.op then upd r ((ins.dst + 1) % 32) (some (i, true)) else r }

/-- A value that is not an output may have no instruction; everything else must match in order. -/
def checkFrom (pool : List Bits) : Nat → Known → List Val → List Instr → Bool
  | _, _, [], is => is.isEmpty
  | i, k, .const c :: vs, is => checkFrom pool (i+1) { k with con := upd k.con i (some c) } vs is
  | _, _, .op t _ :: vs, [] => !isOut t.op && vs.all fun
      | .const _ => true
      | .op t _ => !isOut t.op
  | i, k, .op t args :: vs, ins :: is =>
    if ins.tag = t ∧ argsOk pool k args ins.args = true then
      checkFrom pool (i+1) (if isOut t.op then k else k.write i ins) vs is
    else !isOut t.op && checkFrom pool (i+1) k vs (ins :: is)

def check (pool : List Bits) (vs : List Val) (code : List Bits) : Bool :=
  checkFrom pool 0 ⟨fun _ => none, fun _ => none⟩ vs (code.map decode)

/-! ### Soundness -/

section
variable {α : Type}

/-- The registers and constants hold what the checker believes, about values before `i` only. -/
structure Agree (S : Sem α) (i : Nat) (k : Known) (env : Nat → α × α) (regs : Nat → α) : Prop where
  reg : ∀ r j b, k.reg r = some (j, b) → j < i ∧ regs r = half b (env j)
  con : ∀ j c, k.con j = some c → j < i ∧ env j = (S.const c, S.const c)

theorem upd_ne {β : Type} (f : Nat → β) {i j : Nat} (v : β) (h : j < i) : upd f i v j = f j := by
  simp [upd, Nat.ne_of_lt h]

theorem upd_self {β : Type} (f : Nat → β) (i : Nat) (v : β) : upd f i v i = v := by simp [upd]

/-- A value that no register holds changes nothing. -/
theorem Agree.skip {S : Sem α} {i : Nat} {k : Known} {env : Nat → α × α} {regs : Nat → α}
    (h : Agree S i k env regs) (v : α × α) : Agree S (i+1) k (upd env i v) regs := by
  constructor
  · intro r j b hr
    obtain ⟨hj, e⟩ := h.reg r j b hr
    exact ⟨Nat.lt_succ_of_lt hj, by rw [upd_ne env v hj]; exact e⟩
  · intro j c hc
    obtain ⟨hj, e⟩ := h.con j c hc
    exact ⟨Nat.lt_succ_of_lt hj, by rw [upd_ne env v hj]; exact e⟩

theorem Agree.const {S : Sem α} {i : Nat} {k : Known} {env : Nat → α × α} {regs : Nat → α}
    (h : Agree S i k env regs) (c : Bits) :
    Agree S (i+1) { k with con := upd k.con i (some c) } (upd env i (S.const c, S.const c)) regs := by
  have h' := h.skip (S.const c, S.const c)
  refine ⟨h'.reg, fun j d hd => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [upd_self, Option.some.injEq] at hd
    subst hd
    exact ⟨Nat.lt_succ_self _, upd_self ..⟩
  · exact h'.con j d (by simpa [upd, hj] using hd)

/-- Storing half `b` of value `i` in register `r`. -/
theorem Agree.store {S : Sem α} {i : Nat} {k : Known} {env : Nat → α × α} {regs : Nat → α}
    (h : Agree S (i+1) k env regs) (r : Nat) (b : Bool) :
    Agree S (i+1) { k with reg := upd k.reg r (some (i, b)) } env (upd regs r (half b (env i))) := by
  refine ⟨fun q j d hq => ?_, h.con⟩
  by_cases hr : q = r
  · subst hr
    simp only [upd_self, Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨Nat.lt_succ_self _, upd_self ..⟩
  · have := h.reg q j d (by simpa [upd, hr] using hq)
    simpa [upd, hr] using this

theorem Agree.write {S : Sem α} {i : Nat} {k : Known} {env : Nat → α × α} {regs : Nat → α}
    (h : Agree S i k env regs) (ins : Instr) (v : α × α) :
    Agree S (i+1) (k.write i ins) (upd env i v)
      (if isPair ins.tag.op then upd (upd regs ins.dst v.1) ((ins.dst + 1) % 32) v.2
       else upd regs ins.dst v.1) := by
  have h1 := (h.skip v).store ins.dst false
  simp only [upd_self, half] at h1
  by_cases hp : isPair ins.tag.op = true
  · have h2 := h1.store ((ins.dst + 1) % 32) true
    simp only [upd_self, half] at h2
    simpa [Known.write, hp] using h2
  · simpa [Known.write, hp] using h1

theorem argOk_sound {S : Sem α} {i : Nat} {k : Known} {env : Nat → α × α} {regs : Nat → α}
    (h : Agree S i k env regs) {pool : List Bits} {s : Src} {o : Operand} (ok : argOk pool k s o = true) :
    readOperand S pool regs o = readSrc S env s := by
  unfold argOk at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨hs, ok⟩ := ok
  have hs : s.splat = o.splat := by simpa using hs
  unfold readOperand readSrc
  rw [hs]
  congr 1
  by_cases hc : o.const = true
  · simp only [hc, ite_true] at ok ⊢
    split at ok
    · rename_i c c' h1 h2
      have : c = c' := by simpa using ok
      subst this
      rw [List.getD_eq_getElem?_getD, h2, (h.con _ _ h1).2]
      cases s.second <;> rfl
    · exact absurd ok (by simp)
  · simp only [hc] at ok ⊢
    have ok : k.reg o.index = some (s.id, s.second) := by simpa using ok
    simpa using (h.reg _ _ _ ok).2

theorem argsOk_sound {S : Sem α} {i : Nat} {k : Known} {env : Nat → α × α} {regs : Nat → α}
    (h : Agree S i k env regs) {pool : List Bits} :
    ∀ (ss : List Src) (os : List Operand), argsOk pool k ss os = true →
      os.map (readOperand S pool regs) = ss.map (readSrc S env)
  | [], [], _ => rfl
  | [], _ :: _, ok => by simp [argsOk] at ok
  | _ :: _, [], ok => by simp [argsOk] at ok
  | s :: ss, o :: os, ok => by
    simp only [argsOk, Bool.and_eq_true] at ok
    simp only [List.map_cons, argOk_sound h ok.1, argsOk_sound h ss os ok.2]

theorem evalFrom_silent (S : Sem α) : ∀ (vs : List Val) (i : Nat) (env : Nat → α × α),
    (vs.all fun | .const _ => true | .op t _ => !isOut t.op) = true → evalFrom S i env vs = []
  | [], _, _, _ => rfl
  | .const c :: vs, i, env, h => by
    simp only [List.all_cons, Bool.true_and] at h
    exact evalFrom_silent S vs _ _ h
  | .op t a :: vs, i, env, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [evalFrom, h.1]
    exact evalFrom_silent S vs _ _ h.2

theorem checkFrom_sound (S : Sem α) (pool : List Bits) :
    ∀ (vs : List Val) (i : Nat) (k : Known) (env : Nat → α × α) (regs : Nat → α) (is : List Instr),
      Agree S i k env regs → checkFrom pool i k vs is = true → run S pool regs is = evalFrom S i env vs
  | [], _, _, _, _, is, _, ok => by
    have : is = [] := by simpa [checkFrom] using ok
    subst this; rfl
  | .const c :: vs, i, k, env, regs, is, h, ok => by
    simp only [checkFrom] at ok
    exact checkFrom_sound S pool vs _ _ _ _ is (h.const c) ok
  | .op t args :: vs, i, k, env, regs, [], h, ok => by
    simp only [checkFrom, Bool.and_eq_true, Bool.not_eq_true'] at ok
    simp only [evalFrom, ok.1]
    exact (evalFrom_silent S vs _ _ ok.2).symm
  | .op t args :: vs, i, k, env, regs, ins :: is, h, ok => by
    simp only [checkFrom] at ok
    split at ok
    · rename_i hm
      obtain ⟨rfl, ha⟩ := hm
      have e := argsOk_sound h args ins.args ha
      simp only [run, evalFrom, e]
      by_cases ho : isOut ins.tag.op = true
      · simp only [ho, ite_true] at ok ⊢
        rw [checkFrom_sound S pool vs (i+1) k env regs is
          ⟨fun r j b hr => ⟨Nat.lt_succ_of_lt (h.reg r j b hr).1, (h.reg r j b hr).2⟩,
           fun j c hc => ⟨Nat.lt_succ_of_lt (h.con j c hc).1, (h.con j c hc).2⟩⟩ ok]
      · simp only [ho] at ok ⊢
        exact checkFrom_sound S pool vs _ _ _ _ is (h.write ins _) ok
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
      simp only [evalFrom, ok.1]
      exact checkFrom_sound S pool vs _ _ _ _ (ins :: is) (h.skip _) ok.2

/-- A checked program writes what its value graph says, for any operations, any hit and textures
and any initial registers. -/
theorem check_sound (S : Sem α) (d : α × α) (regs : Nat → α) (pool : List Bits) (vs : List Val)
    (code : List Bits) (ok : check pool vs code = true) :
    runWords S pool regs code = evalGraph S d vs :=
  checkFrom_sound S pool vs 0 _ _ _ _ ⟨by simp, by simp⟩ ok

/-- The record is built from the writes in order, so it is the same too. -/
theorem check_record {ρ : Type} (S : Sem α) (d : α × α) (regs : Nat → α) (pool : List Bits)
    (vs : List Val) (code : List Bits) (ok : check pool vs code = true)
    (write : ρ → Tag × List α → ρ) (r0 : ρ) :
    (runWords S pool regs code).foldl write r0 = (evalGraph S d vs).foldl write r0 := by
  rw [check_sound S d regs pool vs code ok]

end

/-! ### Examples -/

/-- `uv.xx + uv.yx`, written to the record; the product (value 4) is unused and has no instruction. -/
def exampleGraph : List Val :=
  [.const (0, 0, 0, 0), .op ⟨50, 0, 0, 0⟩ [], .op ⟨34, 0, 1, 0⟩ [⟨1, false, false⟩],
   .op ⟨1, 0, 0, 0⟩ [⟨2, false, false⟩, ⟨1, false, true⟩], .op ⟨3, 0, 0, 0⟩ [⟨1, false, false⟩, ⟨0, false, false⟩],
   .op ⟨60, 2, 5, 0⟩ [⟨3, false, false⟩]]

/-- GEOM r0; SWIZ r1, r0; ADD r0, r1, r0.x; OUT r0. -/
def exampleCode : List Bits :=
  [(50, 0, 0, 0), (34 + 256, 0, 0, 1), (1, 1 + 65536 * 16384, 0, 0), (60 + 65536 * 2, 0, 0, 5)]

theorem example_checks : check [] exampleGraph exampleCode = true := by decide

/-- The swizzle overwrites the register it still needs: rejected. -/
theorem clobbered_rejected :
    check [] exampleGraph [(50, 0, 0, 0), (34, 0, 0, 1), (1, 65536 * 16384, 0, 0), (60 + 65536 * 2, 0, 0, 5)]
      = false := by decide

/-- A missing output is rejected. -/
theorem missing_output_rejected : check [] exampleGraph (exampleCode.take 3) = false := by decide

end MtlxSpec.GraphProgram
