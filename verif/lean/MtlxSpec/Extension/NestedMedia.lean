import Mathlib.Tactic

/-!
# Nested glass: the media a path is inside

LightRT `examples/spectral_pt` keeps, per path, the glass media the path is inside (`spt_med_top`,
`spt_med_cross` and the surface event of `spt_k_shade_mode`, `spt_kernel.h`). This module models
that bookkeeping. Media are named by material, as in the code; geometry is abstract: `c m` is the
number of meshes of material `m` that contain the point, and a transmission changes it by one.

Proved here:
* the stack holds exactly the media the point is inside (`run_count`);
* for meshes that never cross, in entry order (`run_nested`), and the top is the innermost
  (`top_nested`);
* `top` has the highest priority and, among equals, was entered last (`topIdx_spec`);
* entering or leaving a medium of lower priority than another changes nothing (`topEntry_hidden`);
* at a surface that is not hidden, the two indices used are those of the media on its two sides
  (`enter_indices`, `leave_indices`, given that the entry left is the top: `top_nested`,
  `left_is_top`);
* the squared index ratios telescope, and camera and particle weights agree (`ratios_telescope`,
  `particle_weight`).

Hypotheses the code needs, with counterexamples: at most `cap` media at once (`overflow_witness`),
and no crossing meshes of equal priority (`crossing_witness`; the renderer notes them, and where
it does not the indices are right: `uncrossed_indices`, `crossed_needs_equal`,
`crossing_noted`).

Not modelled: the GLSL copy, the rays that find the starting media, rounding.
-/

namespace MtlxSpec.Extension.NestedMedia

/-- An entry of the stack: a material and its index of refraction. -/
structure Entry where
  mat : Nat
  ior : Rat
deriving DecidableEq, Repr

/-- Oldest first, as the C array. -/
abbrev Stack := List Entry

/-- `SPT_MED_MAX`. -/
def cap : Nat := 4

/-- The scan of `spt_med_top` from position `k`: `best` so far with priority `at_`. -/
def scan (prio : Nat → Nat) (skip : Option Nat) : Stack → Nat → Option Nat → Nat → Option Nat
  | [], _, best, _ => best
  | e :: s, k, best, at_ =>
    if some k ≠ skip ∧ at_ ≤ prio e.mat then scan prio skip s (k + 1) (some k) (prio e.mat)
    else scan prio skip s (k + 1) best at_

/-- `spt_med_top`: the entry, other than `skip`, of the highest priority, the latest entered. -/
def topIdx (prio : Nat → Nat) (s : Stack) (skip : Option Nat) : Option Nat :=
  scan prio skip s 0 none 0

/-- `spt_med_cross` with `k < 0`: a medium beyond `cap` is not recorded. -/
def enter (s : Stack) (e : Entry) : Stack := if s.length < cap then s ++ [e] else s

/-- The entry of material `m` entered last: the loop that finds `left`. -/
def latestOf : Stack → Nat → Option Nat
  | [], _ => none
  | e :: s, m =>
    match latestOf s m with
    | some k => some (k + 1)
    | none => if e.mat = m then some 0 else none

/-- A transmission through a surface of `e.mat`: from inside, its latest entry is removed (nothing,
if it has none); from outside, it is entered. -/
def cross (s : Stack) (e : Entry) (inside : Bool) : Stack :=
  if inside then
    match latestOf s e.mat with
    | some k => s.eraseIdx k
    | none => s
  else enter s e

def count (s : Stack) (m : Nat) : Nat := (s.map Entry.mat).count m

/-! ## The stack holds what the point is inside -/

theorem latestOf_none (s : Stack) (m : Nat) : latestOf s m = none ↔ count s m = 0 := by
  induction s with
  | nil => simp [latestOf, count]
  | cons e s ih =>
    unfold latestOf
    cases h : latestOf s m with
    | some k =>
      have : count s m ≠ 0 := by rw [Ne, ← ih, h]; simp
      simp only [count, List.map_cons, List.count_cons]
      simp [count] at this
      constructor
      · intro h'; cases h'
      · intro h'; omega
    | none =>
      have h0 : count s m = 0 := ih.mp h
      simp only [count, List.map_cons, List.count_cons] at h0 ⊢
      by_cases hm : e.mat = m <;> simp [hm, h0]

theorem latestOf_some {s : Stack} {m k : Nat} (h : latestOf s m = some k) :
    ∃ a e b, s = a ++ e :: b ∧ a.length = k ∧ e.mat = m ∧ count b m = 0 := by
  induction s generalizing k with
  | nil => simp [latestOf] at h
  | cons x s ih =>
    unfold latestOf at h
    cases h' : latestOf s m with
    | some j =>
      rw [h'] at h
      obtain ⟨a, e, b, hs, hl, he, hb⟩ := ih h'
      injection h with h
      exact ⟨x :: a, e, b, by simp [hs], by simp [hl, h], he, hb⟩
    | none =>
      rw [h'] at h
      by_cases hx : x.mat = m
      · simp [hx] at h
        exact ⟨[], x, s, rfl, by simp [← h], hx, (latestOf_none s m).mp h'⟩
      · simp [hx] at h

theorem eraseIdx_split (a b : Stack) (e : Entry) : (a ++ e :: b).eraseIdx a.length = a ++ b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]

/-- A valid event: a surface is left only from inside a medium of its material. -/
structure Event where
  e : Entry
  inside : Bool

def stepC (c : Nat → Nat) (v : Event) : Nat → Nat :=
  fun m => if m = v.e.mat then (if v.inside then c m - 1 else c m + 1) else c m

/-- The events are possible in the geometry, and never put the point inside more than `cap`. -/
inductive Valid : (Nat → Nat) → Nat → List Event → Prop
  | nil (c n) : Valid c n []
  | enter (c n) (v : Event) (l) : v.inside = false → n < cap → Valid (stepC c v) (n + 1) l →
      Valid c n (v :: l)
  | leave (c n) (v : Event) (l) : v.inside = true → 0 < c v.e.mat → Valid (stepC c v) (n - 1) l →
      Valid c n (v :: l)

def run (s : Stack) (l : List Event) : Stack := l.foldl (fun s v => cross s v.e v.inside) s

def runC (c : Nat → Nat) (l : List Event) : Nat → Nat := l.foldl stepC c

/-- **Membership.** After any valid run, the stack has one entry for each mesh containing the
point. -/
theorem run_count {c : Nat → Nat} {n : Nat} {l : List Event} (hv : Valid c n l) :
    ∀ s : Stack, s.length = n → (∀ m, count s m = c m) → ∀ m, count (run s l) m = runC c l m := by
  induction hv with
  | nil c n => intro s _ hc m; exact hc m
  | enter c n v l hi hn _ ih =>
    intro s hs hc
    have hcr : cross s v.e v.inside = s ++ [v.e] := by simp [cross, hi, enter, hs, hn]
    have hcr' : cross s v.e false = s ++ [v.e] := by simpa [hi] using hcr
    refine ih (cross s v.e v.inside) (by simp [hcr, hs]) (fun m => ?_)
    have h := hc m
    simp only [count] at h
    by_cases hm : m = v.e.mat
    · subst hm; simp [hcr', count, stepC, hi, h]
    · have hm' : v.e.mat ≠ m := Ne.symm hm
      simp [hcr', count, stepC, hi, hm, h, hm']
  | leave c n v l hi hpos _ ih =>
    intro s hs hc
    have hne : latestOf s v.e.mat ≠ none := by
      rw [Ne, latestOf_none, hc]; omega
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨a, e, b, hab, hal, he, _⟩ := latestOf_some hk
    have hcr : cross s v.e v.inside = a ++ b := by
      unfold cross
      rw [hi, hk]
      simp only [if_true]
      rw [hab, ← hal, eraseIdx_split]
    have hcr' : cross s v.e true = a ++ b := by simpa [hi] using hcr
    refine ih (cross s v.e v.inside) ?_ (fun m => ?_)
    · rw [hcr]; subst hab; simp at hs ⊢; omega
    have h := hc m
    simp only [count, hab, List.map_append, List.map_cons, List.count_append,
      List.count_cons] at h
    by_cases hm : m = v.e.mat
    · subst hm
      simp [he] at h
      simp [hcr', count, stepC, hi]; omega
    · have hm' : e.mat ≠ m := by rw [he]; exact Ne.symm hm
      simp [hm'] at h
      simp [hcr', count, stepC, hi, hm, h]

/-- Past `cap` the property fails: with a fifth medium of the first one's material, leaving the
fifth removes the first, which the point is still inside. -/
theorem overflow_witness :
    let v (m : Nat) (inside : Bool) : Event := ⟨⟨m, 3 / 2⟩, inside⟩
    let l := [v 1 false, v 2 false, v 3 false, v 4 false, v 1 false, v 1 true]
    count (run [] l) 1 = 0 ∧ runC (fun _ => 0) l 1 = 1 := by
  decide

/-! ## Meshes that never cross -/

/-- With meshes that never cross, a path leaves only the medium it entered last (`o`: the open
media in entry order). -/
inductive Nested : List Entry → List Event → List Entry → Prop
  | nil (o) : Nested o [] o
  | enter (o o') (v : Event) (l) : v.inside = false → o.length < cap → Nested (o ++ [v.e]) l o' →
      Nested o (v :: l) o'
  | leave (o o') (x : Entry) (v : Event) (l) : v.inside = true → x.mat = v.e.mat →
      Nested o l o' → Nested (o ++ [x]) (v :: l) o'

theorem latestOf_concat (o : Stack) (x : Entry) : latestOf (o ++ [x]) x.mat = some o.length := by
  induction o with
  | nil => simp [latestOf]
  | cons y o ih => simp [latestOf, ih]

/-- **Nesting.** The stack is then the open media in entry order. -/
theorem run_nested {o o' : List Entry} {l : List Event} (h : Nested o l o') : run o l = o' := by
  induction h with
  | nil => rfl
  | enter o o' v l hi hn _ ih =>
    have : cross o v.e v.inside = o ++ [v.e] := by simp [cross, hi, enter, hn]
    simpa [run, this] using ih
  | leave o o' x v l hi hx _ ih =>
    have : cross (o ++ [x]) v.e v.inside = o := by
      unfold cross
      rw [hi, ← hx, latestOf_concat]
      simp only [if_true]
      simpa using eraseIdx_split o [] x
    simpa [run, this] using ih

/-! ## Which entry is there -/

/-- What the scan returns: a position other than `skip` whose priority is at least that of every
other, and above that of every later one. -/
def IsTop (prio : Nat → Nat) (s : Stack) (skip : Option Nat) (k : Nat) : Prop :=
  some k ≠ skip ∧ ∃ e, s[k]? = some e ∧
    ∀ j f, s[j]? = some f → some j ≠ skip → prio f.mat ≤ prio e.mat ∧ (k < j → prio f.mat < prio e.mat)

theorem scan_spec (prio : Nat → Nat) (skip : Option Nat) (s pre : Stack) (best : Option Nat)
    (at_ : Nat)
    (hb : match best with
      | none => at_ = 0 ∧ ∀ j f, pre[j]? = some f → some j = skip
      | some k => IsTop prio pre skip k ∧ ∃ e, pre[k]? = some e ∧ prio e.mat = at_) :
    match scan prio skip s pre.length best at_ with
    | none => ∀ j f, (pre ++ s)[j]? = some f → some j = skip
    | some k => IsTop prio (pre ++ s) skip k := by
  induction s generalizing pre best at_ with
  | nil =>
    cases best with
    | none => simpa [scan] using hb.2
    | some k => simpa [scan] using hb.1
  | cons e s ih =>
    have hlen : (pre ++ [e]).length = pre.length + 1 := by simp
    have happ : pre ++ e :: s = (pre ++ [e]) ++ s := by simp
    have split : ∀ j f, (pre ++ [e])[j]? = some f →
        (j < pre.length ∧ pre[j]? = some f) ∨ (j = pre.length ∧ f = e) := by
      intro j f hj
      rcases lt_trichotomy j pre.length with h | h | h
      · rw [List.getElem?_append_left h] at hj; exact Or.inl ⟨h, hj⟩
      · subst h; simp at hj; exact Or.inr ⟨rfl, hj.symm⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
    have keep : ∀ (j : Nat) f, pre[j]? = some f → (pre ++ [e])[j]? = some f := by
      intro j f hj
      have : j < pre.length := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.getElem?_append_left this]; exact hj
    unfold scan
    split_ifs with hc <;> rw [← hlen, happ] <;> apply ih
    · refine ⟨⟨hc.1, e, by simp, ?_⟩, e, by simp, rfl⟩
      intro j f hj hs
      rcases split j f hj with ⟨hlt, hp⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, fun h => by omega⟩
        cases best with
        | none => exact absurd (hb.2 j f hp) hs
        | some k =>
          obtain ⟨⟨_, g, hg, hmax⟩, g', hg', hat⟩ := hb
          rw [hg] at hg'; cases hg'
          have := (hmax j f hp hs).1
          omega
      · exact ⟨le_refl _, fun h => by omega⟩
    · cases best with
      | none =>
        refine ⟨hb.1, fun j f hj => ?_⟩
        rcases split j f hj with ⟨_, hp⟩ | ⟨rfl, rfl⟩
        · exact hb.2 j f hp
        · by_contra hs
          exact hc ⟨hs, by rw [hb.1]; exact Nat.zero_le _⟩
      | some k =>
        obtain ⟨⟨hk, g, hg, hmax⟩, g', hg', hat⟩ := hb
        rw [hg] at hg'; cases hg'
        refine ⟨⟨hk, g, keep k g hg, fun j f hj hs => ?_⟩, g, keep k g hg, hat⟩
        rcases split j f hj with ⟨_, hp⟩ | ⟨rfl, rfl⟩
        · exact hmax j f hp hs
        · have : prio f.mat < at_ := by
            by_contra h; exact hc ⟨hs, by omega⟩
          exact ⟨by omega, fun _ => by omega⟩

/-- **Top.** `topIdx` is `none` only if there is nothing but `skip`; otherwise it is the entry of
the highest priority, the latest entered among equals. -/
theorem topIdx_spec (prio : Nat → Nat) (s : Stack) (skip : Option Nat) :
    match topIdx prio s skip with
    | none => ∀ j f, s[j]? = some f → some j = skip
    | some k => IsTop prio s skip k := by
  have := scan_spec prio skip s [] none 0 ⟨rfl, by simp⟩
  simpa [topIdx] using this

theorem isTop_unique {prio s skip j k} (hj : IsTop prio s skip j) (hk : IsTop prio s skip k) :
    j = k := by
  obtain ⟨hjs, e, he, hje⟩ := hj
  obtain ⟨hks, f, hf, hkf⟩ := hk
  rcases lt_trichotomy j k with h | h | h
  · have := (hje k f hf hks).2 h
    have := (hkf j e he hjs).1
    omega
  · exact h
  · have := (hkf j e he hjs).2 h
    have := (hje k f hf hks).1
    omega

/-- With equal priorities the top is the last entry: for meshes that never cross (`run_nested`),
the innermost medium. -/
theorem top_nested (prio : Nat → Nat) (p : Nat) (o : Stack) (x : Entry)
    (h : ∀ e ∈ o ++ [x], prio e.mat = p) : topIdx prio (o ++ [x]) none = some o.length := by
  have htop : IsTop prio (o ++ [x]) none o.length := by
    refine ⟨by simp, x, by simp, fun j f hj _ => ?_⟩
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hf := h f (List.mem_of_getElem? hj)
    have hx := h x (by simp)
    refine ⟨by omega, fun hlt => ?_⟩
    simp at hjl; omega
  have hs := topIdx_spec prio (o ++ [x]) none
  cases ht : topIdx prio (o ++ [x]) none with
  | none =>
    rw [ht] at hs
    exact absurd (hs o.length x (by simp)) (by simp)
  | some k =>
    rw [ht] at hs
    rw [isTop_unique hs htop]

/-! ## Hidden surfaces -/

/-- The entry that is there. -/
def topEntry (prio : Nat → Nat) (s : Stack) : Option Entry :=
  (topIdx prio s none).bind (s[·]?)

/-- **Priorities.** An entry below some other's priority does not show: entering or leaving it,
anywhere in the stack, leaves the medium the path is in unchanged. -/
theorem topEntry_hidden (prio : Nat → Nat) (a b : Stack) (x : Entry)
    (h : ∃ f ∈ a ++ b, prio x.mat < prio f.mat) :
    topEntry prio (a ++ x :: b) = topEntry prio (a ++ b) := by
  obtain ⟨f, hf, hlt⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf
  have hs := topIdx_spec prio (a ++ b) none
  cases ht : topIdx prio (a ++ b) none with
  | none =>
    rw [ht] at hs
    exact absurd (hs i f hi) (by simp)
  | some k =>
    rw [ht] at hs
    obtain ⟨_, g, hg, hmax⟩ := hs
    have hxg : prio x.mat < prio g.mat := lt_of_lt_of_le hlt (hmax i f hi (by simp)).1
    set k' := if k < a.length then k else k + 1 with hk'
    have hg' : (a ++ x :: b)[k']? = some g := by
      by_cases hk : k < a.length
      · rw [hk', if_pos hk, List.getElem?_append_left hk]
        rwa [List.getElem?_append_left hk] at hg
      · rw [hk', if_neg hk, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)] at hg
        rw [show k + 1 - a.length = (k - a.length) + 1 by omega]
        simpa using hg
    have htop : IsTop prio (a ++ x :: b) none k' := by
      refine ⟨by simp, g, hg', fun j e hj _ => ?_⟩
      rcases lt_trichotomy j a.length with h | h | h
      · rw [List.getElem?_append_left h] at hj
        have := hmax j e (by rwa [List.getElem?_append_left h]) (by simp)
        refine ⟨this.1, fun hlt => this.2 ?_⟩
        split_ifs at hk' <;> omega
      · subst h
        simp at hj
        subst hj
        exact ⟨le_of_lt hxg, fun _ => hxg⟩
      · rw [List.getElem?_append_right (by omega),
          show j - a.length = (j - a.length - 1) + 1 by omega, List.getElem?_cons_succ] at hj
        have := hmax (j - 1) e (by
          rw [List.getElem?_append_right (by omega),
            show j - 1 - a.length = j - a.length - 1 by omega]
          exact hj) (by simp)
        refine ⟨this.1, fun hlt => this.2 ?_⟩
        split_ifs at hk' <;> omega
    have hs' := topIdx_spec prio (a ++ x :: b) none
    cases ht' : topIdx prio (a ++ x :: b) none with
    | none =>
      rw [ht'] at hs'
      exact absurd (hs' k' g hg') (by simp)
    | some m =>
      rw [ht'] at hs'
      rw [isTop_unique hs' htop] at ht'
      simp [topEntry, ht, ht', hg, hg']

/-! ## The indices at a surface -/

/-- The index of the medium a path is in; air is 1. -/
def mediumIor (prio : Nat → Nat) (s : Stack) : Rat := ((topEntry prio s).map Entry.ior).getD 1

/-- The entry being left. -/
def leftOf (s : Stack) (m : Nat) (inside : Bool) : Option Nat := if inside then latestOf s m else none

/-- `outer_ior` of the kernel's surface event, 1 where it leaves it unset. -/
def outerIor (prio : Nat → Nat) (s : Stack) (m : Nat) (inside : Bool) : Rat :=
  if inside ∧ leftOf s m inside = none then 1 else
    (((topIdx prio s (leftOf s m inside)).bind (s[·]?)).map Entry.ior).getD 1

/-- The surface is passed through for its priority. -/
def Hidden (prio : Nat → Nat) (s : Stack) (m : Nat) (inside : Bool) : Prop :=
  ∃ e, (topIdx prio s (leftOf s m inside)).bind (s[·]?) = some e ∧ prio m < prio e.mat

theorem topEntry_of_isTop {prio : Nat → Nat} {s : Stack} {k : Nat} (h : IsTop prio s none k) :
    topEntry prio s = s[k]? := by
  have hs := topIdx_spec prio s none
  cases ht : topIdx prio s none with
  | none =>
    rw [ht] at hs
    obtain ⟨_, e, he, _⟩ := h
    exact absurd (hs k e he) (by simp)
  | some j =>
    rw [ht] at hs
    simp [topEntry, ht, isTop_unique hs h]

/-- **Entering.** Outside a surface that is not hidden is the medium the path is in; behind it, the
surface's own. -/
theorem enter_indices (prio : Nat → Nat) (s : Stack) (x : Entry) (hn : s.length < cap)
    (h : ¬Hidden prio s x.mat false) :
    outerIor prio s x.mat false = mediumIor prio s ∧
      mediumIor prio (cross s x false) = x.ior := by
  refine ⟨by simp [outerIor, leftOf, mediumIor, topEntry], ?_⟩
  have hc : cross s x false = s ++ [x] := by simp [cross, enter, hn]
  have htop : IsTop prio (s ++ [x]) none s.length := by
    refine ⟨by simp, x, by simp, fun j f hj _ => ?_⟩
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    simp at hjl
    refine ⟨?_, fun _ => by omega⟩
    rcases lt_or_eq_of_le (show j ≤ s.length by omega) with hlt | rfl
    · rw [List.getElem?_append_left hlt] at hj
      have hs := topIdx_spec prio s none
      cases ht : topIdx prio s none with
      | none =>
        rw [ht] at hs
        exact absurd (hs j f hj) (by simp)
      | some k =>
        rw [ht] at hs
        obtain ⟨_, g, hg, hmax⟩ := hs
        have hfg := (hmax j f hj (by simp)).1
        have : ¬prio x.mat < prio g.mat := fun hlt' =>
          h ⟨g, by simp [leftOf, ht, hg], hlt'⟩
        omega
    · simp at hj; subst hj; exact le_refl _
  simp [mediumIor, hc, topEntry_of_isTop htop]

/-- The top of the stack without entry `k` is the top of the stack skipping it. -/
theorem topEntry_eraseIdx (prio : Nat → Nat) (a b : Stack) (x : Entry) :
    topEntry prio (a ++ b) = (topIdx prio (a ++ x :: b) (some a.length)).bind ((a ++ x :: b)[·]?) := by
  have hs := topIdx_spec prio (a ++ x :: b) (some a.length)
  have get : ∀ j, (a ++ b)[j]? = (a ++ x :: b)[if j < a.length then j else j + 1]? := by
    intro j
    split_ifs with hj
    · rw [List.getElem?_append_left hj, List.getElem?_append_left hj]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show j + 1 - a.length = (j - a.length) + 1 by omega, List.getElem?_cons_succ]
  cases ht : topIdx prio (a ++ x :: b) (some a.length) with
  | none =>
    rw [ht] at hs
    have hnil : a ++ b = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro f hf
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hf
      rw [get j] at hj
      have := hs _ f hj
      simp at this
      split_ifs at this <;> omega
    simp [hnil, topEntry, topIdx, scan]
  | some k =>
    rw [ht] at hs
    obtain ⟨hk, g, hg, hmax⟩ := hs
    have hk : k ≠ a.length := by simpa using hk
    set k' := if k < a.length then k else k - 1 with hk'
    have hkk : (if k' < a.length then k' else k' + 1) = k := by
      split_ifs at hk' ⊢ <;> omega
    have htop : IsTop prio (a ++ b) none k' := by
      refine ⟨by simp, g, by rw [get, hkk]; exact hg, fun j f hj _ => ?_⟩
      rw [get] at hj
      have := hmax _ f hj (by simp; split_ifs <;> omega)
      refine ⟨this.1, fun hlt => this.2 ?_⟩
      split_ifs at hk' ⊢ <;> omega
    rw [topEntry_of_isTop htop, get, hkk]
    simp

/-- **Leaving.** If the entry being left is the one that is there, behind the surface is the
medium the path is in, and outside it the medium it is in afterwards. -/
theorem leave_indices (prio : Nat → Nat) (s : Stack) (x : Entry) (k : Nat)
    (hk : latestOf s x.mat = some k) (htop : topIdx prio s none = some k)
    (hior : ∀ e ∈ s, e.mat = x.mat → e.ior = x.ior) :
    mediumIor prio s = x.ior ∧ outerIor prio s x.mat true = mediumIor prio (cross s x true) := by
  obtain ⟨a, e, b, hab, hal, he, _⟩ := latestOf_some hk
  have hek : s[k]? = some e := by rw [hab, ← hal]; simp
  refine ⟨?_, ?_⟩
  · simp [mediumIor, topEntry, htop, hek, hior e (by simp [hab]) he]
  · have hc : cross s x true = a ++ b := by
      simp only [cross, hk, if_true]
      rw [hab, ← hal, eraseIdx_split]
    rw [hc, mediumIor, topEntry_eraseIdx prio a b e, hal, ← hab]
    simp [outerIor, leftOf, hk]

/-- With distinct priorities between materials, a surface that is not hidden is left at the top,
as `leave_indices` asks (for meshes that never cross, `top_nested` gives it). -/
theorem left_is_top (prio : Nat → Nat) (s : Stack) (m k : Nat) (hk : latestOf s m = some k)
    (hd : ∀ e ∈ s, e.mat ≠ m → prio e.mat ≠ prio m) (h : ¬Hidden prio s m true) :
    topIdx prio s none = some k := by
  obtain ⟨a, e, b, hab, hal, he, hb⟩ := latestOf_some hk
  have hek : s[k]? = some e := by rw [hab, ← hal]; simp
  have hle : ∀ j f, s[j]? = some f → j ≠ k → prio f.mat ≤ prio m := by
    intro j f hj hjk
    have hs := topIdx_spec prio s (some k)
    cases ht : topIdx prio s (some k) with
    | none =>
      rw [ht] at hs
      exact absurd (hs j f hj) (by simpa using hjk)
    | some t =>
      rw [ht] at hs
      obtain ⟨_, g, hg, hmax⟩ := hs
      have := (hmax j f hj (by simpa using hjk)).1
      have : ¬prio m < prio g.mat := fun hlt => h ⟨g, by simp [leftOf, hk, ht, hg], hlt⟩
      omega
  have htop : IsTop prio s none k := by
    refine ⟨by simp, e, hek, fun j f hj _ => ?_⟩
    rcases eq_or_ne j k with rfl | hjk
    · rw [hek] at hj; cases hj; exact ⟨le_refl _, fun h => by omega⟩
    have h1 := hle j f hj hjk
    refine ⟨by rw [he]; exact h1, fun hlt => ?_⟩
    rw [he]
    refine lt_of_le_of_ne h1 (hd f (List.mem_of_getElem? hj) (fun hm => ?_))
    have : f ∈ b := by
      rw [hab, List.getElem?_append_right (by omega),
        show j - a.length = (j - a.length - 1) + 1 by omega, List.getElem?_cons_succ] at hj
      exact List.mem_of_getElem? hj
    have h0 : m ∉ b.map Entry.mat := List.count_eq_zero.mp hb
    exact h0 (List.mem_map.mpr ⟨f, this, hm⟩)
  have hs := topIdx_spec prio s none
  cases ht : topIdx prio s none with
  | none =>
    rw [ht] at hs
    exact absurd (hs k e hek) (by simp)
  | some t =>
    rw [ht] at hs
    rw [isTop_unique hs htop]

/-- Meshes of **equal priority** that cross break `leave_indices`: leaving medium 0 while inside
medium 1, the medium is 1 on both sides, yet the surface refracts between 3/2 and 4/3. -/
theorem crossing_witness :
    let s : Stack := [⟨0, 3 / 2⟩, ⟨1, 4 / 3⟩]
    mediumIor (fun _ => 0) s = 4 / 3 ∧ mediumIor (fun _ => 0) (cross s ⟨0, 3 / 2⟩ true) = 4 / 3 ∧
      outerIor (fun _ => 0) s 0 true = 4 / 3 ∧ ¬Hidden (fun _ => 0) s 0 true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mediumIor, topEntry, topIdx, scan]
  · simp [cross, latestOf, mediumIor, topEntry, topIdx, scan]
  · simp [outerIor, leftOf, latestOf, topIdx, scan]
  · simp [Hidden]

/-! ## The surface event, as run -/

/-- What the kernel decides at a surface of material `m`: the entry left, `outer_ior` if set,
whether the path goes straight through, and whether the renderer notes a crossing. -/
structure Surface where
  left : Option Nat
  outer : Option Rat
  through : Bool
  crossed : Bool := false

def surface (prio : Nat → Nat) (s : Stack) (x : Entry) (inside : Bool) : Surface :=
  let left := leftOf s x.mat inside
  let top := (topIdx prio s left).bind (s[·]?)
  if inside ∧ left = none then ⟨left, none, false, false⟩ else
    match top with
    | none => ⟨left, none, false, false⟩
    | some e =>
      let through := decide (|x.ior - e.ior| < 1 / 10000) || decide (prio x.mat < prio e.mat)
      ⟨left, some e.ior, through,
        !through && left.isSome && decide (topIdx prio s none ≠ left)⟩

/-- The stack after the surface: crossed if passed through or if the sample was transmitted. -/
def after (prio : Nat → Nat) (s : Stack) (x : Entry) (inside transmitted : Bool) : Stack :=
  if (surface prio s x inside).through || transmitted then cross s x inside else s

theorem surface_outer (prio : Nat → Nat) (s : Stack) (x : Entry) (inside : Bool) :
    (surface prio s x inside).outer.getD 1 = outerIor prio s x.mat inside := by
  unfold surface outerIor
  by_cases h : inside = true ∧ leftOf s x.mat inside = none
  · obtain ⟨hi, hl⟩ := h
    subst hi
    simp [hl]
  · simp only [if_neg h]
    cases (topIdx prio s (leftOf s x.mat inside)).bind (s[·]?) <;> simp

/-- A hidden surface is passed through. -/
theorem surface_hidden (prio : Nat → Nat) (s : Stack) (x : Entry) (inside : Bool)
    (hl : ¬(inside = true ∧ leftOf s x.mat inside = none)) (h : Hidden prio s x.mat inside) :
    (surface prio s x inside).through = true := by
  obtain ⟨e, he, hp⟩ := h
  simp only [surface, if_neg hl, he]
  simp [hp]

/-- **No note, right indices.** A surface that is left, not skipped and not noted, has on its two
sides the indices used. -/
theorem uncrossed_indices (prio : Nat → Nat) (s : Stack) (x : Entry) (k : Nat)
    (hk : latestOf s x.mat = some k) (ht : (surface prio s x true).through = false)
    (hc : (surface prio s x true).crossed = false)
    (hior : ∀ e ∈ s, e.mat = x.mat → e.ior = x.ior) :
    mediumIor prio s = x.ior ∧ outerIor prio s x.mat true = mediumIor prio (cross s x true) := by
  refine leave_indices prio s x k hk ?_ hior
  by_contra hne
  have hl : leftOf s x.mat true = some k := by simp [leftOf, hk]
  cases htop : (topIdx prio s (some k)).bind (s[·]?) with
  | none =>
    -- nothing but the entry being left: it is the top
    apply hne
    obtain ⟨a, e, b, hab, hal, _, _⟩ := latestOf_some hk
    have hek : s[k]? = some e := by rw [hab, ← hal]; simp
    have hs := topIdx_spec prio s (some k)
    have only : ∀ j f, s[j]? = some f → j = k := by
      intro j f hj
      cases hi : topIdx prio s (some k) with
      | none => rw [hi] at hs; simpa using hs j f hj
      | some i =>
        rw [hi] at hs htop
        obtain ⟨_, g, hg, _⟩ := hs
        simp [hg] at htop
    have hs' := topIdx_spec prio s none
    cases hn : topIdx prio s none with
    | none => rw [hn] at hs'; exact absurd (hs' k e hek) (by simp)
    | some i =>
      rw [hn] at hs'
      obtain ⟨_, f, hf, _⟩ := hs'
      rw [only i f hf]
  | some g =>
    simp [surface, hl, htop] at ht hc
    exact hne (hc ht.1 ht.2)

/-- **No false note** between materials of different priority. -/
theorem crossed_needs_equal (prio : Nat → Nat) (s : Stack) (x : Entry) (k : Nat)
    (hk : latestOf s x.mat = some k) (hd : ∀ e ∈ s, e.mat ≠ x.mat → prio e.mat ≠ prio x.mat)
    (ht : (surface prio s x true).through = false) : (surface prio s x true).crossed = false := by
  have hl : leftOf s x.mat true = some k := by simp [leftOf, hk]
  have hn : ¬Hidden prio s x.mat true := by
    intro h
    have := surface_hidden prio s x true (by simp [hl]) h
    rw [ht] at this
    exact absurd this (by simp)
  have htop := left_is_top prio s x.mat k hk hd hn
  cases hc : (surface prio s x true).crossed with
  | false => rfl
  | true =>
    cases hg : (topIdx prio s (some k)).bind (s[·]?) with
    | none => simp [surface, hl, hg] at hc
    | some g => simp [surface, hl, hg, htop] at hc

/-- The crossing of `crossing_witness` is noted. -/
theorem crossing_noted :
    (surface (fun _ => 0) [⟨0, 3 / 2⟩, ⟨1, 4 / 3⟩] ⟨0, 3 / 2⟩ true).crossed = true := by
  norm_num [surface, leftOf, latestOf, topIdx, scan, abs_of_nonneg]

/-! ## Scaling by the squared index -/

/-- The squared index ratios a path picks up at its refractions, going from `n` through `ns`. -/
def ratios : Rat → List Rat → Rat
  | _, [] => 1
  | n, m :: ns => (n / m) ^ 2 * ratios m ns

/-- **Telescoping.** Only the first and the last medium remain. -/
theorem ratios_telescope (n : Rat) (ns : List Rat) (hn : n ≠ 0) (h : ∀ m ∈ ns, m ≠ 0) :
    ratios n ns = (n / (n :: ns).getLast (by simp)) ^ 2 := by
  induction ns generalizing n with
  | nil => simp [ratios, hn]
  | cons m ns ih =>
    have hm := h m (by simp)
    have hl : (m :: ns).getLast (by simp) ≠ 0 := by
      rcases List.mem_cons.mp (List.getLast_mem (l := m :: ns) (by simp)) with hc | hc
      · rw [hc]; exact hm
      · exact h _ (List.mem_cons_of_mem _ hc)
    rw [ratios, ih m hm (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      List.getLast_cons (List.cons_ne_nil m ns)]
    field_simp

/-- A path that ends in a medium of the index it began in needs no scaling. -/
theorem ratios_closed (n : Rat) (ns : List Rat) (hn : n ≠ 0) (h : ∀ m ∈ ns, m ≠ 0)
    (hl : (n :: ns).getLast (by simp) = n) : ratios n ns = 1 := by
  rw [ratios_telescope n ns hn h, hl, div_self hn, one_pow]

/-- **Particles and the camera agree.** A particle leaves a lamp in index `nl` with flux `Φ` as
weight `Φ / nl²` and picks up the ratios on its way; times the camera's `ncam²` this is the flux
scaled by `(ncam / n)²` for the medium `n` it is found in, which is how camera paths scale what
they find there. -/
theorem particle_weight (Φ ncam nl : Rat) (ns : List Rat) (hn : nl ≠ 0) (h : ∀ m ∈ ns, m ≠ 0) :
    Φ / nl ^ 2 * ratios nl ns * ncam ^ 2 =
      Φ * (ncam / (nl :: ns).getLast (by simp)) ^ 2 := by
  rw [ratios_telescope nl ns hn h]
  field_simp

end MtlxSpec.Extension.NestedMedia
