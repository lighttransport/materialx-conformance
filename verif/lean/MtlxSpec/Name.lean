import Mathlib.Data.List.Basic

/-!
# MaterialX names

SPEC: MaterialX.Specification.md L126-130 (MaterialX Names), L420-424 (Namespaces)
-/
namespace MtlxSpec

/-- SPEC: MaterialX.Specification.md L130. First character: ASCII letter or underscore. -/
def isNameStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- SPEC: MaterialX.Specification.md L130. ASCII letters, digits, underscore. -/
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- SPEC: MaterialX.Specification.md L130
CLAIM: "MaterialX names are case-sensitive and are not allowed to begin with a digit" (L130)
SPEC-ISSUE: LEAN-003 — the reference `isValidName` accepts a leading digit, ':' and the empty string. -/
def validNameChars : List Char → Bool
  | [] => false
  | c :: cs => isNameStart c && cs.all isNameChar

def validName (s : String) : Bool := validNameChars s.toList

/-- Model of the reference implementation `isValidName` (MaterialXCore/Util.cpp):
every character is alphanumeric, '_' or ':'; no first-character or non-empty rule.
SPEC-ISSUE: LEAN-003 — see `validNameChars`. -/
def refValidNameChars (cs : List Char) : Bool := cs.all fun c => isNameChar c || c == ':'

/-- A reference to an element, optionally qualified by a namespace.
SPEC: MaterialX.Specification.md L424 ("namespace:elementname"). -/
structure QName where
  ns : Option (List Char)
  name : List Char
  deriving DecidableEq, Repr

/-- Split at the first ':'.  -/
def splitQName (cs : List Char) : QName :=
  match cs.dropWhile (· != ':') with
  | [] => ⟨none, cs⟩
  | _ :: post => ⟨some (cs.takeWhile (· != ':')), post⟩

def QName.print (q : QName) : List Char :=
  match q.ns with
  | none => q.name
  | some n => n ++ ':' :: q.name

/-- A qualified reference is valid when both parts are valid names. -/
def QName.valid (q : QName) : Bool :=
  validNameChars q.name && (match q.ns with | none => true | some n => validNameChars n)

/-- Qualify an unqualified name with the namespace in scope.
SPEC: MaterialX.Specification.md L422. -/
def qualify (ns : Option (List Char)) (name : List Char) : QName := ⟨ns, name⟩

theorem validNameChars_ne_nil {cs : List Char} (h : validNameChars cs = true) : cs ≠ [] := by
  cases cs <;> simp_all [validNameChars]

/-- A valid name never begins with a digit. -/
theorem validNameChars_head_not_digit {c : Char} {cs : List Char}
    (h : validNameChars (c :: cs) = true) : c.isDigit = false := by
  simp only [validNameChars, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [isNameStart, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, UInt32.le_iff_toNat_le] at h1
    simp only [Char.isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      UInt32.le_iff_toNat_le]
    have e9 : '9'.val.toNat = 57 := rfl
    have eA : 'A'.val.toNat = 65 := rfl
    have ea : 'a'.val.toNat = 97 := rfl
    rw [e9]; rw [eA, ea] at h1
    rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> right <;> omega
  · subst h1; decide

/-- A valid name contains no ':' (so it is never mistaken for a qualified reference). -/
theorem validNameChars_no_colon {cs : List Char} (h : validNameChars cs = true) : ':' ∉ cs := by
  cases cs with
  | nil => simp [validNameChars] at h
  | cons c cs =>
    simp only [validNameChars, Bool.and_eq_true, List.all_eq_true] at h
    intro hm
    rcases List.mem_cons.mp hm with hm | hm
    · subst hm; exact absurd h.1 (by decide)
    · exact absurd (h.2 _ hm) (by decide)

/-- Everything the specification accepts, the reference accepts. -/
theorem valid_imp_refValid {cs : List Char} (h : validNameChars cs = true) :
    refValidNameChars cs = true := by
  cases cs with
  | nil => simp [validNameChars] at h
  | cons c cs =>
    simp only [validNameChars, Bool.and_eq_true, List.all_eq_true] at h
    simp only [refValidNameChars, List.all_cons, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    refine ⟨Or.inl ?_, fun x hx => Or.inl (h.2 x hx)⟩
    have h1 := h.1
    simp only [isNameStart, Bool.or_eq_true, beq_iff_eq] at h1
    simp only [isNameChar, Char.isAlphanum, Bool.or_eq_true, beq_iff_eq]
    rcases h1 with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1

/-- LEAN-003 witnesses: the reference accepts names the specification forbids. -/
theorem ref_accepts_leading_digit :
    refValidNameChars "1abc".toList = true ∧ validNameChars "1abc".toList = false := by decide

theorem ref_accepts_empty : refValidNameChars [] = true ∧ validNameChars [] = false := by decide

theorem ref_accepts_colon :
    refValidNameChars "a:b".toList = true ∧ validNameChars "a:b".toList = false := by decide

private theorem ih_aux : ∀ (cs : List Char), ':' ∉ cs → (∀ x ∈ cs, (x != ':') = true) →
    cs.dropWhile (· != ':') = []
  | [], _, _ => rfl
  | c :: cs, hc, hall => by
    simp only [List.dropWhile_cons, hall c List.mem_cons_self, ↓reduceIte]
    exact ih_aux cs (fun hm => hc (List.mem_cons_of_mem _ hm))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Unqualified valid names survive a split/print round trip. -/
theorem splitQName_of_valid {cs : List Char} (h : validNameChars cs = true) :
    splitQName cs = ⟨none, cs⟩ := by
  have hc := validNameChars_no_colon h
  have hall : ∀ x ∈ cs, (x != ':') = true := by
    intro x hx; simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hc hx
  have hd := ih_aux cs hc hall
  simp [splitQName, hd]

end MtlxSpec
