import MtlxSpec.Value

/-!
# The XML subset used by MTLX files

SPEC: MaterialX.Specification.md L303-326 (MTLX File Format Definition)

`Elem` is the element tree every later module works on. `parseXml` is an executable reader used
by the generators and the corpus checker; it is tooling (a `partial def`) and no theorem depends
on it. `printXml` writes the canonical form the differential tests compare.
-/
namespace MtlxSpec

/-- An element: tag (the node category for node instances), attributes in document order, and
child elements. Text content is not significant in MTLX. -/
abbrev Str := List Char

/-- String literals may be written where a `Str` is expected. -/
instance : Coe String Str := ⟨String.toList⟩

inductive Elem
  | mk (tag : Str) (attrs : List (Str × Str)) (children : List Elem)
  deriving Repr, Inhabited

namespace Elem
def tag : Elem → Str | mk t _ _ => t
def attrs : Elem → List (Str × Str) | mk _ a _ => a
def children : Elem → List Elem | mk _ _ c => c
def attr? (e : Elem) (k : Str) : Option Str := e.attrs.lookup k
def attrD (e : Elem) (k : Str) (d : Str := []) : Str := (e.attr? k).getD d
def name (e : Elem) : Str := e.attrD "name"
def setAttr (e : Elem) (k v : Str) : Elem :=
  mk e.tag ((e.attrs.filter (·.1 != k)) ++ [(k, v)]) e.children
def withChildren (e : Elem) (cs : List Elem) : Elem := mk e.tag e.attrs cs
def child? (e : Elem) (nm : Str) : Option Elem := e.children.find? (·.name == nm)
def childrenOf (e : Elem) (tg : Str) : List Elem := e.children.filter (·.tag == tg)
end Elem

/-- SPEC: MaterialX.Specification.md L316
CLAIM: "the XML character entities `&quot;`, `&amp;`, `&apos;`, `&lt;` and `&gt;`" (L316) -/
def entities : List (List Char × Char) :=
  [("quot;".toList, '"'), ("amp;".toList, '&'), ("apos;".toList, '\''),
   ("lt;".toList, '<'), ("gt;".toList, '>')]

def decodeEntities : List Char → List Char
  | [] => []
  | '&' :: cs =>
    match entities.find? (fun p => p.1.isPrefixOf cs) with
    | some (k, c) => c :: decodeEntities (cs.drop k.length)
    | none => '&' :: decodeEntities cs
  | c :: cs => c :: decodeEntities cs
termination_by cs => cs.length
decreasing_by all_goals simp_wf

def encodeEntities : List Char → List Char
  | [] => []
  | '"' :: cs => "&quot;".toList ++ encodeEntities cs
  | '&' :: cs => "&amp;".toList ++ encodeEntities cs
  | '<' :: cs => "&lt;".toList ++ encodeEntities cs
  | '>' :: cs => "&gt;".toList ++ encodeEntities cs
  | c :: cs => c :: encodeEntities cs

/-! ## Reader (tooling) -/

structure XmlState where
  src : Array Char
  pos : Nat

namespace XmlState
def peek (s : XmlState) (k : Nat := 0) : Char := s.src.getD (s.pos + k) '\x00'
def atEnd (s : XmlState) : Bool := s.pos ≥ s.src.size
def adv (s : XmlState) (k : Nat := 1) : XmlState := { s with pos := s.pos + k }
def startsWith (s : XmlState) (p : String) : Bool :=
  let l := p.toList
  (List.range l.length).all fun i => s.peek i == l.getD i '\x00'
end XmlState

partial def skipWs (s : XmlState) : XmlState :=
  if !s.atEnd && isSpace s.peek then skipWs s.adv else s

partial def skipUntil (p : String) (s : XmlState) : XmlState :=
  if s.atEnd then s else if s.startsWith p then s.adv p.length else skipUntil p s.adv

/-- Skip whitespace, comments, processing instructions, DOCTYPE and text content. -/
partial def skipMisc (s : XmlState) : XmlState :=
  let s := skipWs s
  if s.startsWith "<!--" then skipMisc (skipUntil "-->" s)
  else if s.startsWith "<?" then skipMisc (skipUntil "?>" s)
  else if s.startsWith "<!" then skipMisc (skipUntil ">" s)
  else if !s.atEnd && s.peek != '<' then skipMisc s.adv
  else s

def isXmlNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == ':' || c == '-' || c == '.'

partial def readName (s : XmlState) (acc : List Char := []) : Str × XmlState :=
  if !s.atEnd && isXmlNameChar s.peek then readName s.adv (s.peek :: acc)
  else (acc.reverse, s)

partial def readQuoted (q : Char) (s : XmlState) (acc : List Char := []) :
    Except String (List Char × XmlState) :=
  if s.atEnd then .error "unterminated attribute value"
  else if s.peek == q then .ok (acc.reverse, s.adv)
  else readQuoted q s.adv (s.peek :: acc)

partial def readAttrs (s : XmlState) (acc : List (Str × Str) := []) :
    Except String (List (Str × Str) × XmlState) := do
  let s := skipWs s
  if s.atEnd then throw "unexpected end in tag"
  if s.peek == '>' || s.peek == '/' then return (acc.reverse, s)
  let (k, s) := readName s
  if k.isEmpty then throw s!"bad attribute at offset {s.pos}"
  let s := skipWs s
  if s.peek != '=' then throw s!"expected '=' after attribute {String.ofList k}"
  let s := skipWs s.adv
  let q := s.peek
  if q != '"' && q != '\'' then throw s!"expected quoted value for attribute {String.ofList k}"
  let (v, s) ← readQuoted q s.adv
  readAttrs s ((k, decodeEntities v) :: acc)

mutual
partial def readElem (s : XmlState) : Except String (Elem × XmlState) := do
  if s.peek != '<' then throw s!"expected '<' at offset {s.pos}"
  let (tag, s) := readName s.adv
  if tag.isEmpty then throw s!"bad element name at offset {s.pos}"
  let (attrs, s) ← readAttrs s
  if s.startsWith "/>" then return (.mk tag attrs [], s.adv 2)
  if s.peek != '>' then throw s!"malformed start tag <{String.ofList tag}>"
  let (kids, s) ← readChildren tag s.adv []
  return (.mk tag attrs kids, s)

partial def readChildren (tag : Str) (s : XmlState) (acc : List Elem) :
    Except String (List Elem × XmlState) := do
  let s := skipMisc s
  if s.atEnd then throw s!"unterminated element <{String.ofList tag}>"
  if s.startsWith "</" then
    let (close, s) := readName (s.adv 2)
    if close != tag then throw s!"mismatched end tag for <{String.ofList tag}>"
    let s := skipWs s
    if s.peek != '>' then throw s!"malformed end tag for <{String.ofList tag}>"
    return (acc.reverse, s.adv)
  let (e, s) ← readElem s
  readChildren tag s (e :: acc)
end

/-- Parse a whole document into its root element. -/
def parseXml (text : String) : Except String Elem := do
  let s := skipMisc ⟨text.toList.toArray, 0⟩
  if s.atEnd then throw "no root element"
  let (e, s) ← readElem s
  let s := skipMisc s
  if !s.atEnd then throw "content after root element"
  return e

/-! ## Canonical printer -/

partial def printElem (indent : String) : Elem → String
  | .mk tag attrs kids =>
    let t := String.ofList tag
    let a := String.join (attrs.map fun (k, v) =>
      s!" {String.ofList k}=\"{String.ofList (encodeEntities v)}\"")
    if kids.isEmpty then s!"{indent}<{t}{a}/>\n"
    else
      s!"{indent}<{t}{a}>\n" ++ String.join (kids.map (printElem (indent ++ "  ")))
        ++ s!"{indent}</{t}>\n"

def printXml (e : Elem) : String := "<?xml version=\"1.0\"?>\n" ++ printElem "" e

/-! ## Theorems on the entity layer -/

/-- Text without `&` is unchanged by decoding. -/
theorem decodeEntities_of_no_amp : ∀ (cs : List Char), '&' ∉ cs → decodeEntities cs = cs
  | [], _ => by simp [decodeEntities]
  | c :: cs, h => by
    have hc : c ≠ '&' := fun e => h (e ▸ List.mem_cons_self)
    have ih := decodeEntities_of_no_amp cs (fun hm => h (List.mem_cons_of_mem _ hm))
    unfold decodeEntities
    split
    · rename_i heq; cases heq
    · rename_i heq; cases heq; exact absurd rfl hc
    · rename_i heq; cases heq; rw [ih]

end MtlxSpec
