import MtlxSpec.Graph

/-!
# Canonical resolved-document dump

The line-oriented form three implementations must agree on byte for byte: this model, LightUSD
(`lmtlxinfo`) and the reference MaterialX library. It records, for every node definition, node
graph and node of a document, the resolved definition, and for every input its binding with
file prefixes and color spaces applied.
-/
namespace MtlxSpec

/-- Element categories that are not node instances. -/
def nonNodeTags : List Str :=
  ["nodedef", "nodegraph", "typedef", "unittypedef", "unitdef", "geompropdef", "implementation",
   "look", "lookgroup", "collection", "geominfo", "propertyset", "variantset", "targetdef",
   "attributedef", "backdrop", "xi:include", "comment", "newline", "input", "output", "token"]

def isNodeElem (e : Elem) : Bool := !nonNodeTags.contains e.tag

/-- Lexical normal form of a value string: comma-separated fields, each trimmed. Strings and
file names are kept verbatim. -/
def lexValue (ty : Str) (v : Str) : Str :=
  if ty == "string" || ty == "filename" then v
  else List.intercalate [','] (fields v)

def isColorManaged (ty : Str) : Bool := ty == "color3" || ty == "color4" || ty == "filename"

def orDash (o : Option Str) : Str := o.getD ['-']

/-- The binding of an input or output element; `chain` is the enclosing scope, innermost first,
not including the port itself. -/
def bindingOf (port : Elem) (chain : List Elem) : Str :=
  let ty := port.attrD "type"
  let out := " out=".toList ++ orDash (port.attr? "output")
  match port.attr? "interfacename", port.attr? "nodename", port.attr? "nodegraph",
      port.attr? "value" with
  | some i, _, _, _ => "iface=".toList ++ i
  | none, some n, _, _ => "node=".toList ++ n ++ out
  | none, none, some g, _ => "graph=".toList ++ g ++ out
  | none, none, none, some v =>
    let v' := if ty == "filename" then (resolvedFilename (port :: chain)).getD v else lexValue ty v
    let cs := if isColorManaged ty then
        match activeColorSpace (port :: chain) with
        | some c => " cs=".toList ++ c
        | none => []
      else []
    "value=".toList ++ v' ++ cs
  | none, none, none, none => "none".toList

def portLine (indent : Str) (kind : Str) (port : Elem) (chain : List Elem) : Str :=
  indent ++ kind ++ [' '] ++ port.name ++ [' '] ++ port.attrD "type" ++ [' ']
    ++ bindingOf port chain ++ ['\n']

def dumpNode (lib : List NodeDef) (indent : Str) (e : Elem) (chain : List Elem) : Str :=
  let d := match resolveRef lib (NodeInst.ofElem e chain) with
    | some nd => nd.name
    | none => ['?']
  indent ++ "node ".toList ++ e.name ++ [' '] ++ e.tag ++ [' '] ++ e.attrD "type"
    ++ " def=".toList ++ d ++ ['\n']
    ++ ((e.childrenOf "input").map fun i =>
          portLine (indent ++ "  ".toList) "in".toList i (e :: chain)).flatten

def dumpNodeDef (lib : List NodeDef) (e : Elem) (outer : List Elem) : Str :=
  let nd := NodeDef.ofElem e outer
  "nodedef ".toList ++ nd.name ++ " node=".toList ++ nd.node ++ " type=".toList ++ nd.outType lib
    ++ " version=".toList ++ orDash nd.version
    ++ " default=".toList ++ (if nd.isDefault then ['1'] else ['0'])
    ++ " inherit=".toList ++ orDash nd.inherit ++ ['\n']
    ++ ((activeInputs lib lib.length nd).map fun p =>
          "  in ".toList ++ p.name ++ [' '] ++ p.ty ++ [' ']
            ++ (match p.value with
                | some v => lexValue p.ty v
                | none => ['-']) ++ ['\n']).flatten
    ++ (nd.outputs.map fun p => "  out ".toList ++ p.name ++ [' '] ++ p.ty ++ ['\n']).flatten

def dumpNodeGraph (lib : List NodeDef) (e : Elem) (chain : List Elem) : Str :=
  "nodegraph ".toList ++ e.name ++ " nodedef=".toList ++ orDash (e.attr? "nodedef") ++ ['\n']
    ++ ((e.childrenOf "input").map fun i => portLine "  ".toList "in".toList i (e :: chain)).flatten
    ++ ((e.children.filter isNodeElem).map fun n =>
          dumpNode lib "  ".toList n (e :: chain)).flatten
    ++ ((e.childrenOf "output").map fun o => portLine "  ".toList "out".toList o (e :: chain)).flatten

/-- Dump the children `own` of `root`, resolving definitions against `lib`. -/
def dumpDoc (lib : List NodeDef) (root : Elem) (own : List Elem) : Str :=
  "doc version=".toList ++ orDash (root.attr? "version")
    ++ " colorspace=".toList ++ orDash (root.attr? "colorspace") ++ ['\n']
    ++ (own.map fun (e : Elem) =>
          if e.tag == ("nodedef" : Str) then dumpNodeDef lib e [root]
          else if e.tag == ("nodegraph" : Str) then dumpNodeGraph lib e [root]
          else if isNodeElem e then dumpNode lib [] e [root]
          else []).flatten

def nodeDefsOf (root : Elem) : List NodeDef :=
  (root.childrenOf "nodedef").map fun e => NodeDef.ofElem e [root]

end MtlxSpec
