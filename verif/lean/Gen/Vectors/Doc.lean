import MtlxSpec
import Gen.Inc

/-! Document-level vectors: scoping, XInclude, signature resolution, canonical dumps. -/
namespace Gen.DocVec
open MtlxSpec Gen

def px (s : String) : Elem :=
  match parseXml s with
  | .ok e => e
  | .error _ => .mk "PARSE_ERROR" [] []

/-- Scope chain (innermost first) of the element reached by following `path` names from root. -/
def chainAt (root : Elem) (path : List String) : List Elem :=
  path.foldl (fun chain nm =>
    match chain with
    | [] => []
    | e :: _ =>
      match e.child? nm.toList with
      | some c => c :: chain
      | none => []) [root]

def scopeDocs : List (String × List String) :=
  [(r#"<materialx version="1.39"><nodegraph name="g"><image name="in1" type="color3"><input name="file" type="filename" value="textures/color/color1.tif"/></image></nodegraph></materialx>"#,
      ["g", "in1", "file"]),
   (r#"<materialx version="1.39"><nodegraph name="g" fileprefix="textures/color/"><image name="in1" type="color3"><input name="file" type="filename" value="color1.tif"/></image><image name="in2" type="color3"><input name="file" type="filename" fileprefix="textures/" value="color2/color2.tif"/></image></nodegraph></materialx>"#,
      ["g", "in1", "file"]),
   (r#"<materialx version="1.39"><nodegraph name="g" fileprefix="textures/color/"><image name="in1" type="color3"><input name="file" type="filename" value="color1.tif"/></image><image name="in2" type="color3"><input name="file" type="filename" fileprefix="textures/" value="color2/color2.tif"/></image></nodegraph></materialx>"#,
      ["g", "in2", "file"]),
   (r#"<materialx version="1.39" fileprefix="root/"><image name="i" type="color3" fileprefix="node/"><input name="file" type="filename" value="a.png"/></image></materialx>"#,
      ["i", "file"]),
   (r#"<materialx version="1.39" fileprefix="root/"><image name="i" type="color3"><input name="file" type="string" value="a.png"/></image></materialx>"#,
      ["i", "file"]),
   (r#"<materialx version="1.39" fileprefix="root/" colorspace="lin_rec709"><image name="i" type="color3"><input name="file" type="filename" value="a.png" colorspace="srgb_texture"/><input name="default" type="color3" value="0.5,0.5,0.5"/></image></materialx>"#,
      ["i", "file"]),
   (r#"<materialx version="1.39" fileprefix="root/" colorspace="lin_rec709"><image name="i" type="color3"><input name="file" type="filename" value="a.png" colorspace="srgb_texture"/><input name="default" type="color3" value="0.5,0.5,0.5"/></image></materialx>"#,
      ["i", "default"]),
   (r#"<materialx version="1.39" colorspace="lin_rec709"><nodegraph name="g" colorspace="acescg"><constant name="c" type="color3" colorspace="data"><input name="value" type="color3" value="1,0,0"/></constant><constant name="d" type="color3"><input name="value" type="color3" value="1,0,0"/></constant></nodegraph></materialx>"#,
      ["g", "c", "value"]),
   (r#"<materialx version="1.39" colorspace="lin_rec709"><nodegraph name="g" colorspace="acescg"><constant name="c" type="color3" colorspace="data"><input name="value" type="color3" value="1,0,0"/></constant><constant name="d" type="color3"><input name="value" type="color3" value="1,0,0"/></constant></nodegraph></materialx>"#,
      ["g", "d", "value"]),
   (r#"<materialx version="1.39"><constant name="c" type="color3"><input name="value" type="color3" value="1,0,0"/></constant></materialx>"#,
      ["c", "value"]),
   (r#"<materialx version="1.39" colorspace="none"><constant name="c" type="color3"><input name="value" type="color3" value="1,0,0"/></constant></materialx>"#,
      ["c", "value"]),
   (r#"<materialx version="1.39"><nodegraph name="g" fileprefix="img/"><token name="Name" type="string" value="cloth"/><token name="Ext" type="string" value="png"/><input name="f" type="filename" value="[Name].[Ext]"/></nodegraph></materialx>"#,
      ["g", "f"]),
   (r#"<materialx version="1.39"><token name="Ext" type="string" value="jpg"/><nodegraph name="g"><image name="i" type="color3"><token name="Ext" type="string" value="png"/><input name="file" type="filename" value="a.[Ext].[Missing].[Ext]"/></image></nodegraph></materialx>"#,
      ["g", "i", "file"]),
   (r#"<materialx version="1.39"><token name="Ext" type="string" value="jpg"/><nodegraph name="g"><image name="i" type="color3"><input name="file" type="filename" value="a.[Ext]"/><input name="s" type="string" value="b.[Ext]"/></image></nodegraph></materialx>"#,
      ["g", "i", "file"]),
   (r#"<materialx version="1.39"><token name="Ext" type="string" value="jpg"/><nodegraph name="g"><image name="i" type="color3"><input name="file" type="filename" value="a.[Ext]"/><input name="s" type="string" value="b.[Ext]"/></image></nodegraph></materialx>"#,
      ["g", "i", "s"])]

def scopeRows : String := Id.run do
  let mut out := ""
  let mut id := 0
  for (xml, path) in scopeDocs do
    let chain := chainAt (px xml) path
    let fn := resolvedFilename chain
    let cs := activeColorSpace chain
    out := out ++ row "MTLX_SCOPE" [toString id, cstr xml, cstr ("/".intercalate path),
      bit fn.isSome, cstrL (fn.getD []), cstrL (cs.getD [])]
    id := id + 1
  return out

structure IncCase where
  main : String
  hrefA : String := ""
  xmlA : String := ""
  hrefB : String := ""
  xmlB : String := ""

def incCases : List IncCase :=
  [{ main := r#"<materialx version="1.39"><constant name="a" type="float"/></materialx>"# },
   { main := r#"<materialx version="1.39"><add name="shared" type="float"/><xi:include href="a.mtlx"/><add name="local" type="float"/></materialx>"#,
     hrefA := "a.mtlx",
     xmlA := r#"<materialx version="1.39" colorspace="lin_rec709"><constant name="c1" type="float"/><image name="shared" type="color3" colorspace="srgb_texture"/></materialx>"# },
   { main := r#"<materialx version="1.39"><xi:include href="a.mtlx"/><xi:include href="b.mtlx"/><constant name="z" type="float"/></materialx>"#,
     hrefA := "a.mtlx",
     xmlA := r#"<materialx version="1.39" namespace="libA"><constant name="x" type="float"/></materialx>"#,
     hrefB := "b.mtlx",
     xmlB := r#"<materialx version="1.39" fileprefix="tex/"><image name="x" type="color3"/><image name="y" type="color3" fileprefix="own/"/></materialx>"# },
   { main := r#"<materialx version="1.39"><xi:include href="a.mtlx"/></materialx>"#,
     hrefA := "a.mtlx",
     xmlA := r#"<materialx version="1.39"><xi:include href="b.mtlx"/><constant name="fromA" type="float"/></materialx>"#,
     hrefB := "b.mtlx",
     xmlB := r#"<materialx version="1.39" colorspace="acescg"><constant name="fromB" type="float"/></materialx>"# },
   { main := r#"<materialx version="1.39"><xi:include href="a.mtlx"/></materialx>"#,
     hrefA := "a.mtlx",
     xmlA := r#"<materialx version="1.39"><xi:include href="b.mtlx"/></materialx>"#,
     hrefB := "b.mtlx",
     xmlB := r#"<materialx version="1.39"><xi:include href="a.mtlx"/></materialx>"# },
   { main := r#"<materialx version="1.39"><xi:include href="missing.mtlx"/></materialx>"# },
   { main := r#"<materialx version="1.39"><constant name="d" type="float"/><constant name="d" type="color3"/><constant name="e" type="float"/></materialx>"# }]

/-- Canonical listing of the expanded root: `tag:name[k=v;...]` joined by commas, with only the
distributed attributes shown. -/
def listing (e : Elem) : String :=
  ",".intercalate (e.children.map fun c =>
    let extras := distributedKeys.filterMap fun k =>
      (c.attr? k).map fun v => String.ofList k ++ "=" ++ String.ofList v
    String.ofList c.tag ++ ":" ++ String.ofList c.name ++ "[" ++ ";".intercalate extras ++ "]")

def incRows : String := Id.run do
  let mut out := ""
  let mut id := 0
  for c in incCases do
    let load : Str → Option Elem := fun h =>
      if c.hrefA != "" && h == c.hrefA.toList then some (px c.xmlA)
      else if c.hrefB != "" && h == c.hrefB.toList then some (px c.xmlB)
      else none
    let r := expand load 64 [] (px c.main)
    let (ok, text) := match r with
      | .ok e => (true, listing e)
      | .error _ => (false, "")
    out := out ++ row "MTLX_INCLUDE" [toString id, cstr c.main, cstr c.hrefA, cstr c.xmlA,
      cstr c.hrefB, cstr c.xmlB, bit ok, cstr text]
    id := id + 1
  return out

def resolveLib : String :=
  r#"<materialx version="1.39">
<nodedef name="ND_multiply_color3" node="multiply"><input name="in1" type="color3" value="0,0,0"/><input name="in2" type="color3" value="1,1,1"/><output name="out" type="color3"/></nodedef>
<nodedef name="ND_multiply_color3FA" node="multiply"><input name="in1" type="color3" value="0,0,0"/><input name="in2" type="float" value="1.0"/><output name="out" type="color3"/></nodedef>
<nodedef name="ND_multiply_float" node="multiply"><input name="in1" type="float" value="0.0"/><input name="in2" type="float" value="1.0"/><output name="out" type="float"/></nodedef>
<nodedef name="ND_thing_v1" node="thing" version="1.0"><input name="a" type="float" value="1"/><output name="out" type="float"/></nodedef>
<nodedef name="ND_thing_v2" node="thing" version="2.0" isdefaultversion="true" inherit="ND_thing_v1"><input name="b" type="float" value="2"/><output name="out" type="float"/></nodedef>
<nodedef name="ND_split" node="split"><input name="in" type="color3" value="0,0,0"/><output name="r" type="float"/><output name="g" type="float"/></nodedef>
</materialx>"#

def resolveNodes : List String :=
  [r#"<multiply name="n" type="color3"><input name="in1" type="color3" value="1,1,1"/><input name="in2" type="color3" value="1,1,1"/></multiply>"#,
   r#"<multiply name="n" type="color3"><input name="in1" type="color3" value="1,1,1"/><input name="in2" type="float" value="2"/></multiply>"#,
   r#"<multiply name="n" type="color3"/>"#,
   r#"<multiply name="n" type="color3"><input name="in1" type="color3" value="1,1,1"/></multiply>"#,
   r#"<multiply name="n" type="float"><input name="in2" type="float" value="2"/></multiply>"#,
   r#"<multiply name="n" type="vector2"/>"#,
   r#"<multiply name="n" type="color3"><input name="in2" type="vector3" value="1,1,1"/></multiply>"#,
   r#"<multiply name="n" type="color3" nodedef="ND_multiply_color3FA"/>"#,
   r#"<multiply name="n" type="color3" nodedef="ND_nope"/>"#,
   r#"<thing name="n" type="float"/>"#,
   r#"<thing name="n" type="float" version="1.0"/>"#,
   r#"<thing name="n" type="float" version="2"/>"#,
   r#"<thing name="n" type="float" version="2.0"><input name="a" type="float" value="3"/></thing>"#,
   r#"<thing name="n" type="float" version="3.0"/>"#,
   r#"<split name="n" type="multioutput"/>"#,
   r#"<split name="n" type="float"/>"#,
   r#"<unknown name="n" type="float"/>"#]

def resolveRows : String := Id.run do
  let lib := nodeDefsOf (px resolveLib)
  let mut out := ""
  let mut id := 0
  for n in resolveNodes do
    let inst := NodeInst.ofElem (px n)
    let s := (resolveStrict lib inst).map (·.name)
    let r := (resolveRef lib inst).map (·.name)
    let g := (resolveRough lib inst).map (·.name)
    out := out ++ row "MTLX_RESOLVE" [toString id, cstr n, cstrL (s.getD []), cstrL (r.getD []),
      cstrL (g.getD [])]
    id := id + 1
  return out

def dumpDocs : List String :=
  [resolveLib,
   r#"<materialx version="1.39" colorspace="lin_rec709">
<nodedef name="ND_blendadd_color4" node="blend_add"><input name="fg" type="color4" value="0,0,0,0"/><input name="bg" type="color4" value="0,0,0,0"/><input name="amount" type="float" value="1.0"/><output name="out" type="color4" defaultinput="bg"/></nodedef>
<nodedef name="ND_multiply_color4FA" node="multiply"><input name="in1" type="color4" value="0,0,0,0"/><input name="in2" type="float" value="1.0"/><output name="out" type="color4"/></nodedef>
<nodedef name="ND_add_color4" node="add"><input name="in1" type="color4" value="0,0,0,0"/><input name="in2" type="color4" value="0,0,0,0"/><output name="out" type="color4"/></nodedef>
<nodegraph name="NG_blendadd_color4" nodedef="ND_blendadd_color4">
  <multiply name="n1" type="color4"><input name="in1" type="color4" interfacename="fg"/><input name="in2" type="float" interfacename="amount"/></multiply>
  <add name="n2" type="color4"><input name="in1" type="color4" nodename="n1"/><input name="in2" type="color4" interfacename="bg"/></add>
  <output name="out" type="color4" nodename="n2"/>
</nodegraph>
<nodegraph name="compound" fileprefix="tex/">
  <input name="tint" type="color3" value=" 1 , 0.5,0 " colorspace="srgb_texture"/>
  <image name="img" type="color3"><input name="file" type="filename" value="wood.png" colorspace="srgb_texture"/><input name="default" type="color3" value="0.5, 0.5, 0.5"/></image>
  <blend_add name="b" type="color4"><input name="fg" type="color4" value="1,1,1,1"/></blend_add>
  <output name="out" type="color3" nodename="img"/>
  <output name="out2" type="color4" nodename="b" output="out"/>
</nodegraph>
<blend_add name="top" type="color4"><input name="bg" type="color4" nodegraph="compound" output="out2"/><input name="amount" type="float" value=" 0.5 "/></blend_add>
<surfacematerial name="mat" type="material"><input name="surfaceshader" type="surfaceshader" nodename="top"/></surfacematerial>
<look name="skipme"/>
</materialx>"#,
   r#"<materialx version="1.39">
<nodedef name="ND_base" node="shade"><input name="a" type="float" value="1"/><input name="b" type="float" value="2"/><output name="out" type="surfaceshader"/></nodedef>
<nodedef name="ND_derived" node="shade" version="2.0" isdefaultversion="true" inherit="ND_base"><input name="b" type="color3" value="1,1,1"/><input name="c" type="float" value="3"/></nodedef>
<nodedef name="ND_none" node="nothing"/>
<nodedef name="ND_toon" node="toon" namespace="npr"><input name="x" type="float" value="0"/><output name="out" type="color3"/></nodedef>
<npr:toon name="t1" type="color3"><input name="x" type="float" value="1"/></npr:toon>
<toon name="t2" type="color3"/>
<shade name="s1" type="surfaceshader"><input name="b" type="color3" value="0,0,0"/></shade>
<shade name="s2" type="surfaceshader"><input name="b" type="float" value="0"/></shade>
<nothing name="n1" type="color3"/>
<nodedef name="ND_tk" node="tk"><token name="Name" type="string" value="grid"/><token name="Ext" type="string" value="exr"/><output name="out" type="color3"/></nodedef>
<nodegraph name="NG_tk" nodedef="ND_tk"><image name="i" type="color3"><input name="file" type="filename" value="[Name].[Ext]"/></image><output name="out" type="color3" nodename="i"/></nodegraph>
<nodegraph name="tok" fileprefix="img/"><token name="Name" type="string" value="cloth"/>
  <image name="i" type="color3"><token name="Ext" type="string" value="png"/><input name="file" type="filename" value="[Name].[Ext]"/></image>
  <output name="out" type="color3" nodename="i"/>
</nodegraph>
</materialx>"#]

def dumpRows : String := Id.run do
  let mut out := ""
  let mut id := 0
  for d in dumpDocs do
    let root := px d
    out := out ++ row "MTLX_DUMP" [toString id, cstr d,
      cstrL (dumpDoc (nodeDefsOf root) root root.children)]
    id := id + 1
  return out

def files : List (String × String) :=
  [("mtlx-doc.inc", header "Gen.Vectors.Doc" ++
      "// MTLX_SCOPE(id, xml, path, has_filename, resolved_filename, active_colorspace)\n" ++
      scopeRows ++
      "// MTLX_INCLUDE(id, main, hrefA, xmlA, hrefB, xmlB, ok, listing)\n" ++ incRows ++
      "// MTLX_RESOLVE(id, node_xml, strict_nodedef, reference_nodedef, rough_nodedef)  -- library: MTLX_RESOLVE_LIB\n" ++
      row "MTLX_RESOLVE_LIB" [cstr resolveLib] ++ resolveRows ++
      "// MTLX_DUMP(id, xml, dump)\n" ++ dumpRows)]

end Gen.DocVec
