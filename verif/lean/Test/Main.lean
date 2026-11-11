import MtlxSpec

/-! Runtime sanity checks of the computable definitions (`lake exe mtlxspec-test`). -/
open MtlxSpec

def check (name : String) (ok : Bool) : IO Bool := do
  if !ok then IO.eprintln s!"FAIL {name}"
  pure ok

def roundTrip (xml : String) : Bool :=
  match parseXml xml with
  | .ok e =>
    match parseXml (printXml e) with
    | .ok e' => printXml e' == printXml e
    | .error _ => false
  | .error _ => false

def main : IO UInt32 := do
  let mut ok := true
  ok := (← check "xml round trip" (roundTrip
    "<?xml version=\"1.0\"?><!-- c --><materialx version=\"1.39\"><a name=\"x\" v=\"&quot;q&quot; &amp; &lt;\"/><b name='y'><c name=\"z\"/></b></materialx>")) && ok
  ok := (← check "xml rejects mismatched tags"
    (match parseXml "<a><b></a></b>" with | .ok _ => false | .error _ => true)) && ok
  ok := (← check "float literal" (parseFloat "1.5e2".toList == some 150)) && ok
  ok := (← check "float literal neg exp" (parseFloat "25e-2".toList == some (1/4))) && ok
  ok := (← check "identity 3" (defaultValue .matrix33 == some (.agg [1,0,0,0,1,0,0,0,1]))) && ok
  ok := (← check "version" (parseVersion "1.39".toList == some (1, 39))) && ok
  let sem : Sem Int := fun op args _ =>
    if op == "add".toList then some ((args.map (·.2)).foldl (· + ·) 0) else none
  let g : List (GNode Int) :=
    [⟨"a".toList, "add".toList, [("in1".toList, .val 1), ("in2".toList, .iface "x".toList)]⟩,
     ⟨"b".toList, "add".toList, [("in1".toList, .node "a".toList "out".toList),
        ("in2".toList, .node "a".toList "out".toList)]⟩]
  let iface : Str → Option Int := fun n => if n == "x".toList then some 10 else none
  ok := (← check "graph eval" (evalNode sem g iface 3 "b".toList "out".toList == some 22)) && ok
  ok := (← check "graph eval needs fuel"
    (evalNode sem g iface 1 "b".toList "out".toList == none)) && ok
  if ok then IO.println "mtlxspec-test: all checks passed"; return 0
  else return 1
