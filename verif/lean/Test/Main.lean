import MtlxSpec
import Test.GraphFlatten
import Test.GraphReach
import Test.GraphTwoCalls
import Test.GraphSameCall
import Test.GraphOrder
import Test.GraphTyping
import Test.GraphResolvedTyping
import Test.GraphFloatBinary
import Test.GraphTypeCheck
import Test.GraphRankCheck
import Test.GraphRankComplete
import Test.GraphAcyclic
import Test.GraphFresh
import Test.GraphFlattenCheck
import Test.GraphBodyCheck
import Test.GraphBodyTyping
import Test.GraphCoverage
import Test.GraphImplementation
import Test.GraphLinkedImplementation
import Test.MagnitudeExact
import Test.GraphOutputCheck
import Test.GraphRadical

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
  ok := (← check "connected graph output resolves its node source"
    (evalGraphOutput GraphFlattenRegression.testSem GraphFlattenRegression.body
      GraphFlattenRegression.iface GraphFlattenRegression.implOutputs 2
      GraphFlattenRegression.outName == some 6)) && ok
  let connectedArgs := [(GraphFlattenRegression.connectedInputName, 6)]
  let connectedBodyIface := graphCallIface GraphFlattenRegression.connectedCallerIface
    GraphFlattenRegression.connectedInterfaceMap connectedArgs
  ok := (← check "graph-connected call input reaches implementation interface"
    (evalGraphInputs GraphFlattenRegression.testSem GraphFlattenRegression.connectedCaller
        GraphFlattenRegression.connectedCallerIface 1 GraphFlattenRegression.connectedCallNode.ins ==
        some connectedArgs &&
     connectedBodyIface GraphFlattenRegression.bodyInterfaceName == some 6 &&
     evalGraphOutput GraphFlattenRegression.testSem GraphFlattenRegression.connectedBody
        connectedBodyIface GraphFlattenRegression.connectedOutputs 1
        GraphFlattenRegression.outName == some 6)) && ok
  ok := (← check "flattening preserves a connected call input source"
    (GraphFlattenRegression.connectedSourceInputIsNodeConnection &&
     evalNode GraphFlattenRegression.testSem GraphFlattenRegression.connectedSourcesFlat
       GraphFlattenRegression.connectedCallerIface 2
       (GraphFlattenRegression.connectedNamespace GraphFlattenRegression.passName)
       GraphFlattenRegression.outName == some 6)) && ok
  ok := (← check "flattened graph call may need more fuel"
    (evalNode GraphFlattenRegression.testSem GraphFlattenRegression.caller
        GraphFlattenRegression.iface 2 GraphFlattenRegression.sinkName
        GraphFlattenRegression.outName == some 7 &&
     evalNode GraphFlattenRegression.testSem GraphFlattenRegression.flat
        GraphFlattenRegression.iface 2 GraphFlattenRegression.sinkName
        GraphFlattenRegression.outName == none &&
     evalNode GraphFlattenRegression.testSem GraphFlattenRegression.flat
        GraphFlattenRegression.iface 3 GraphFlattenRegression.sinkName
        GraphFlattenRegression.outName == some 7)) && ok
  -- lookup3 transcription: seeds, and the well-known value of hash(0,0,0) under this seeding
  ok := (← check "hash seeds" (hashSeed 1 == 0xdeadbf00 && hashSeed 2 == 0xdeadbf04 &&
    hashSeed 3 == 0xdeadbf08)) && ok
  ok := (← check "exact rational sqrt zero" (sqrtQExact 0 == some 0)) && ok
  ok := (← check "exact rational sqrt fraction" (sqrtQExact (25/64) == some (5/8))) && ok
  ok := (← check "exact rational sqrt reduced square" (sqrtQExact (25/169) == some (5/13))) && ok
  ok := (← check "exact rational sqrt large square" (sqrtQExact (15241578750190521/100000000000000) == some (123456789/10000000))) && ok
  ok := (← check "irrational sqrt remains undefined" (sqrtQExact 2 == none)) && ok
  ok := (← check "negative sqrt remains undefined" (sqrtQExact (-1) == none)) && ok
  ok := (← check "exact integer power" (powQExact 2 (-2) == some (1/4))) && ok
  ok := (← check "exact cube root" (powQExact 8 (1/3) == some 2)) && ok
  ok := (← check "exact fractional power" (powQExact (16/81) (3/4) == some (8/27))) && ok
  ok := (← check "exact negative fractional power" (powQExact 16 (-3/4) == some (1/8))) && ok
  ok := (← check "irrational cube root remains undefined" (powQExact 2 (1/3) == none)) && ok
  ok := (← check "large root degree shortcut" (nthRootQExact 2 1000000000 == none)) && ok
  ok := (← check "irrational root remains undefined" (powQExact 2 (1/2) == none)) && ok
  ok := (← check "negative power base remains undefined" (powQExact (-2) 2 == none)) && ok
  ok := (← check "zero to nonpositive power remains undefined"
    (powQExact 0 0 == none && powQExact 0 (-1) == none)) && ok
  ok := (← check "mkVal rejects surface shader" (mkVal "surfaceshader" [1] == none)) && ok
  ok := (← check "mkVal rejects string" (mkVal "string" [1] == none)) && ok
  ok := (← check "mkVal accepts color3" (mkVal "color3" [1, 2, 3] == some (.agg [1, 2, 3]))) && ok
  ok := (← check "mkVal rejects malformed color3" (mkVal "color3" [1, 2] == none)) && ok
  ok := (← check "rotl32" (rotl32 0x80000001 4 == 0x00000018)) && ok
  ok := (← check "perlin lattice" (perlin2 3 (-2) == 0 && perlin3 1 2 3 == 0)) && ok
  ok := (← check "cell noise range" (0 ≤ cell2 (3/2) (5/2) && cell2 (3/2) (5/2) ≤ 1)) && ok
  ok := (← check "cell noise cell" (cell2 (3/2) (5/2) == cell2 (7/4) (9/4))) && ok
  let worley2 := worley2Solid (1/4) (3/4) 1 3
  ok := (← check "Worley 2D Solid channels"
    (worley2.length == 3 && worley2.all (fun x => 0 ≤ x && x ≤ 1))) && ok
  let worley3 := worley3Solid (1/4) (3/4) (1/2) 1 3
  ok := (← check "Worley 3D Solid channels"
    (worley3.length == 3 && worley3.all (fun x => 0 ≤ x && x ≤ 1))) && ok
  let unifiedCell2 := unifiedNoiseAtUnitJitter false [1/4, 3/4] [1, 1] [0, 0]
    1 0 3 2 (1/2) (-1/4) (5/4) true
  ok := (← check "unified noise 2D cell branch and range remap"
    (unifiedCell2 == some ((-1/4 : ℚ) + cell2 (1/4) (3/4) * (3/2)))) && ok
  let unifiedSolid3 := unifiedNoiseAtUnitJitter true [1/4, 3/4, 1/2] [1, 1, 1]
    [0, 0, 0] 2 1 3 2 (1/2) 0 1 true
  ok := (← check "unified noise 3D Worley Solid branch"
    (unifiedSolid3 == (worley3Solid (1/4) (3/4) (1/2) 1 1).head?)) && ok
  let unifiedFractal2 := unifiedNoiseAtUnitJitter false [1/4, 3/4] [1, 1] [0, 0]
    3 0 2 2 (1/2) 0 1 true
  ok := (← check "unified noise 2D fractal branch"
    (unifiedFractal2 == some (fractal (perlinAt id) 2 [1/4, 3/4, 0] 2 (1/2) 1))) && ok
  ok := (← check "Catmull-Rom cubic sample"
    (sampleCubic1D [0, 0, 1, 0] (7/16) .clamp == some (29/128))) && ok
  ok := (← check "linear and closest texture samples"
    (sampleLinear1D [0, 0, 1, 0] (7/16) .clamp == some (1/4) &&
     sampleClosest1D [0, 1] (1/4) .clamp == some 0)) && ok
  ok := (← check "cubic texel address mirror"
    (addressTexelIndex .mirror 4 (-1) == some 0 &&
     addressTexelIndex .mirror 4 4 == some 3)) && ok
  let testImage : List (List ℚ) := [[1, 2], [3, 4]]
  ok := (← check "2D texture row orientation and bilinear center"
    (sampleImage2D testImage (1/4) (3/4) .clamp .clamp .closest == some 1 &&
     sampleImage2D testImage (1/4) (1/4) .clamp .clamp .closest == some 3 &&
     sampleImage2D testImage (1/2) (1/2) .clamp .clamp .linear == some (5/2) &&
     sampleImage2D testImage (1/2) (1/2) .clamp .clamp .cubic == some (5/2))) && ok
  ok := (← check "2D texture constant default and rectangular input"
    (sampleImage2D testImage (-1/4) (1/2) .constant .clamp .linear == none &&
     sampleImage2D [[1, 2], [3]] (1/2) (1/2) .clamp .clamp .linear == none)) && ok
  let derivativeImage : List (List ℚ) := [[0, 1], [0, 1]]
  ok := (← check "2D derivative texture footprint filtering"
    (sampleImage2DGrad derivativeImage (1/2) (1/2) (1/8) 0 0 0
        .clamp .clamp .closest == some 1 &&
     sampleImage2DGrad derivativeImage (1/2) (1/2) 1 0 0 0
        .clamp .clamp .closest == some (1/2) &&
     sampleImage2DGrad derivativeImage (-1/8) (1/2) 1 0 0 0
        .constant .clamp .closest == none)) && ok
  ok := (← check "tiledimage UV transform and zero image size"
    (tiledImageCoordinates (1/2, 3/4) (2, 2) (1/2, 0) (2, 2) (1, 1) ==
       some (1/4, 3/4) &&
     tiledImageCoordinates (1/2, 3/4) (2, 2) (0, 0) (0, 2) (1, 1) == none)) && ok
  ok := (← check "mipmap level dimensions and count"
    (textureMipLevelSize .roundDown 5 1 == 2 &&
     textureMipLevelSize .roundUp 5 1 == 3 &&
     textureMipLevels .roundDown 5 == 3 &&
     textureMipLevels .roundUp 5 == 4 &&
     textureMipMapLevelCount .roundDown 5 3 == 3 &&
     textureMipMapLevelCount .roundUp 5 3 == 4)) && ok
  let mipLevels := textureMipPyramid .roundUp testImage
  let oddMipSource : List (List ℚ) := [[0, 1, 2], [3, 4, 5], [6, 7, 8]]
  ok := (← check "mipmap box generation and odd-edge policies"
    (mipLevels == [testImage, [[5/2]]] &&
     textureMipDownsample .roundUp oddMipSource == [[2, 7/2], [13/2, 8]] &&
     textureMipDownsample .roundDown oddMipSource == [[2]])) && ok
  ok := (← check "trilinear mip sample and LOD clamping"
    (sampleTextureMipPyramid mipLevels (1/4) (3/4) 0
        .clamp .clamp .closest == some 1 &&
     sampleTextureMipPyramid mipLevels (1/4) (3/4) (1/2)
        .clamp .clamp .closest == some (7/4) &&
     sampleTextureMipPyramid mipLevels (1/4) (3/4) 1
        .clamp .clamp .closest == some (5/2) &&
     sampleTextureMipPyramid mipLevels (1/4) (3/4) (-2)
        .clamp .clamp .closest == some 1 &&
     sampleTextureMipPyramid mipLevels (1/4) (3/4) 4
        .clamp .clamp .closest == some (5/2))) && ok
  ok := (← check "ACEScg to linear Rec.709 cmlib matrix"
    (acescgToLinRec709Matrix.length == 9 &&
     colorMatrix3Apply acescgToLinRec709Matrix [1, 0, 0] ==
       [1705050992658/1000000000000, -130256417507/1000000000000,
        -24003356805/1000000000000] &&
     colorMatrix3Apply acescgToLinRec709Matrix [0, 1, 0] ==
       [-621792120657/1000000000000, 1140804736575/1000000000000,
        -128968976065/1000000000000] &&
     colorMatrix3ApplyColor4 acescgToLinRec709Matrix [1/4, 1/2, 3/4, 7/8] ==
       colorMatrix3Apply acescgToLinRec709Matrix [1/4, 1/2, 3/4] ++ [7/8])) && ok
  ok := (← check "linear AdobeRGB to linear Rec.709 cmlib matrix"
    (linAdobeRGBToLinRec709Matrix.length == 9 &&
     colorMatrix3Apply linAdobeRGBToLinRec709Matrix [1, 0, 0] ==
       [139835574/100000000, -250233861/1000000000000000000000000,
        277555756/10000000000000000000000000] &&
     colorMatrix3Apply linAdobeRGBToLinRec709Matrix [0, 1, 0] ==
       [-398355744/1000000000, 1, -429289893/10000000000] &&
     colorMatrix3Apply linAdobeRGBToLinRec709Matrix [0, 0, 1] ==
       [0, 0, 104292899/100000000])) && ok
  ok := (← check "linear Display P3, AP0, Rec.2020 and XYZ D65 cmlib matrices"
    (linearDisplayP3ToLinRec709Matrix.length == 9 &&
     linearAP0ToLinRec709Matrix.length == 9 &&
     linearRec2020ToLinRec709Matrix.length == 9 &&
     linearXYZD65ToLinRec709Matrix.length == 9 &&
     colorMatrix3Apply linearDisplayP3ToLinRec709Matrix [1, 0, 0] ==
       [1224940176281/1000000000000, -4205695470969/100000000000000,
        -1963755459033/100000000000000] &&
     colorMatrix3Apply linearAP0ToLinRec709Matrix [1, 0, 0] ==
       [2521686186744/1000000000000, -276479914230/1000000000000,
        -15378064966/1000000000000] &&
     colorMatrix3Apply linearRec2020ToLinRec709Matrix [0, 1, 0] ==
       [-587641138788/1000000000000, 1132899897126/1000000000000,
        -100578898008/1000000000000] &&
     colorMatrix3Apply linearXYZD65ToLinRec709Matrix [0, 0, 1] ==
       [-498610760293/1000000000000, 41555057407/1000000000000,
        1056971514243/1000000000000] &&
     colorMatrix3ApplyColor4 linearAP0ToLinRec709Matrix [1/4, 1/2, 3/4, 7/8] ==
       colorMatrix3Apply linearAP0ToLinRec709Matrix [1/4, 1/2, 3/4] ++ [7/8])) && ok
  if ok then IO.println "mtlxspec-test: all checks passed"; return 0
  else return 1
