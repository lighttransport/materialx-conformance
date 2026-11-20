import MtlxSpec.AlbedoCertificates.Cell1_32_31
import MtlxSpec.AlbedoCertificates.Cell1_32_32
import MtlxSpec.AlbedoCellOracle
namespace MtlxSpec.Certified.AlbedoCertificates
namespace Cell1_32_34
open MtlxSpec.AlbedoTableLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
noncomputable def params : RationalAlbedoParameters := installedAlbedoCellParameters 1 32 34
private noncomputable def node0 : Expr := .var 1
private noncomputable def node1 : Expr := .lit 1065353216
private noncomputable def node2 : Expr := .var 3
private noncomputable def node3 : Expr := .sub node1 node2
private noncomputable def node4 : Expr := .var 0
private noncomputable def node5 : Expr := .mul node4 node4
private noncomputable def node6 : Expr := .sub node1 node5
private noncomputable def node7 : Expr := .sqrt node6
private noncomputable def node8 : Expr := .mul node0 node7
private noncomputable def node9 : Expr := .mul node8 node8
private noncomputable def node10 : Expr := .add node9 node5
private noncomputable def node11 : Expr := .sqrt node10
private noncomputable def node12 : Expr := .divide node4 node11
private noncomputable def node13 : Expr := .add node1 node12
private noncomputable def node14 : Expr := .mul node3 node13
private noncomputable def node15 : Expr := .sub node14 node12
private noncomputable def node16 : Expr := .mul node15 node15
private noncomputable def node17 : Expr := .sub node1 node16
private noncomputable def node18 : Expr := .sqrt node17
private noncomputable def node19 : Expr := .var 4
private noncomputable def node20 : Expr := .mul node18 node19
private noncomputable def node21 : Expr := .divide node8 node11
private noncomputable def node22 : Expr := .add node20 node21
private noncomputable def node23 : Expr := .mul node0 node22
private noncomputable def node24 : Expr := .mul node23 node23
private noncomputable def node25 : Expr := .var 5
private noncomputable def node26 : Expr := .mul node18 node25
private noncomputable def node27 : Expr := .mul node0 node26
private noncomputable def node28 : Expr := .mul node27 node27
private noncomputable def node29 : Expr := .add node24 node28
private noncomputable def node30 : Expr := .lit 0
private noncomputable def node31 : Expr := .ifLE0 node14 node30 node14
private noncomputable def node32 : Expr := .mul node31 node31
private noncomputable def node33 : Expr := .add node29 node32
private noncomputable def node34 : Expr := .sqrt node33
private noncomputable def node35 : Expr := .divide node23 node34
private noncomputable def node36 : Expr := .divide node27 node34
private noncomputable def node37 : Expr := .divide node31 node34
private noncomputable def node38 : Expr := .var 2
private noncomputable def node39 : Expr := .mul node38 node38
private noncomputable def node40 : Expr := .mul node7 node2
private noncomputable def node41 : Expr := .mul node4 node25
private noncomputable def node42 : Expr := .add node40 node41
private noncomputable def node43 : Expr := .mul node42 node42
private noncomputable def node44 : Expr := .sub node1 node43
private noncomputable def node45 : Expr := .mul node39 node44
private noncomputable def node46 : Expr := .sub node1 node45
private noncomputable def node47 : Expr := .lit 1056964608
private noncomputable def node48 : Expr := .mul node38 node42
private noncomputable def node49 : Expr := .sqrt node46
private noncomputable def node50 : Expr := .sub node48 node49
private noncomputable def node51 : Expr := .add node48 node49
private noncomputable def node52 : Expr := .divide node50 node51
private noncomputable def node53 : Expr := .mul node52 node52
private noncomputable def node54 : Expr := .mul node38 node49
private noncomputable def node55 : Expr := .sub node42 node54
private noncomputable def node56 : Expr := .add node42 node54
private noncomputable def node57 : Expr := .divide node55 node56
private noncomputable def node58 : Expr := .mul node57 node57
private noncomputable def node59 : Expr := .add node53 node58
private noncomputable def node60 : Expr := .mul node47 node59
private noncomputable def node61 : Expr := .ifLE0 node46 node1 node60
private noncomputable def node62 : Expr := .lit 1073741824
private noncomputable def node63 : Expr := .mul node62 node42
private noncomputable def node64 : Expr := .mul node63 node25
private noncomputable def node65 : Expr := .sub node64 node4
private noncomputable def node66 : Expr := .mul node0 node30
private noncomputable def node67 : Expr := .mul node66 node66
private noncomputable def node68 : Expr := .add node9 node67
private noncomputable def node69 : Expr := .add node68 node5
private noncomputable def node70 : Expr := .sqrt node69
private noncomputable def node71 : Expr := .add node4 node70
private noncomputable def node72 : Expr := .mul node65 node71
private noncomputable def node73 : Expr := .mul node63 node2
private noncomputable def node74 : Expr := .sub node73 node7
private noncomputable def node75 : Expr := .mul node0 node74
private noncomputable def node76 : Expr := .mul node75 node75
private noncomputable def node77 : Expr := .mul node63 node19
private noncomputable def node78 : Expr := .sub node77 node30
private noncomputable def node79 : Expr := .mul node0 node78
private noncomputable def node80 : Expr := .mul node79 node79
private noncomputable def node81 : Expr := .add node76 node80
private noncomputable def node82 : Expr := .mul node65 node65
private noncomputable def node83 : Expr := .add node81 node82
private noncomputable def node84 : Expr := .sqrt node83
private noncomputable def node85 : Expr := .mul node4 node84
private noncomputable def node86 : Expr := .mul node65 node70
private noncomputable def node87 : Expr := .add node85 node86
private noncomputable def node88 : Expr := .divide node72 node87
private noncomputable def node89 : Expr := .ifLE0 node65 node30 node88
private noncomputable def node90 : Expr := .ifLE0 node46 node30 node46
private noncomputable def node91 : Expr := .sqrt node90
private noncomputable def node92 : Expr := .sub node48 node91
private noncomputable def node93 : Expr := .mul node92 node25
private noncomputable def node94 : Expr := .mul node38 node4
private noncomputable def node95 : Expr := .sub node93 node94
private noncomputable def node96 : Expr := .neg node95
private noncomputable def node97 : Expr := .mul node96 node71
private noncomputable def node98 : Expr := .mul node92 node2
private noncomputable def node99 : Expr := .mul node38 node7
private noncomputable def node100 : Expr := .sub node98 node99
private noncomputable def node101 : Expr := .mul node0 node100
private noncomputable def node102 : Expr := .mul node101 node101
private noncomputable def node103 : Expr := .mul node92 node19
private noncomputable def node104 : Expr := .mul node38 node30
private noncomputable def node105 : Expr := .sub node103 node104
private noncomputable def node106 : Expr := .mul node0 node105
private noncomputable def node107 : Expr := .mul node106 node106
private noncomputable def node108 : Expr := .add node102 node107
private noncomputable def node109 : Expr := .mul node96 node96
private noncomputable def node110 : Expr := .add node108 node109
private noncomputable def node111 : Expr := .sqrt node110
private noncomputable def node112 : Expr := .mul node4 node111
private noncomputable def node113 : Expr := .mul node96 node70
private noncomputable def node114 : Expr := .add node112 node113
private noncomputable def node115 : Expr := .divide node97 node114
private noncomputable def node116 : Expr := .ifLE0 node96 node30 node115
private noncomputable def leaf0Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-1168893 : Rat) / 4194304),((-11825737 : Rat) / 67108864)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((10716659 : Rat) / 33554432),((15759281 : Rat) / 33554432)⟩),
  (node23,⟨((5358329 : Rat) / 33554432),((1015735 : Rat) / 4194304)⟩),
  (node24,⟨((855675 : Rat) / 33554432),((7871381 : Rat) / 134217728)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((1161371 : Rat) / 2097152),((2973839 : Rat) / 4194304)⟩),
  (node27,⟨((9290967 : Rat) / 33554432),((12267087 : Rat) / 33554432)⟩),
  (node28,⟨((10290391 : Rat) / 134217728),((8969393 : Rat) / 67108864)⟩),
  (node29,⟨((6856545 : Rat) / 67108864),((12905085 : Rat) / 67108864)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((13814475 : Rat) / 134217728),((1639931 : Rat) / 8388608)⟩),
  (node34,⟨((1345619 : Rat) / 4194304),((231813 : Rat) / 524288)⟩),
  (node35,⟨((12118851 : Rat) / 33554432),((6332107 : Rat) / 8388608)⟩),
  (node36,⟨((10506619 : Rat) / 16777216),((9559151 : Rat) / 8388608)⟩),
  (node37,⟨((16686157 : Rat) / 268435456),((11822293 : Rat) / 67108864)⟩),
]
private noncomputable def leaf0F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((12118851 : Rat) / 33554432),((6332107 : Rat) / 8388608)⟩),
  (node40,⟨((10146073 : Rat) / 33554432),((10729315 : Rat) / 16777216)⟩),
  (node25,⟨((16686157 : Rat) / 268435456),((11822293 : Rat) / 67108864)⟩),
  (node41,⟨((1108065 : Rat) / 33554432),((6465317 : Rat) / 67108864)⟩),
  (node42,⟨((11254137 : Rat) / 33554432),((12345645 : Rat) / 16777216)⟩),
  (node43,⟨((15098523 : Rat) / 134217728),((283895 : Rat) / 524288)⟩),
  (node44,⟨((15385151 : Rat) / 33554432),((7444951 : Rat) / 8388608)⟩),
  (node45,⟨((2134785 : Rat) / 2097152),((2121905 : Rat) / 1048576)⟩),
  (node46,⟨((-8586633 : Rat) / 8388608),((-9634047 : Rat) / 536870912)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf0R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((12118851 : Rat) / 33554432),((6332107 : Rat) / 8388608)⟩),
  (node40,⟨((10146073 : Rat) / 33554432),((10729315 : Rat) / 16777216)⟩),
  (node25,⟨((16686157 : Rat) / 268435456),((11822293 : Rat) / 67108864)⟩),
  (node41,⟨((1108065 : Rat) / 33554432),((6465317 : Rat) / 67108864)⟩),
  (node42,⟨((11254137 : Rat) / 33554432),((12345645 : Rat) / 16777216)⟩),
  (node63,⟨((1406767 : Rat) / 2097152),((6172823 : Rat) / 4194304)⟩),
  (node64,⟨((11193053 : Rat) / 268435456),((1087441 : Rat) / 4194304)⟩),
  (node65,⟨((-8475475 : Rat) / 16777216),((-9126263 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf0 : RationalAlbedoRangeWitness := {
  sine := ⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩
  cosine := ⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩
  half := fun _ => leaf0Half
  fresnel := (some leaf0F)
  reflection := (some leaf0R)
  transmission := none }
private noncomputable def leaf1Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-1121187 : Rat) / 4194304),((-11143523 : Rat) / 67108864)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((11098307 : Rat) / 33554432),((16100387 : Rat) / 33554432)⟩),
  (node23,⟨((5549153 : Rat) / 33554432),((16603525 : Rat) / 67108864)⟩),
  (node24,⟨((14683293 : Rat) / 536870912),((16431633 : Rat) / 268435456)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((4377491 : Rat) / 8388608),((713117 : Rat) / 1048576)⟩),
  (node27,⟨((8754981 : Rat) / 33554432),((11766431 : Rat) / 33554432)⟩),
  (node28,⟨((4568677 : Rat) / 67108864),((4126099 : Rat) / 33554432)⟩),
  (node29,⟨((800511 : Rat) / 8388608),((12360107 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((12808175 : Rat) / 134217728),((12413699 : Rat) / 67108864)⟩),
  (node34,⟨((10365459 : Rat) / 33554432),((7215735 : Rat) / 16777216)⟩),
  (node35,⟨((1612783 : Rat) / 4194304),((6718491 : Rat) / 8388608)⟩),
  (node36,⟨((10178047 : Rat) / 16777216),((9522395 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12277957 : Rat) / 134217728)⟩),
]
private noncomputable def leaf1F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((1612783 : Rat) / 4194304),((6718491 : Rat) / 8388608)⟩),
  (node40,⟨((10801957 : Rat) / 33554432),((711501 : Rat) / 1048576)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12277957 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1678627 : Rat) / 33554432)⟩),
  (node42,⟨((2700489 : Rat) / 8388608),((12223331 : Rat) / 16777216)⟩),
  (node43,⟨((1738701 : Rat) / 16777216),((556595 : Rat) / 1048576)⟩),
  (node44,⟨((15743391 : Rat) / 33554432),((3759629 : Rat) / 4194304)⟩),
  (node45,⟨((2184493 : Rat) / 2097152),((8572333 : Rat) / 4194304)⟩),
  (node46,⟨((-8756059 : Rat) / 8388608),((-11179647 : Rat) / 268435456)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf1R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((1612783 : Rat) / 4194304),((6718491 : Rat) / 8388608)⟩),
  (node40,⟨((10801957 : Rat) / 33554432),((711501 : Rat) / 1048576)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12277957 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1678627 : Rat) / 33554432)⟩),
  (node42,⟨((2700489 : Rat) / 8388608),((12223331 : Rat) / 16777216)⟩),
  (node63,⟨((10801955 : Rat) / 16777216),((3055833 : Rat) / 2097152)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1118165 : Rat) / 8388608)⟩),
  (node65,⟨((-9175041 : Rat) / 16777216),((-13353131 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf1 : RationalAlbedoRangeWitness := {
  sine := ⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩
  cosine := ⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩
  half := fun _ => leaf1Half
  fresnel := (some leaf1F)
  reflection := (some leaf1R)
  transmission := none }
private noncomputable def leaf2Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15728639 : Rat) / 16777216),((15990785 : Rat) / 16777216)⟩),
  (node3,⟨((12582895 : Rat) / 268435456),((8388617 : Rat) / 134217728)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((11066661 : Rat) / 134217728),((7585661 : Rat) / 67108864)⟩),
  (node15,⟨((-12182059 : Rat) / 16777216),((-2709377 : Rat) / 4194304)⟩),
  (node16,⟨((7000659 : Rat) / 16777216),((8845483 : Rat) / 16777216)⟩),
  (node17,⟨((15863465 : Rat) / 33554432),((4888279 : Rat) / 8388608)⟩),
  (node18,⟨((2883925 : Rat) / 4194304),((3201791 : Rat) / 4194304)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-12352321 : Rat) / 33554432),((-8602575 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((15430965 : Rat) / 67108864),((6534787 : Rat) / 16777216)⟩),
  (node23,⟨((3857741 : Rat) / 33554432),((13477999 : Rat) / 67108864)⟩),
  (node24,⟨((7096369 : Rat) / 536870912),((5413785 : Rat) / 134217728)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((9797289 : Rat) / 16777216),((12277933 : Rat) / 16777216)⟩),
  (node27,⟨((1224661 : Rat) / 4194304),((12661619 : Rat) / 33554432)⟩),
  (node28,⟨((11442523 : Rat) / 134217728),((9555615 : Rat) / 67108864)⟩),
  (node29,⟨((6608307 : Rat) / 67108864),((12262509 : Rat) / 67108864)⟩),
  (node31,⟨((11066661 : Rat) / 134217728),((7585661 : Rat) / 67108864)⟩),
  (node32,⟨((7299839 : Rat) / 1073741824),((13719143 : Rat) / 1073741824)⟩),
  (node33,⟨((14129093 : Rat) / 134217728),((3279989 : Rat) / 16777216)⟩),
  (node34,⟨((10886845 : Rat) / 33554432),((14836319 : Rat) / 33554432)⟩),
  (node35,⟨((1090603 : Rat) / 4194304),((2596291 : Rat) / 4194304)⟩),
  (node36,⟨((11078973 : Rat) / 16777216),((9756121 : Rat) / 8388608)⟩),
  (node37,⟨((6257203 : Rat) / 33554432),((11689915 : Rat) / 33554432)⟩),
]
private noncomputable def leaf2F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((1090603 : Rat) / 4194304),((2596291 : Rat) / 4194304)⟩),
  (node40,⟨((3652273 : Rat) / 16777216),((4399235 : Rat) / 8388608)⟩),
  (node25,⟨((6257203 : Rat) / 33554432),((11689915 : Rat) / 33554432)⟩),
  (node41,⟨((13296555 : Rat) / 134217728),((6392923 : Rat) / 33554432)⟩),
  (node42,⟨((2657171 : Rat) / 8388608),((11994933 : Rat) / 16777216)⟩),
  (node43,⟨((210421 : Rat) / 2097152),((8575823 : Rat) / 16777216)⟩),
  (node44,⟨((16402785 : Rat) / 33554432),((15093849 : Rat) / 16777216)⟩),
  (node45,⟨((568997 : Rat) / 524288),((4301937 : Rat) / 2097152)⟩),
  (node46,⟨((-8819141 : Rat) / 8388608),((-11445503 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf2R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((1090603 : Rat) / 4194304),((2596291 : Rat) / 4194304)⟩),
  (node40,⟨((3652273 : Rat) / 16777216),((4399235 : Rat) / 8388608)⟩),
  (node25,⟨((6257203 : Rat) / 33554432),((11689915 : Rat) / 33554432)⟩),
  (node41,⟨((13296555 : Rat) / 134217728),((6392923 : Rat) / 33554432)⟩),
  (node42,⟨((2657171 : Rat) / 8388608),((11994933 : Rat) / 16777216)⟩),
  (node63,⟨((10628683 : Rat) / 16777216),((5997467 : Rat) / 4194304)⟩),
  (node64,⟨((495507 : Rat) / 4194304),((16715499 : Rat) / 33554432)⟩),
  (node65,⟨((-14386025 : Rat) / 33554432),((-8882343 : Rat) / 268435456)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf2 : RationalAlbedoRangeWitness := {
  sine := ⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩
  cosine := ⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩
  half := fun _ => leaf2Half
  fresnel := (some leaf2F)
  reflection := (some leaf2R)
  transmission := none }
private noncomputable def leaf3Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15990783 : Rat) / 16777216),((16252929 : Rat) / 16777216)⟩),
  (node3,⟨((16777183 : Rat) / 536870912),((12582929 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node15,⟨((-12643171 : Rat) / 16777216),((-11311611 : Rat) / 16777216)⟩),
  (node16,⟨((15253131 : Rat) / 33554432),((4763895 : Rat) / 8388608)⟩),
  (node17,⟨((14498851 : Rat) / 33554432),((9150651 : Rat) / 16777216)⟩),
  (node18,⟨((2757095 : Rat) / 4194304),((12390419 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-11950377 : Rat) / 33554432),((-16448499 : Rat) / 67108864)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((16234853 : Rat) / 67108864),((13447899 : Rat) / 33554432)⟩),
  (node23,⟨((4058713 : Rat) / 33554432),((13868147 : Rat) / 67108864)⟩),
  (node24,⟨((3927505 : Rat) / 268435456),((5731747 : Rat) / 134217728)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((9366421 : Rat) / 16777216),((11878409 : Rat) / 16777216)⟩),
  (node27,⟨((2341605 : Rat) / 8388608),((6124805 : Rat) / 16777216)⟩),
  (node28,⟨((10458209 : Rat) / 134217728),((8943853 : Rat) / 67108864)⟩),
  (node29,⟨((12421961 : Rat) / 134217728),((11809727 : Rat) / 67108864)⟩),
  (node31,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node32,⟨((3244369 : Rat) / 1073741824),((15434045 : Rat) / 2147483648)⟩),
  (node33,⟨((6413753 : Rat) / 67108864),((6146021 : Rat) / 33554432)⟩),
  (node34,⟨((5186639 : Rat) / 16777216),((14360581 : Rat) / 33554432)⟩),
  (node35,⟨((9483445 : Rat) / 33554432),((5607411 : Rat) / 8388608)⟩),
  (node36,⟨((10942623 : Rat) / 16777216),((309561 : Rat) / 262144)⟩),
  (node37,⟨((8619317 : Rat) / 67108864),((9201503 : Rat) / 33554432)⟩),
]
private noncomputable def leaf3F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9483445 : Rat) / 33554432),((5607411 : Rat) / 8388608)⟩),
  (node40,⟨((3969837 : Rat) / 16777216),((1187671 : Rat) / 2097152)⟩),
  (node25,⟨((8619317 : Rat) / 67108864),((9201503 : Rat) / 33554432)⟩),
  (node41,⟨((9158023 : Rat) / 134217728),((10064145 : Rat) / 67108864)⟩),
  (node42,⟨((10229179 : Rat) / 33554432),((12017405 : Rat) / 16777216)⟩),
  (node43,⟨((12473595 : Rat) / 134217728),((4303993 : Rat) / 8388608)⟩),
  (node44,⟨((16338459 : Rat) / 33554432),((7609009 : Rat) / 8388608)⟩),
  (node45,⟨((4534125 : Rat) / 4194304),((4337327 : Rat) / 2097152)⟩),
  (node46,⟨((-8960701 : Rat) / 8388608),((-10874271 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf3R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9483445 : Rat) / 33554432),((5607411 : Rat) / 8388608)⟩),
  (node40,⟨((3969837 : Rat) / 16777216),((1187671 : Rat) / 2097152)⟩),
  (node25,⟨((8619317 : Rat) / 67108864),((9201503 : Rat) / 33554432)⟩),
  (node41,⟨((9158023 : Rat) / 134217728),((10064145 : Rat) / 67108864)⟩),
  (node42,⟨((10229179 : Rat) / 33554432),((12017405 : Rat) / 16777216)⟩),
  (node63,⟨((5114589 : Rat) / 8388608),((6008703 : Rat) / 4194304)⟩),
  (node64,⟨((10510507 : Rat) / 134217728),((13181949 : Rat) / 33554432)⟩),
  (node65,⟨((-7861227 : Rat) / 16777216),((-9287685 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf3 : RationalAlbedoRangeWitness := {
  sine := ⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩
  cosine := ⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩
  half := fun _ => leaf3Half
  fresnel := (some leaf3F)
  reflection := (some leaf3R)
  transmission := none }
private noncomputable def leaf4Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15728639 : Rat) / 16777216),((15990785 : Rat) / 16777216)⟩),
  (node3,⟨((12582895 : Rat) / 268435456),((8388617 : Rat) / 134217728)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((11066661 : Rat) / 134217728),((7585661 : Rat) / 67108864)⟩),
  (node15,⟨((-12182059 : Rat) / 16777216),((-2709377 : Rat) / 4194304)⟩),
  (node16,⟨((7000659 : Rat) / 16777216),((8845483 : Rat) / 16777216)⟩),
  (node17,⟨((15863465 : Rat) / 33554432),((4888279 : Rat) / 8388608)⟩),
  (node18,⟨((2883925 : Rat) / 4194304),((3201791 : Rat) / 4194304)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-14569183 : Rat) / 33554432),((-10599351 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((10997241 : Rat) / 67108864),((5536399 : Rat) / 16777216)⟩),
  (node23,⟨((1374655 : Rat) / 16777216),((1427353 : Rat) / 8388608)⟩),
  (node24,⟨((7208543 : Rat) / 1073741824),((7771823 : Rat) / 268435456)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((1157955 : Rat) / 2097152),((1460683 : Rat) / 2097152)⟩),
  (node27,⟨((9263639 : Rat) / 33554432),((3012659 : Rat) / 8388608)⟩),
  (node28,⟨((10229945 : Rat) / 134217728),((4327829 : Rat) / 33554432)⟩),
  (node29,⟨((2782753 : Rat) / 33554432),((10598615 : Rat) / 67108864)⟩),
  (node31,⟨((11066661 : Rat) / 134217728),((7585661 : Rat) / 67108864)⟩),
  (node32,⟨((7299839 : Rat) / 1073741824),((13719143 : Rat) / 1073741824)⟩),
  (node33,⟨((12043491 : Rat) / 134217728),((5728031 : Rat) / 33554432)⟩),
  (node34,⟨((5025637 : Rat) / 16777216),((3465913 : Rat) / 8388608)⟩),
  (node35,⟨((13308401 : Rat) / 67108864),((4764971 : Rat) / 8388608)⟩),
  (node36,⟨((11210469 : Rat) / 16777216),((1257155 : Rat) / 1048576)⟩),
  (node37,⟨((13392411 : Rat) / 67108864),((12661707 : Rat) / 33554432)⟩),
]
private noncomputable def leaf4F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((13308401 : Rat) / 67108864),((4764971 : Rat) / 8388608)⟩),
  (node40,⟨((11141981 : Rat) / 67108864),((1009239 : Rat) / 2097152)⟩),
  (node25,⟨((13392411 : Rat) / 67108864),((12661707 : Rat) / 33554432)⟩),
  (node41,⟨((3557359 : Rat) / 33554432),((13848743 : Rat) / 67108864)⟩),
  (node42,⟨((9128349 : Rat) / 33554432),((11536099 : Rat) / 16777216)⟩),
  (node43,⟨((4966661 : Rat) / 67108864),((7932281 : Rat) / 16777216)⟩),
  (node44,⟨((4422467 : Rat) / 8388608),((242743 : Rat) / 262144)⟩),
  (node45,⟨((2454579 : Rat) / 2097152),((1106957 : Rat) / 524288)⟩),
  (node46,⟨((-9322705 : Rat) / 8388608),((-11437663 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf4R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((13308401 : Rat) / 67108864),((4764971 : Rat) / 8388608)⟩),
  (node40,⟨((11141981 : Rat) / 67108864),((1009239 : Rat) / 2097152)⟩),
  (node25,⟨((13392411 : Rat) / 67108864),((12661707 : Rat) / 33554432)⟩),
  (node41,⟨((3557359 : Rat) / 33554432),((13848743 : Rat) / 67108864)⟩),
  (node42,⟨((9128349 : Rat) / 33554432),((11536099 : Rat) / 16777216)⟩),
  (node63,⟨((2282087 : Rat) / 4194304),((2884025 : Rat) / 2097152)⟩),
  (node64,⟨((14573405 : Rat) / 134217728),((544141 : Rat) / 1048576)⟩),
  (node65,⟨((-7353365 : Rat) / 16777216),((-13224959 : Rat) / 1073741824)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf4 : RationalAlbedoRangeWitness := {
  sine := ⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩
  cosine := ⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩
  half := fun _ => leaf4Half
  fresnel := (some leaf4F)
  reflection := (some leaf4R)
  transmission := none }
private noncomputable def leaf5Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15990783 : Rat) / 16777216),((16252929 : Rat) / 16777216)⟩),
  (node3,⟨((16777183 : Rat) / 536870912),((12582929 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node15,⟨((-12643171 : Rat) / 16777216),((-11311611 : Rat) / 16777216)⟩),
  (node16,⟨((15253131 : Rat) / 33554432),((4763895 : Rat) / 8388608)⟩),
  (node17,⟨((14498851 : Rat) / 33554432),((9150651 : Rat) / 16777216)⟩),
  (node18,⟨((2757095 : Rat) / 4194304),((12390419 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-7047551 : Rat) / 16777216),((-5066605 : Rat) / 16777216)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((11945403 : Rat) / 67108864),((11538939 : Rat) / 33554432)⟩),
  (node23,⟨((5972701 : Rat) / 67108864),((2974883 : Rat) / 16777216)⟩),
  (node24,⟨((4252571 : Rat) / 536870912),((8439951 : Rat) / 268435456)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((8856241 : Rat) / 16777216),((2826305 : Rat) / 4194304)⟩),
  (node27,⟨((553515 : Rat) / 2097152),((11658509 : Rat) / 33554432)⟩),
  (node28,⟨((2337485 : Rat) / 33554432),((16203027 : Rat) / 134217728)⟩),
  (node29,⟨((5206541 : Rat) / 67108864),((5105751 : Rat) / 33554432)⟩),
  (node31,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node32,⟨((3244369 : Rat) / 1073741824),((15434045 : Rat) / 2147483648)⟩),
  (node33,⟨((10818627 : Rat) / 134217728),((10693817 : Rat) / 67108864)⟩),
  (node34,⟨((9526447 : Rat) / 33554432),((13394495 : Rat) / 33554432)⟩),
  (node35,⟨((7481079 : Rat) / 33554432),((10478253 : Rat) / 16777216)⟩),
  (node36,⟨((5546421 : Rat) / 8388608),((5133009 : Rat) / 4194304)⟩),
  (node37,⟨((9240991 : Rat) / 67108864),((10019449 : Rat) / 33554432)⟩),
]
private noncomputable def leaf5F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((7481079 : Rat) / 33554432),((10478253 : Rat) / 16777216)⟩),
  (node40,⟨((6263265 : Rat) / 33554432),((1109667 : Rat) / 2097152)⟩),
  (node25,⟨((9240991 : Rat) / 67108864),((10019449 : Rat) / 33554432)⟩),
  (node41,⟨((1227319 : Rat) / 16777216),((10958773 : Rat) / 67108864)⟩),
  (node42,⟨((4358951 : Rat) / 16777216),((5808515 : Rat) / 8388608)⟩),
  (node43,⟨((9060121 : Rat) / 134217728),((16087937 : Rat) / 33554432)⟩),
  (node44,⟨((8733247 : Rat) / 16777216),((7822351 : Rat) / 8388608)⟩),
  (node45,⟨((9694337 : Rat) / 8388608),((8917875 : Rat) / 4194304)⟩),
  (node46,⟨((-9447143 : Rat) / 8388608),((-10445831 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf5R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((7481079 : Rat) / 33554432),((10478253 : Rat) / 16777216)⟩),
  (node40,⟨((6263265 : Rat) / 33554432),((1109667 : Rat) / 2097152)⟩),
  (node25,⟨((9240991 : Rat) / 67108864),((10019449 : Rat) / 33554432)⟩),
  (node41,⟨((1227319 : Rat) / 16777216),((10958773 : Rat) / 67108864)⟩),
  (node42,⟨((4358951 : Rat) / 16777216),((5808515 : Rat) / 8388608)⟩),
  (node63,⟨((8717901 : Rat) / 16777216),((11617031 : Rat) / 8388608)⟩),
  (node64,⟨((9603743 : Rat) / 134217728),((13875515 : Rat) / 33554432)⟩),
  (node65,⟨((-15949145 : Rat) / 33554432),((-15801107 : Rat) / 134217728)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf5 : RationalAlbedoRangeWitness := {
  sine := ⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩
  cosine := ⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩
  half := fun _ => leaf5Half
  fresnel := (some leaf5F)
  reflection := (some leaf5R)
  transmission := none }
private noncomputable def leaf6Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-11516293 : Rat) / 33554432),((-15625079 : Rat) / 67108864)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((4275755 : Rat) / 16777216),((13859609 : Rat) / 33554432)⟩),
  (node23,⟨((8551509 : Rat) / 67108864),((14292723 : Rat) / 67108864)⟩),
  (node24,⟨((2179393 : Rat) / 134217728),((12176153 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((4448767 : Rat) / 8388608),((11446939 : Rat) / 16777216)⟩),
  (node27,⟨((8897533 : Rat) / 33554432),((11804657 : Rat) / 33554432)⟩),
  (node28,⟨((9437333 : Rat) / 134217728),((16611807 : Rat) / 134217728)⟩),
  (node29,⟨((11616725 : Rat) / 134217728),((11349943 : Rat) / 67108864)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((5859055 : Rat) / 67108864),((5782153 : Rat) / 33554432)⟩),
  (node34,⟨((4957283 : Rat) / 16777216),((6964497 : Rat) / 16777216)⟩),
  (node35,⟨((2575033 : Rat) / 8388608),((6046461 : Rat) / 8388608)⟩),
  (node36,⟨((669807 : Rat) / 1048576),((2496949 : Rat) / 2097152)⟩),
  (node37,⟨((277699 : Rat) / 4194304),((3209077 : Rat) / 16777216)⟩),
]
private noncomputable def leaf6F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((2575033 : Rat) / 8388608),((6046461 : Rat) / 8388608)⟩),
  (node40,⟨((8623415 : Rat) / 33554432),((2561327 : Rat) / 4194304)⟩),
  (node25,⟨((277699 : Rat) / 4194304),((3209077 : Rat) / 16777216)⟩),
  (node41,⟨((9441765 : Rat) / 268435456),((14039713 : Rat) / 134217728)⟩),
  (node42,⟨((9803635 : Rat) / 33554432),((12000273 : Rat) / 16777216)⟩),
  (node43,⟨((5728677 : Rat) / 67108864),((2145865 : Rat) / 4194304)⟩),
  (node44,⟨((16387511 : Rat) / 33554432),((1918131 : Rat) / 2097152)⟩),
  (node45,⟨((9095475 : Rat) / 8388608),((1093383 : Rat) / 524288)⟩),
  (node46,⟨((-9105521 : Rat) / 8388608),((-11309871 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf6R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((2575033 : Rat) / 8388608),((6046461 : Rat) / 8388608)⟩),
  (node40,⟨((8623415 : Rat) / 33554432),((2561327 : Rat) / 4194304)⟩),
  (node25,⟨((277699 : Rat) / 4194304),((3209077 : Rat) / 16777216)⟩),
  (node41,⟨((9441765 : Rat) / 268435456),((14039713 : Rat) / 134217728)⟩),
  (node42,⟨((9803635 : Rat) / 33554432),((12000273 : Rat) / 16777216)⟩),
  (node63,⟨((4901817 : Rat) / 8388608),((6000137 : Rat) / 4194304)⟩),
  (node64,⟨((10385357 : Rat) / 268435456),((4590727 : Rat) / 16777216)⟩),
  (node65,⟨((-2131489 : Rat) / 4194304),((-8644337 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf6 : RationalAlbedoRangeWitness := {
  sine := ⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩
  cosine := ⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩
  half := fun _ => leaf6Half
  fresnel := (some leaf6F)
  reflection := (some leaf6R)
  transmission := none }
private noncomputable def leaf7Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-11046279 : Rat) / 33554432),((-7361843 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((2255381 : Rat) / 8388608),((7155153 : Rat) / 16777216)⟩),
  (node23,⟨((9021523 : Rat) / 67108864),((115293 : Rat) / 524288)⟩),
  (node24,⟨((4851095 : Rat) / 268435456),((6490467 : Rat) / 134217728)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((16768491 : Rat) / 33554432),((2744939 : Rat) / 4194304)⟩),
  (node27,⟨((8384245 : Rat) / 33554432),((5661437 : Rat) / 16777216)⟩),
  (node28,⟨((2094971 : Rat) / 33554432),((15283523 : Rat) / 134217728)⟩),
  (node29,⟨((10805431 : Rat) / 134217728),((2721749 : Rat) / 16777216)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((5402715 : Rat) / 67108864),((2735147 : Rat) / 16777216)⟩),
  (node34,⟨((9520635 : Rat) / 33554432),((105845 : Rat) / 262144)⟩),
  (node35,⟨((5585851 : Rat) / 16777216),((13002803 : Rat) / 16777216)⟩),
  (node36,⟨((1297817 : Rat) / 2097152),((4988279 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13367455 : Rat) / 134217728)⟩),
]
private noncomputable def leaf7F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((5585851 : Rat) / 16777216),((13002803 : Rat) / 16777216)⟩),
  (node40,⟨((4676553 : Rat) / 16777216),((11016173 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13367455 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((14620655 : Rat) / 268435456)⟩),
  (node42,⟨((9353105 : Rat) / 33554432),((11929965 : Rat) / 16777216)⟩),
  (node43,⟨((651781 : Rat) / 8388608),((1060397 : Rat) / 2097152)⟩),
  (node44,⟨((16588079 : Rat) / 33554432),((15473655 : Rat) / 16777216)⟩),
  (node45,⟨((9206795 : Rat) / 8388608),((8820373 : Rat) / 4194304)⟩),
  (node46,⟨((-9252139 : Rat) / 8388608),((-13090991 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf7R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((5585851 : Rat) / 16777216),((13002803 : Rat) / 16777216)⟩),
  (node40,⟨((4676553 : Rat) / 16777216),((11016173 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13367455 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((14620655 : Rat) / 268435456)⟩),
  (node42,⟨((9353105 : Rat) / 33554432),((11929965 : Rat) / 16777216)⟩),
  (node63,⟨((584569 : Rat) / 1048576),((5964983 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9505349 : Rat) / 67108864)⟩),
  (node65,⟨((-9175041 : Rat) / 16777216),((-13073117 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf7 : RationalAlbedoRangeWitness := {
  sine := ⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩
  cosine := ⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩
  half := fun _ => leaf7Half
  fresnel := (some leaf7F)
  reflection := (some leaf7R)
  transmission := none }
private noncomputable def leaf8Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-13583113 : Rat) / 33554432),((-9625937 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((12969381 : Rat) / 67108864),((3011553 : Rat) / 8388608)⟩),
  (node23,⟨((3242345 : Rat) / 33554432),((12422657 : Rat) / 67108864)⟩),
  (node24,⟨((10025787 : Rat) / 1073741824),((9198333 : Rat) / 268435456)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((8412893 : Rat) / 16777216),((5447285 : Rat) / 8388608)⟩),
  (node27,⟨((2103223 : Rat) / 8388608),((5617513 : Rat) / 16777216)⟩),
  (node28,⟨((8437245 : Rat) / 134217728),((7523645 : Rat) / 67108864)⟩),
  (node29,⟨((9690467 : Rat) / 134217728),((9823229 : Rat) / 67108864)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((2447963 : Rat) / 33554432),((1254699 : Rat) / 8388608)⟩),
  (node34,⟨((9063111 : Rat) / 33554432),((12977013 : Rat) / 33554432)⟩),
  (node35,⟨((16767345 : Rat) / 67108864),((11498129 : Rat) / 16777216)⟩),
  (node36,⟨((5438265 : Rat) / 8388608),((2599721 : Rat) / 2097152)⟩),
  (node37,⟨((9538263 : Rat) / 134217728),((3510561 : Rat) / 16777216)⟩),
]
private noncomputable def leaf8F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((16767345 : Rat) / 67108864),((11498129 : Rat) / 16777216)⟩),
  (node40,⟨((7018929 : Rat) / 33554432),((4870695 : Rat) / 8388608)⟩),
  (node25,⟨((9538263 : Rat) / 134217728),((3510561 : Rat) / 16777216)⟩),
  (node41,⟨((10134403 : Rat) / 268435456),((15358705 : Rat) / 134217728)⟩),
  (node42,⟨((8285729 : Rat) / 33554432),((11661229 : Rat) / 16777216)⟩),
  (node43,⟨((8184111 : Rat) / 134217728),((4052647 : Rat) / 8388608)⟩),
  (node44,⟨((8671921 : Rat) / 16777216),((15754203 : Rat) / 16777216)⟩),
  (node45,⟨((9626263 : Rat) / 8388608),((8980293 : Rat) / 4194304)⟩),
  (node46,⟨((-9571979 : Rat) / 8388608),((-9901239 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf8R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((16767345 : Rat) / 67108864),((11498129 : Rat) / 16777216)⟩),
  (node40,⟨((7018929 : Rat) / 33554432),((4870695 : Rat) / 8388608)⟩),
  (node25,⟨((9538263 : Rat) / 134217728),((3510561 : Rat) / 16777216)⟩),
  (node41,⟨((10134403 : Rat) / 268435456),((15358705 : Rat) / 134217728)⟩),
  (node42,⟨((8285729 : Rat) / 33554432),((11661229 : Rat) / 16777216)⟩),
  (node63,⟨((16571457 : Rat) / 33554432),((5830615 : Rat) / 4194304)⟩),
  (node64,⟨((9421283 : Rat) / 268435456),((2440063 : Rat) / 8388608)⟩),
  (node65,⟨((-8586211 : Rat) / 16777216),((-16131079 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf8 : RationalAlbedoRangeWitness := {
  sine := ⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩
  cosine := ⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩
  half := fun _ => leaf8Half
  fresnel := (some leaf8F)
  reflection := (some leaf8R)
  transmission := none }
private noncomputable def leaf9Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-6514373 : Rat) / 16777216),((-9070627 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((14078115 : Rat) / 67108864),((6300761 : Rat) / 16777216)⟩),
  (node23,⟨((7039057 : Rat) / 67108864),((12995321 : Rat) / 67108864)⟩),
  (node24,⟨((1476655 : Rat) / 134217728),((629121 : Rat) / 16777216)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((7927563 : Rat) / 16777216),((10449931 : Rat) / 16777216)⟩),
  (node27,⟨((15855125 : Rat) / 67108864),((2694123 : Rat) / 8388608)⟩),
  (node28,⟨((468241 : Rat) / 8388608),((13844107 : Rat) / 134217728)⟩),
  (node29,⟨((4484255 : Rat) / 67108864),((9438539 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((8968509 : Rat) / 134217728),((9492131 : Rat) / 67108864)⟩),
  (node34,⟨((8673713 : Rat) / 33554432),((12619491 : Rat) / 33554432)⟩),
  (node35,⟨((9358203 : Rat) / 33554432),((12568167 : Rat) / 16777216)⟩),
  (node36,⟨((10539443 : Rat) / 16777216),((5211135 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14672685 : Rat) / 134217728)⟩),
]
private noncomputable def leaf9F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9358203 : Rat) / 33554432),((12568167 : Rat) / 16777216)⟩),
  (node40,⟨((15669639 : Rat) / 67108864),((10647943 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14672685 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8024125 : Rat) / 134217728)⟩),
  (node42,⟨((7834819 : Rat) / 33554432),((728185 : Rat) / 1048576)⟩),
  (node43,⟨((7317589 : Rat) / 134217728),((8091025 : Rat) / 16777216)⟩),
  (node44,⟨((4343095 : Rat) / 8388608),((7931259 : Rat) / 8388608)⟩),
  (node45,⟨((4821051 : Rat) / 4194304),((9042035 : Rat) / 4194304)⟩),
  (node46,⟨((-9695463 : Rat) / 8388608),((-10027951 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf9R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9358203 : Rat) / 33554432),((12568167 : Rat) / 16777216)⟩),
  (node40,⟨((15669639 : Rat) / 67108864),((10647943 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14672685 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8024125 : Rat) / 134217728)⟩),
  (node42,⟨((7834819 : Rat) / 33554432),((728185 : Rat) / 1048576)⟩),
  (node63,⟨((15669637 : Rat) / 33554432),((11650961 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((2547367 : Rat) / 16777216)⟩),
  (node65,⟨((-9175041 : Rat) / 16777216),((-12731057 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf9 : RationalAlbedoRangeWitness := {
  sine := ⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩
  cosine := ⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩
  half := fun _ => leaf9Half
  fresnel := (some leaf9F)
  reflection := (some leaf9R)
  transmission := none }
private noncomputable def leaf10Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15990783 : Rat) / 16777216),((16252929 : Rat) / 16777216)⟩),
  (node3,⟨((16777183 : Rat) / 536870912),((12582929 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node15,⟨((-12643171 : Rat) / 16777216),((-11311611 : Rat) / 16777216)⟩),
  (node16,⟨((15253131 : Rat) / 33554432),((4763895 : Rat) / 8388608)⟩),
  (node17,⟨((14498851 : Rat) / 33554432),((9150651 : Rat) / 16777216)⟩),
  (node18,⟨((2757095 : Rat) / 4194304),((12390419 : Rat) / 16777216)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-16117133 : Rat) / 33554432),((-11932965 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((15802683 : Rat) / 134217728),((608699 : Rat) / 2097152)⟩),
  (node23,⟨((7901341 : Rat) / 134217728),((10043535 : Rat) / 67108864)⟩),
  (node24,⟨((14884755 : Rat) / 4294967296),((12024951 : Rat) / 536870912)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((4127481 : Rat) / 8388608),((664355 : Rat) / 1048576)⟩),
  (node27,⟨((16509923 : Rat) / 67108864),((10961859 : Rat) / 33554432)⟩),
  (node28,⟨((16246887 : Rat) / 268435456),((7162235 : Rat) / 67108864)⟩),
  (node29,⟨((8588591 : Rat) / 134217728),((8665355 : Rat) / 67108864)⟩),
  (node31,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node32,⟨((3244369 : Rat) / 1073741824),((15434045 : Rat) / 2147483648)⟩),
  (node33,⟨((1124267 : Rat) / 16777216),((4573835 : Rat) / 33554432)⟩),
  (node34,⟨((542881 : Rat) / 2097152),((774275 : Rat) / 2097152)⟩),
  (node35,⟨((10700533 : Rat) / 67108864),((4849779 : Rat) / 8388608)⟩),
  (node36,⟨((5589715 : Rat) / 8388608),((5293215 : Rat) / 4194304)⟩),
  (node37,⟨((9991477 : Rat) / 67108864),((10988797 : Rat) / 33554432)⟩),
]
private noncomputable def leaf10F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((10700533 : Rat) / 67108864),((4849779 : Rat) / 8388608)⟩),
  (node40,⟨((8958637 : Rat) / 67108864),((8217613 : Rat) / 16777216)⟩),
  (node25,⟨((9991477 : Rat) / 67108864),((10988797 : Rat) / 33554432)⟩),
  (node41,⟨((10615943 : Rat) / 134217728),((6009499 : Rat) / 33554432)⟩),
  (node42,⟨((14266607 : Rat) / 67108864),((11222363 : Rat) / 16777216)⟩),
  (node43,⟨((6065847 : Rat) / 134217728),((7506695 : Rat) / 16777216)⟩),
  (node44,⟨((1158815 : Rat) / 2097152),((8009493 : Rat) / 8388608)⟩),
  (node45,⟨((10290737 : Rat) / 8388608),((4565613 : Rat) / 2097152)⟩),
  (node46,⟨((-9873845 : Rat) / 8388608),((-15217031 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf10R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((10700533 : Rat) / 67108864),((4849779 : Rat) / 8388608)⟩),
  (node40,⟨((8958637 : Rat) / 67108864),((8217613 : Rat) / 16777216)⟩),
  (node25,⟨((9991477 : Rat) / 67108864),((10988797 : Rat) / 33554432)⟩),
  (node41,⟨((10615943 : Rat) / 134217728),((6009499 : Rat) / 33554432)⟩),
  (node42,⟨((14266607 : Rat) / 67108864),((11222363 : Rat) / 16777216)⟩),
  (node63,⟨((7133303 : Rat) / 16777216),((2805591 : Rat) / 2097152)⟩),
  (node64,⟨((8496311 : Rat) / 134217728),((3675231 : Rat) / 8388608)⟩),
  (node65,⟨((-16226003 : Rat) / 33554432),((-12499471 : Rat) / 134217728)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf10 : RationalAlbedoRangeWitness := {
  sine := ⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩
  cosine := ⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩
  half := fun _ => leaf10Half
  fresnel := (some leaf10F)
  reflection := (some leaf10R)
  transmission := none }
private noncomputable def leaf11Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15990783 : Rat) / 16777216),((16252929 : Rat) / 16777216)⟩),
  (node3,⟨((16777183 : Rat) / 536870912),((12582929 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node15,⟨((-12643171 : Rat) / 16777216),((-11311611 : Rat) / 16777216)⟩),
  (node16,⟨((15253131 : Rat) / 33554432),((4763895 : Rat) / 8388608)⟩),
  (node17,⟨((14498851 : Rat) / 33554432),((9150651 : Rat) / 16777216)⟩),
  (node18,⟨((2757095 : Rat) / 4194304),((12390419 : Rat) / 16777216)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-2249625 : Rat) / 4194304),((-1700773 : Rat) / 4194304)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((16566431 : Rat) / 268435456),((16131929 : Rat) / 67108864)⟩),
  (node23,⟨((8283215 : Rat) / 268435456),((16636053 : Rat) / 134217728)⟩),
  (node24,⟨((16358291 : Rat) / 17179869184),((16496079 : Rat) / 1073741824)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((7568375 : Rat) / 16777216),((4929149 : Rat) / 8388608)⟩),
  (node27,⟨((15136749 : Rat) / 67108864),((10166371 : Rat) / 33554432)⟩),
  (node28,⟨((13656685 : Rat) / 268435456),((12320889 : Rat) / 134217728)⟩),
  (node29,⟨((6956141 : Rat) / 134217728),((3595725 : Rat) / 33554432)⟩),
  (node31,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node32,⟨((3244369 : Rat) / 1073741824),((15434045 : Rat) / 2147483648)⟩),
  (node33,⟨((14723373 : Rat) / 268435456),((15347529 : Rat) / 134217728)⟩),
  (node34,⟨((3929195 : Rat) / 16777216),((88645 : Rat) / 262144)⟩),
  (node35,⟨((3061925 : Rat) / 33554432),((8879259 : Rat) / 16777216)⟩),
  (node36,⟨((11190725 : Rat) / 16777216),((10852315 : Rat) / 8388608)⟩),
  (node37,⟨((10908893 : Rat) / 67108864),((12146223 : Rat) / 33554432)⟩),
]
private noncomputable def leaf11F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((3061925 : Rat) / 33554432),((8879259 : Rat) / 16777216)⟩),
  (node40,⟨((10253947 : Rat) / 134217728),((15045287 : Rat) / 33554432)⟩),
  (node25,⟨((10908893 : Rat) / 67108864),((12146223 : Rat) / 33554432)⟩),
  (node41,⟨((5795349 : Rat) / 67108864),((3321233 : Rat) / 16777216)⟩),
  (node42,⟨((10922321 : Rat) / 67108864),((10843877 : Rat) / 16777216)⟩),
  (node43,⟨((14221321 : Rat) / 536870912),((7008891 : Rat) / 16777216)⟩),
  (node44,⟨((2442081 : Rat) / 4194304),((16332801 : Rat) / 16777216)⟩),
  (node45,⟨((2710831 : Rat) / 2097152),((2327527 : Rat) / 1048576)⟩),
  (node46,⟨((-10231609 : Rat) / 8388608),((-9818863 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf11R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((3061925 : Rat) / 33554432),((8879259 : Rat) / 16777216)⟩),
  (node40,⟨((10253947 : Rat) / 134217728),((15045287 : Rat) / 33554432)⟩),
  (node25,⟨((10908893 : Rat) / 67108864),((12146223 : Rat) / 33554432)⟩),
  (node41,⟨((5795349 : Rat) / 67108864),((3321233 : Rat) / 16777216)⟩),
  (node42,⟨((10922321 : Rat) / 67108864),((10843877 : Rat) / 16777216)⟩),
  (node63,⟨((682645 : Rat) / 2097152),((5421939 : Rat) / 4194304)⟩),
  (node64,⟨((3550959 : Rat) / 67108864),((7850657 : Rat) / 16777216)⟩),
  (node65,⟨((-16574601 : Rat) / 33554432),((-8497911 : Rat) / 134217728)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf11 : RationalAlbedoRangeWitness := {
  sine := ⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩
  cosine := ⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩
  half := fun _ => leaf11Half
  fresnel := (some leaf11F)
  reflection := (some leaf11R)
  transmission := none }
private noncomputable def leaf12Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-970731 : Rat) / 2097152),((-11335595 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((9072215 : Rat) / 67108864),((5168277 : Rat) / 16777216)⟩),
  (node23,⟨((4536107 : Rat) / 67108864),((2664893 : Rat) / 16777216)⟩),
  (node24,⟨((1226441 : Rat) / 268435456),((3386333 : Rat) / 134217728)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((15683429 : Rat) / 33554432),((10243569 : Rat) / 16777216)⟩),
  (node27,⟨((3920857 : Rat) / 16777216),((5281841 : Rat) / 16777216)⟩),
  (node28,⟨((3665237 : Rat) / 67108864),((6651365 : Rat) / 67108864)⟩),
  (node29,⟨((3971847 : Rat) / 67108864),((2086133 : Rat) / 16777216)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((16090159 : Rat) / 268435456),((8558895 : Rat) / 67108864)⟩),
  (node34,⟨((1026881 : Rat) / 4194304),((5991545 : Rat) / 16777216)⟩),
  (node35,⟨((12701771 : Rat) / 67108864),((2721195 : Rat) / 4194304)⟩),
  (node36,⟨((2744745 : Rat) / 4194304),((674179 : Rat) / 524288)⟩),
  (node37,⟨((2582351 : Rat) / 33554432),((7745933 : Rat) / 33554432)⟩),
]
private noncomputable def leaf12F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((12701771 : Rat) / 67108864),((2721195 : Rat) / 4194304)⟩),
  (node40,⟨((5317051 : Rat) / 33554432),((1152719 : Rat) / 2097152)⟩),
  (node25,⟨((2582351 : Rat) / 33554432),((7745933 : Rat) / 33554432)⟩),
  (node41,⟨((10974991 : Rat) / 268435456),((8472115 : Rat) / 67108864)⟩),
  (node42,⟨((13377849 : Rat) / 67108864),((5669891 : Rat) / 8388608)⟩),
  (node43,⟨((5333627 : Rat) / 134217728),((7664601 : Rat) / 16777216)⟩),
  (node44,⟨((4556307 : Rat) / 8388608),((8055257 : Rat) / 8388608)⟩),
  (node45,⟨((5057727 : Rat) / 4194304),((9183399 : Rat) / 4194304)⟩),
  (node46,⟨((-9978191 : Rat) / 8388608),((-13814767 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf12R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((12701771 : Rat) / 67108864),((2721195 : Rat) / 4194304)⟩),
  (node40,⟨((5317051 : Rat) / 33554432),((1152719 : Rat) / 2097152)⟩),
  (node25,⟨((2582351 : Rat) / 33554432),((7745933 : Rat) / 33554432)⟩),
  (node41,⟨((10974991 : Rat) / 268435456),((8472115 : Rat) / 67108864)⟩),
  (node42,⟨((13377849 : Rat) / 67108864),((5669891 : Rat) / 8388608)⟩),
  (node63,⟨((1672231 : Rat) / 4194304),((11339783 : Rat) / 8388608)⟩),
  (node64,⟨((8236479 : Rat) / 268435456),((10471011 : Rat) / 33554432)⟩),
  (node65,⟨((-8660261 : Rat) / 16777216),((-14709561 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf12 : RationalAlbedoRangeWitness := {
  sine := ⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩
  cosine := ⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩
  half := fun _ => leaf12Half
  fresnel := (some leaf12F)
  reflection := (some leaf12R)
  transmission := none }
private noncomputable def leaf13Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-7448901 : Rat) / 16777216),((-10681657 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((10340003 : Rat) / 67108864),((2747623 : Rat) / 8388608)⟩),
  (node23,⟨((5170001 : Rat) / 67108864),((5666973 : Rat) / 33554432)⟩),
  (node24,⟨((12745337 : Rat) / 2147483648),((15313427 : Rat) / 536870912)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((14778669 : Rat) / 33554432),((9825499 : Rat) / 16777216)⟩),
  (node27,⟨((3694667 : Rat) / 16777216),((10132547 : Rat) / 33554432)⟩),
  (node28,⟨((813637 : Rat) / 16777216),((12239041 : Rat) / 134217728)⟩),
  (node29,⟨((7305679 : Rat) / 134217728),((16067399 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((14611357 : Rat) / 268435456),((16174581 : Rat) / 134217728)⟩),
  (node34,⟨((15656879 : Rat) / 67108864),((728017 : Rat) / 2097152)⟩),
  (node35,⟨((14892889 : Rat) / 67108864),((3036239 : Rat) / 4194304)⟩),
  (node36,⟨((10642989 : Rat) / 16777216),((5428795 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16256965 : Rat) / 134217728)⟩),
]
private noncomputable def leaf13F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((14892889 : Rat) / 67108864),((3036239 : Rat) / 4194304)⟩),
  (node40,⟨((12468537 : Rat) / 67108864),((643087 : Rat) / 1048576)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16256965 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8890529 : Rat) / 134217728)⟩),
  (node42,⟨((1558567 : Rat) / 8388608),((11400709 : Rat) / 16777216)⟩),
  (node43,⟨((9266399 : Rat) / 268435456),((15494367 : Rat) / 33554432)⟩),
  (node44,⟨((9030031 : Rat) / 16777216),((16198067 : Rat) / 16777216)⟩),
  (node45,⟨((5011891 : Rat) / 4194304),((9233307 : Rat) / 4194304)⟩),
  (node46,⟨((-10078007 : Rat) / 8388608),((-13081391 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf13R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((14892889 : Rat) / 67108864),((3036239 : Rat) / 4194304)⟩),
  (node40,⟨((12468537 : Rat) / 67108864),((643087 : Rat) / 1048576)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16256965 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8890529 : Rat) / 134217728)⟩),
  (node42,⟨((1558567 : Rat) / 8388608),((11400709 : Rat) / 16777216)⟩),
  (node63,⟨((12468535 : Rat) / 33554432),((5700355 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((5523591 : Rat) / 33554432)⟩),
  (node65,⟨((-9175041 : Rat) / 16777216),((-1537775 : Rat) / 4194304)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf13 : RationalAlbedoRangeWitness := {
  sine := ⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩
  cosine := ⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩
  half := fun _ => leaf13Half
  fresnel := (some leaf13F)
  reflection := (some leaf13R)
  transmission := none }
private noncomputable def leaf14Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-1083955 : Rat) / 2097152),((-3231263 : Rat) / 8388608)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((10898095 : Rat) / 134217728),((8747097 : Rat) / 33554432)⟩),
  (node23,⟨((5449047 : Rat) / 134217728),((9020445 : Rat) / 67108864)⟩),
  (node24,⟨((7079151 : Rat) / 4294967296),((9699873 : Rat) / 536870912)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((14378997 : Rat) / 33554432),((4750103 : Rat) / 8388608)⟩),
  (node27,⟨((3594749 : Rat) / 16777216),((306159 : Rat) / 1048576)⟩),
  (node28,⟨((12323589 : Rat) / 268435456),((5721029 : Rat) / 67108864)⟩),
  (node29,⟨((12766035 : Rat) / 268435456),((13867027 : Rat) / 134217728)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((6484403 : Rat) / 134217728),((1786969 : Rat) / 16777216)⟩),
  (node34,⟨((921913 : Rat) / 4194304),((10950867 : Rat) / 33554432)⟩),
  (node35,⟨((16696363 : Rat) / 134217728),((10259779 : Rat) / 16777216)⟩),
  (node36,⟨((11014629 : Rat) / 16777216),((5571563 : Rat) / 4194304)⟩),
  (node37,⟨((1412881 : Rat) / 16777216),((2156969 : Rat) / 8388608)⟩),
]
private noncomputable def leaf14F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((16696363 : Rat) / 134217728),((10259779 : Rat) / 16777216)⟩),
  (node40,⟨((13978431 : Rat) / 134217728),((8692241 : Rat) / 16777216)⟩),
  (node25,⟨((1412881 : Rat) / 16777216),((2156969 : Rat) / 8388608)⟩),
  (node41,⟨((12009487 : Rat) / 268435456),((2359185 : Rat) / 16777216)⟩),
  (node42,⟨((4995793 : Rat) / 33554432),((11051427 : Rat) / 16777216)⟩),
  (node43,⟨((2975219 : Rat) / 134217728),((14559513 : Rat) / 33554432)⟩),
  (node44,⟨((9497459 : Rat) / 16777216),((16405315 : Rat) / 16777216)⟩),
  (node45,⟨((10542651 : Rat) / 8388608),((9351443 : Rat) / 4194304)⟩),
  (node46,⟨((-10314279 : Rat) / 8388608),((-8616171 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf14R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((16696363 : Rat) / 134217728),((10259779 : Rat) / 16777216)⟩),
  (node40,⟨((13978431 : Rat) / 134217728),((8692241 : Rat) / 16777216)⟩),
  (node25,⟨((1412881 : Rat) / 16777216),((2156969 : Rat) / 8388608)⟩),
  (node41,⟨((12009487 : Rat) / 268435456),((2359185 : Rat) / 16777216)⟩),
  (node42,⟨((4995793 : Rat) / 33554432),((11051427 : Rat) / 16777216)⟩),
  (node63,⟨((9991585 : Rat) / 33554432),((2762857 : Rat) / 2097152)⟩),
  (node64,⟨((420717 : Rat) / 16777216),((11366649 : Rat) / 33554432)⟩),
  (node65,⟨((-2188581 : Rat) / 4194304),((-12918285 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf14 : RationalAlbedoRangeWitness := {
  sine := ⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩
  cosine := ⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩
  half := fun _ => leaf14Half
  fresnel := (some leaf14F)
  reflection := (some leaf14R)
  transmission := none }
private noncomputable def leaf15Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-2079431 : Rat) / 4194304),((-12179419 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((13729423 : Rat) / 134217728),((4746365 : Rat) / 16777216)⟩),
  (node23,⟨((6864711 : Rat) / 134217728),((9789379 : Rat) / 67108864)⟩),
  (node24,⟨((11235297 : Rat) / 4294967296),((11424059 : Rat) / 536870912)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((846843 : Rat) / 2097152),((9112475 : Rat) / 16777216)⟩),
  (node27,⟨((13549487 : Rat) / 67108864),((9397241 : Rat) / 33554432)⟩),
  (node28,⟨((2735683 : Rat) / 67108864),((10527151 : Rat) / 134217728)⟩),
  (node29,⟨((11644937 : Rat) / 268435456),((13383167 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((1455617 : Rat) / 33554432),((13490349 : Rat) / 134217728)⟩),
  (node34,⟨((13977467 : Rat) / 67108864),((10637917 : Rat) / 33554432)⟩),
  (node35,⟨((2706609 : Rat) / 16777216),((5875119 : Rat) / 8388608)⟩),
  (node36,⟨((10684547 : Rat) / 16777216),((11279553 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9105131 : Rat) / 67108864)⟩),
]
private noncomputable def leaf15F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((2706609 : Rat) / 16777216),((5875119 : Rat) / 8388608)⟩),
  (node40,⟨((9064045 : Rat) / 67108864),((9954981 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9105131 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((4979369 : Rat) / 67108864)⟩),
  (node42,⟨((2266011 : Rat) / 16777216),((699989 : Rat) / 1048576)⟩),
  (node43,⟨((1224233 : Rat) / 67108864),((1869143 : Rat) / 4194304)⟩),
  (node44,⟨((9300643 : Rat) / 16777216),((16471159 : Rat) / 16777216)⟩),
  (node45,⟨((10324175 : Rat) / 8388608),((586811 : Rat) / 262144)⟩),
  (node46,⟨((-10389345 : Rat) / 8388608),((-15484535 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf15R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((2706609 : Rat) / 16777216),((5875119 : Rat) / 8388608)⟩),
  (node40,⟨((9064045 : Rat) / 67108864),((9954981 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9105131 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((4979369 : Rat) / 67108864)⟩),
  (node42,⟨((2266011 : Rat) / 16777216),((699989 : Rat) / 1048576)⟩),
  (node63,⟨((9064043 : Rat) / 33554432),((11199825 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1519559 : Rat) / 8388608)⟩),
  (node65,⟨((-9175041 : Rat) / 16777216),((-11747555 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf15 : RationalAlbedoRangeWitness := {
  sine := ⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩
  cosine := ⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩
  half := fun _ => leaf15Half
  fresnel := (some leaf15F)
  reflection := (some leaf15R)
  transmission := none }
private noncomputable def leaf16Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15990783 : Rat) / 16777216),((16252929 : Rat) / 16777216)⟩),
  (node3,⟨((16777183 : Rat) / 536870912),((12582929 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node15,⟨((-12643171 : Rat) / 16777216),((-11311611 : Rat) / 16777216)⟩),
  (node16,⟨((15253131 : Rat) / 33554432),((4763895 : Rat) / 8388608)⟩),
  (node17,⟨((14498851 : Rat) / 33554432),((9150651 : Rat) / 16777216)⟩),
  (node18,⟨((2757095 : Rat) / 4194304),((12390419 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-4929149 : Rat) / 8388608),((-7568375 : Rat) / 16777216)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((11238655 : Rat) / 1073741824),((13070797 : Rat) / 67108864)⟩),
  (node23,⟨((5619327 : Rat) / 1073741824),((3369815 : Rat) / 33554432)⟩),
  (node24,⟨((941063 : Rat) / 34359738368),((2707399 : Rat) / 268435456)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((1700773 : Rat) / 4194304),((2249625 : Rat) / 4194304)⟩),
  (node27,⟨((13606183 : Rat) / 67108864),((1159963 : Rat) / 4194304)⟩),
  (node28,⟨((11034501 : Rat) / 268435456),((10265459 : Rat) / 134217728)⟩),
  (node29,⟨((2760463 : Rat) / 67108864),((11619159 : Rat) / 134217728)⟩),
  (node31,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node32,⟨((3244369 : Rat) / 1073741824),((15434045 : Rat) / 2147483648)⟩),
  (node33,⟨((11852943 : Rat) / 268435456),((3145947 : Rat) / 33554432)⟩),
  (node34,⟨((7050875 : Rat) / 33554432),((10274263 : Rat) / 33554432)⟩),
  (node35,⟨((9176001 : Rat) / 536870912),((16036625 : Rat) / 33554432)⟩),
  (node36,⟨((11109013 : Rat) / 16777216),((11040305 : Rat) / 8388608)⟩),
  (node37,⟨((12047425 : Rat) / 67108864),((13537291 : Rat) / 33554432)⟩),
]
private noncomputable def leaf16F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9176001 : Rat) / 536870912),((16036625 : Rat) / 33554432)⟩),
  (node40,⟨((15364555 : Rat) / 1073741824),((13586473 : Rat) / 33554432)⟩),
  (node25,⟨((12047425 : Rat) / 67108864),((13537291 : Rat) / 33554432)⟩),
  (node41,⟨((3200097 : Rat) / 33554432),((14806413 : Rat) / 67108864)⟩),
  (node42,⟨((3680239 : Rat) / 33554432),((10494841 : Rat) / 16777216)⟩),
  (node43,⟨((3229179 : Rat) / 268435456),((13129913 : Rat) / 33554432)⟩),
  (node44,⟨((10212259 : Rat) / 16777216),((16575393 : Rat) / 16777216)⟩),
  (node45,⟨((5668057 : Rat) / 4194304),((1181049 : Rat) / 524288)⟩),
  (node46,⟨((-10508177 : Rat) / 8388608),((-11790023 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf16R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9176001 : Rat) / 536870912),((16036625 : Rat) / 33554432)⟩),
  (node40,⟨((15364555 : Rat) / 1073741824),((13586473 : Rat) / 33554432)⟩),
  (node25,⟨((12047425 : Rat) / 67108864),((13537291 : Rat) / 33554432)⟩),
  (node41,⟨((3200097 : Rat) / 33554432),((14806413 : Rat) / 67108864)⟩),
  (node42,⟨((3680239 : Rat) / 33554432),((10494841 : Rat) / 16777216)⟩),
  (node63,⟨((14720955 : Rat) / 67108864),((5247421 : Rat) / 4194304)⟩),
  (node64,⟨((10570859 : Rat) / 268435456),((1058517 : Rat) / 2097152)⟩),
  (node65,⟨((-4257181 : Rat) / 8388608),((-14232319 : Rat) / 536870912)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf16 : RationalAlbedoRangeWitness := {
  sine := ⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩
  cosine := ⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩
  half := fun _ => leaf16Half
  fresnel := (some leaf16F)
  reflection := (some leaf16R)
  transmission := none }
private noncomputable def leaf17Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-4750103 : Rat) / 8388608),((-14378997 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((8539135 : Rat) / 268435456),((14586303 : Rat) / 67108864)⟩),
  (node23,⟨((4269567 : Rat) / 268435456),((7521063 : Rat) / 67108864)⟩),
  (node24,⟨((1086545 : Rat) / 4294967296),((13486479 : Rat) / 1073741824)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((3231263 : Rat) / 8388608),((1083955 : Rat) / 2097152)⟩),
  (node27,⟨((12925051 : Rat) / 67108864),((4471315 : Rat) / 16777216)⟩),
  (node28,⟨((9957369 : Rat) / 268435456),((9533243 : Rat) / 134217728)⟩),
  (node29,⟨((10025277 : Rat) / 268435456),((5609527 : Rat) / 67108864)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((639253 : Rat) / 16777216),((11647779 : Rat) / 134217728)⟩),
  (node34,⟨((13099547 : Rat) / 67108864),((4942385 : Rat) / 16777216)⟩),
  (node35,⟨((7246647 : Rat) / 134217728),((9632587 : Rat) / 16777216)⟩),
  (node36,⟨((10968709 : Rat) / 16777216),((1431657 : Rat) / 1048576)⟩),
  (node37,⟨((6261055 : Rat) / 67108864),((4857665 : Rat) / 16777216)⟩),
]
private noncomputable def leaf17F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((7246647 : Rat) / 134217728),((9632587 : Rat) / 16777216)⟩),
  (node40,⟨((6066995 : Rat) / 134217728),((16321749 : Rat) / 33554432)⟩),
  (node25,⟨((6261055 : Rat) / 67108864),((4857665 : Rat) / 16777216)⟩),
  (node41,⟨((13304741 : Rat) / 268435456),((10626143 : Rat) / 67108864)⟩),
  (node42,⟨((12719365 : Rat) / 134217728),((10817411 : Rat) / 16777216)⟩),
  (node43,⟨((2410743 : Rat) / 268435456),((13949441 : Rat) / 33554432)⟩),
  (node44,⟨((9802495 : Rat) / 16777216),((8313273 : Rat) / 8388608)⟩),
  (node45,⟨((1360157 : Rat) / 1048576),((4738775 : Rat) / 2097152)⟩),
  (node46,⟨((-10566493 : Rat) / 8388608),((-9970591 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf17R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((7246647 : Rat) / 134217728),((9632587 : Rat) / 16777216)⟩),
  (node40,⟨((6066995 : Rat) / 134217728),((16321749 : Rat) / 33554432)⟩),
  (node25,⟨((6261055 : Rat) / 67108864),((4857665 : Rat) / 16777216)⟩),
  (node41,⟨((13304741 : Rat) / 268435456),((10626143 : Rat) / 67108864)⟩),
  (node42,⟨((12719365 : Rat) / 134217728),((10817411 : Rat) / 16777216)⟩),
  (node63,⟨((3179841 : Rat) / 16777216),((2704353 : Rat) / 2097152)⟩),
  (node64,⟨((4746713 : Rat) / 268435456),((12528269 : Rat) / 33554432)⟩),
  (node65,⟨((-8878371 : Rat) / 16777216),((-10595045 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf17 : RationalAlbedoRangeWitness := {
  sine := ⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩
  cosine := ⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩
  half := fun _ => leaf17Half
  fresnel := (some leaf17F)
  reflection := (some leaf17R)
  transmission := none }
private noncomputable def leaf18Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-9112475 : Rat) / 16777216),((-846843 : Rat) / 2097152)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((14742831 : Rat) / 268435456),((16245321 : Rat) / 67108864)⟩),
  (node23,⟨((7371415 : Rat) / 268435456),((4188247 : Rat) / 33554432)⟩),
  (node24,⟨((6477565 : Rat) / 8589934592),((4182199 : Rat) / 268435456)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((12179419 : Rat) / 33554432),((2079431 : Rat) / 4194304)⟩),
  (node27,⟨((6089709 : Rat) / 33554432),((4288827 : Rat) / 16777216)⟩),
  (node28,⟨((4420823 : Rat) / 134217728),((8770961 : Rat) / 134217728)⟩),
  (node29,⟨((9044069 : Rat) / 268435456),((10862061 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((2261017 : Rat) / 67108864),((10969243 : Rat) / 134217728)⟩),
  (node34,⟨((6159023 : Rat) / 33554432),((9592533 : Rat) / 33554432)⟩),
  (node35,⟨((3223127 : Rat) / 33554432),((11408813 : Rat) / 16777216)⟩),
  (node36,⟨((10650821 : Rat) / 16777216),((11682793 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((5165863 : Rat) / 33554432)⟩),
]
private noncomputable def leaf18F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((3223127 : Rat) / 33554432),((11408813 : Rat) / 16777216)⟩),
  (node40,⟨((10793789 : Rat) / 134217728),((9665721 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((5165863 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((5650163 : Rat) / 67108864)⟩),
  (node42,⟨((2698447 : Rat) / 33554432),((11078263 : Rat) / 16777216)⟩),
  (node43,⟨((3472145 : Rat) / 536870912),((3657577 : Rat) / 8388608)⟩),
  (node44,⟨((9462061 : Rat) / 16777216),((2083589 : Rat) / 2097152)⟩),
  (node45,⟨((10503357 : Rat) / 8388608),((4750793 : Rat) / 2097152)⟩),
  (node46,⟨((-10614565 : Rat) / 8388608),((-8458995 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf18R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((3223127 : Rat) / 33554432),((11408813 : Rat) / 16777216)⟩),
  (node40,⟨((10793789 : Rat) / 134217728),((9665721 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((5165863 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((5650163 : Rat) / 67108864)⟩),
  (node42,⟨((2698447 : Rat) / 33554432),((11078263 : Rat) / 16777216)⟩),
  (node63,⟨((10793787 : Rat) / 67108864),((1384783 : Rat) / 1048576)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((13644409 : Rat) / 67108864)⟩),
  (node65,⟨((-9175041 : Rat) / 16777216),((-11003587 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf18 : RationalAlbedoRangeWitness := {
  sine := ⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩
  cosine := ⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩
  half := fun _ => leaf18Half
  fresnel := (some leaf18F)
  reflection := (some leaf18R)
  transmission := none }
private noncomputable def leaf19Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-10243569 : Rat) / 16777216),((-15683429 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((-13418689 : Rat) / 1073741824),((11977439 : Rat) / 67108864)⟩),
  (node23,⟨((-1729753 : Rat) / 268435456),((12351735 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((9093605 : Rat) / 1073741824)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((11335595 : Rat) / 33554432),((970731 : Rat) / 2097152)⟩),
  (node27,⟨((5667797 : Rat) / 33554432),((16017063 : Rat) / 67108864)⟩),
  (node28,⟨((15317879 : Rat) / 536870912),((15291353 : Rat) / 268435456)⟩),
  (node29,⟨((7658939 : Rat) / 268435456),((4391189 : Rat) / 67108864)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((7861711 : Rat) / 268435456),((9211103 : Rat) / 134217728)⟩),
  (node34,⟨((2871167 : Rat) / 16777216),((4395121 : Rat) / 16777216)⟩),
  (node35,⟨((-10107543 : Rat) / 268435456),((9021931 : Rat) / 16777216)⟩),
  (node36,⟨((10817659 : Rat) / 16777216),((11699153 : Rat) / 8388608)⟩),
  (node37,⟨((14081317 : Rat) / 134217728),((11081419 : Rat) / 33554432)⟩),
]
private noncomputable def leaf19F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-10107543 : Rat) / 268435456),((9021931 : Rat) / 16777216)⟩),
  (node40,⟨((-8563265 : Rat) / 268435456),((15287035 : Rat) / 33554432)⟩),
  (node25,⟨((14081317 : Rat) / 134217728),((11081419 : Rat) / 33554432)⟩),
  (node41,⟨((7480699 : Rat) / 134217728),((12120303 : Rat) / 67108864)⟩),
  (node42,⟨((12796265 : Rat) / 536870912),((5336797 : Rat) / 8388608)⟩),
  (node43,⟨((4879963 : Rat) / 8589934592),((212203 : Rat) / 524288)⟩),
  (node44,⟨((9986719 : Rat) / 16777216),((8383843 : Rat) / 8388608)⟩),
  (node45,⟨((5542877 : Rat) / 4194304),((2389501 : Rat) / 1048576)⟩),
  (node46,⟨((-10727401 : Rat) / 8388608),((-10788583 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf19R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-10107543 : Rat) / 268435456),((9021931 : Rat) / 16777216)⟩),
  (node40,⟨((-8563265 : Rat) / 268435456),((15287035 : Rat) / 33554432)⟩),
  (node25,⟨((14081317 : Rat) / 134217728),((11081419 : Rat) / 33554432)⟩),
  (node41,⟨((7480699 : Rat) / 134217728),((12120303 : Rat) / 67108864)⟩),
  (node42,⟨((12796265 : Rat) / 536870912),((5336797 : Rat) / 8388608)⟩),
  (node63,⟨((1599533 : Rat) / 33554432),((10673595 : Rat) / 8388608)⟩),
  (node64,⟨((1342507 : Rat) / 268435456),((7049953 : Rat) / 16777216)⟩),
  (node65,⟨((-4545567 : Rat) / 8388608),((-14903543 : Rat) / 134217728)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf19 : RationalAlbedoRangeWitness := {
  sine := ⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩
  cosine := ⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩
  half := fun _ => leaf19Half
  fresnel := (some leaf19F)
  reflection := (some leaf19R)
  transmission := none }
private noncomputable def leaf20Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-9825499 : Rat) / 16777216),((-14778669 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((13337791 : Rat) / 1073741824),((13786959 : Rat) / 67108864)⟩),
  (node23,⟨((6668895 : Rat) / 1073741824),((7108901 : Rat) / 67108864)⟩),
  (node24,⟨((10603465 : Rat) / 274877906944),((12048835 : Rat) / 1073741824)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((10681657 : Rat) / 33554432),((7448901 : Rat) / 16777216)⟩),
  (node27,⟨((1335207 : Rat) / 8388608),((15363359 : Rat) / 67108864)⟩),
  (node28,⟨((6800757 : Rat) / 268435456),((3517163 : Rat) / 67108864)⟩),
  (node29,⟨((13622223 : Rat) / 536870912),((8540431 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((6811111 : Rat) / 268435456),((8647613 : Rat) / 134217728)⟩),
  (node34,⟨((10689783 : Rat) / 67108864),((8517127 : Rat) / 33554432)⟩),
  (node35,⟨((821033 : Rat) / 33554432),((11157157 : Rat) / 16777216)⟩),
  (node36,⟨((5260237 : Rat) / 8388608),((753507 : Rat) / 524288)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11905449 : Rat) / 67108864)⟩),
]
private noncomputable def leaf20F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((821033 : Rat) / 33554432),((11157157 : Rat) / 16777216)⟩),
  (node40,⟨((5499043 : Rat) / 268435456),((4726257 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11905449 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((6510793 : Rat) / 67108864)⟩),
  (node42,⟨((10998085 : Rat) / 536870912),((11080213 : Rat) / 16777216)⟩),
  (node43,⟨((14419301 : Rat) / 34359738368),((14635459 : Rat) / 33554432)⟩),
  (node44,⟨((9459485 : Rat) / 16777216),((131017 : Rat) / 131072)⟩),
  (node45,⟨((5250249 : Rat) / 4194304),((9559423 : Rat) / 4194304)⟩),
  (node46,⟨((-10730239 : Rat) / 8388608),((-8447559 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf20R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((821033 : Rat) / 33554432),((11157157 : Rat) / 16777216)⟩),
  (node40,⟨((5499043 : Rat) / 268435456),((4726257 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11905449 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((6510793 : Rat) / 67108864)⟩),
  (node42,⟨((10998085 : Rat) / 536870912),((11080213 : Rat) / 16777216)⟩),
  (node63,⟨((2749521 : Rat) / 67108864),((5540107 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15725485 : Rat) / 67108864)⟩),
  (node65,⟨((-9175041 : Rat) / 16777216),((-9963049 : Rat) / 33554432)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf20 : RationalAlbedoRangeWitness := {
  sine := ⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩
  cosine := ⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩
  half := fun _ => leaf20Half
  fresnel := (some leaf20F)
  reflection := (some leaf20R)
  transmission := none }
private noncomputable def leaf21Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5447285 : Rat) / 8388608),((-8412893 : Rat) / 16777216)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((-13770689 : Rat) / 268435456),((9692725 : Rat) / 67108864)⟩),
  (node23,⟨((-221891 : Rat) / 8388608),((1249453 : Rat) / 16777216)⟩),
  (node24,⟨((0 : Rat) / 1),((11910499 : Rat) / 2147483648)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((9625937 : Rat) / 33554432),((13583113 : Rat) / 33554432)⟩),
  (node27,⟨((601621 : Rat) / 4194304),((7003793 : Rat) / 33554432)⟩),
  (node28,⟨((5522885 : Rat) / 268435456),((11695175 : Rat) / 268435456)⟩),
  (node29,⟨((11045769 : Rat) / 536870912),((3295997 : Rat) / 67108864)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((11451313 : Rat) / 536870912),((14041437 : Rat) / 268435456)⟩),
  (node34,⟨((9801049 : Rat) / 67108864),((15348493 : Rat) / 67108864)⟩),
  (node35,⟨((-12154499 : Rat) / 67108864),((1069393 : Rat) / 2097152)⟩),
  (node36,⟨((10521969 : Rat) / 16777216),((5994469 : Rat) / 4194304)⟩),
  (node37,⟨((16129033 : Rat) / 134217728),((12984979 : Rat) / 33554432)⟩),
]
private noncomputable def leaf21F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12154499 : Rat) / 67108864),((1069393 : Rat) / 2097152)⟩),
  (node40,⟨((-10297477 : Rat) / 67108864),((14496097 : Rat) / 33554432)⟩),
  (node25,⟨((16129033 : Rat) / 134217728),((12984979 : Rat) / 33554432)⟩),
  (node41,⟨((2142137 : Rat) / 33554432),((7101161 : Rat) / 33554432)⟩),
  (node42,⟨((-12026407 : Rat) / 134217728),((5399315 : Rat) / 8388608)⟩),
  (node43,⟨((0 : Rat) / 1),((13901045 : Rat) / 33554432)⟩),
  (node44,⟨((9826693 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10908117 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10078035 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf21R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12154499 : Rat) / 67108864),((1069393 : Rat) / 2097152)⟩),
  (node40,⟨((-10297477 : Rat) / 67108864),((14496097 : Rat) / 33554432)⟩),
  (node25,⟨((16129033 : Rat) / 134217728),((12984979 : Rat) / 33554432)⟩),
  (node41,⟨((2142137 : Rat) / 33554432),((7101161 : Rat) / 33554432)⟩),
  (node42,⟨((-12026407 : Rat) / 134217728),((5399315 : Rat) / 8388608)⟩),
  (node63,⟨((-1503301 : Rat) / 8388608),((10798631 : Rat) / 8388608)⟩),
  (node64,⟨((-9308021 : Rat) / 134217728),((16715527 : Rat) / 33554432)⟩),
  (node65,⟨((-646159 : Rat) / 1048576),((-8882119 : Rat) / 268435456)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf21 : RationalAlbedoRangeWitness := {
  sine := ⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩
  cosine := ⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩
  half := fun _ => leaf21Half
  fresnel := (some leaf21F)
  reflection := (some leaf21R)
  transmission := none }
private noncomputable def leaf22Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-10449931 : Rat) / 16777216),((-7927563 : Rat) / 16777216)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((-13312929 : Rat) / 536870912),((11634045 : Rat) / 67108864)⟩),
  (node23,⟨((-13728959 : Rat) / 1073741824),((5998805 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((8579651 : Rat) / 1073741824)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((9070627 : Rat) / 33554432),((6514373 : Rat) / 16777216)⟩),
  (node27,⟨((4535313 : Rat) / 33554432),((13435895 : Rat) / 67108864)⟩),
  (node28,⟨((9808093 : Rat) / 536870912),((10760027 : Rat) / 268435456)⟩),
  (node29,⟨((2452023 : Rat) / 134217728),((12904941 : Rat) / 268435456)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((9808091 : Rat) / 536870912),((13119305 : Rat) / 268435456)⟩),
  (node34,⟨((283457 : Rat) / 2097152),((14835951 : Rat) / 67108864)⟩),
  (node35,⟨((-12696687 : Rat) / 134217728),((11095517 : Rat) / 16777216)⟩),
  (node36,⟨((320547 : Rat) / 524288),((6212829 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((876915 : Rat) / 4194304)⟩),
]
private noncomputable def leaf22F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12696687 : Rat) / 134217728),((11095517 : Rat) / 16777216)⟩),
  (node40,⟨((-10756827 : Rat) / 134217728),((9400291 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((876915 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15346013 : Rat) / 134217728)⟩),
  (node42,⟨((-2689207 : Rat) / 33554432),((707409 : Rat) / 1048576)⟩),
  (node43,⟨((0 : Rat) / 1),((3817959 : Rat) / 8388608)⟩),
  (node44,⟨((9141297 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10147293 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-14069479 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf22R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12696687 : Rat) / 134217728),((11095517 : Rat) / 16777216)⟩),
  (node40,⟨((-10756827 : Rat) / 134217728),((9400291 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((876915 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15346013 : Rat) / 134217728)⟩),
  (node42,⟨((-2689207 : Rat) / 33554432),((707409 : Rat) / 1048576)⟩),
  (node63,⟨((-10756829 : Rat) / 67108864),((11318545 : Rat) / 8388608)⟩),
  (node64,⟨((-2248961 : Rat) / 67108864),((4732801 : Rat) / 16777216)⟩),
  (node65,⟨((-9737281 : Rat) / 16777216),((-16720379 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf22 : RationalAlbedoRangeWitness := {
  sine := ⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩
  cosine := ⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩
  half := fun _ => leaf22Half
  fresnel := (some leaf22F)
  reflection := (some leaf22R)
  transmission := none }
private noncomputable def leaf23Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-2744939 : Rat) / 4194304),((-16768491 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((-15133665 : Rat) / 268435456),((9807315 : Rat) / 67108864)⟩),
  (node23,⟨((-15606593 : Rat) / 536870912),((10113795 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((6096891 : Rat) / 1073741824)⟩),
  (node25,⟨((12511359 : Rat) / 33554432),((16181377 : Rat) / 33554432)⟩),
  (node26,⟨((7361843 : Rat) / 33554432),((11046279 : Rat) / 33554432)⟩),
  (node27,⟨((14723685 : Rat) / 134217728),((2847869 : Rat) / 16777216)⟩),
  (node28,⟨((12921505 : Rat) / 1073741824),((15469281 : Rat) / 536870912)⟩),
  (node29,⟨((403797 : Rat) / 33554432),((578679 : Rat) / 16777216)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((12921503 : Rat) / 1073741824),((2368307 : Rat) / 67108864)⟩),
  (node34,⟨((7361841 : Rat) / 67108864),((12606919 : Rat) / 67108864)⟩),
  (node35,⟨((-2222909 : Rat) / 8388608),((360137 : Rat) / 524288)⟩),
  (node36,⟨((1224637 : Rat) / 2097152),((12980265 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1080459 : Rat) / 4194304)⟩),
]
private noncomputable def leaf23F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-2222909 : Rat) / 8388608),((360137 : Rat) / 524288)⟩),
  (node40,⟨((-15066259 : Rat) / 67108864),((4881817 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1080459 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9454017 : Rat) / 67108864)⟩),
  (node42,⟨((-3766565 : Rat) / 16777216),((12127139 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((8765907 : Rat) / 16777216)⟩),
  (node44,⟨((16022617 : Rat) / 33554432),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((4446475 : Rat) / 4194304),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-16138943 : Rat) / 268435456)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf23R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-2222909 : Rat) / 8388608),((360137 : Rat) / 524288)⟩),
  (node40,⟨((-15066259 : Rat) / 67108864),((4881817 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1080459 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9454017 : Rat) / 67108864)⟩),
  (node42,⟨((-3766565 : Rat) / 16777216),((12127139 : Rat) / 16777216)⟩),
  (node63,⟨((-15066261 : Rat) / 33554432),((3031785 : Rat) / 2097152)⟩),
  (node64,⟨((-15524367 : Rat) / 134217728),((12495879 : Rat) / 33554432)⟩),
  (node65,⟨((-11115587 : Rat) / 16777216),((-10659825 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf23 : RationalAlbedoRangeWitness := {
  sine := ⟨((12511359 : Rat) / 33554432),((16181377 : Rat) / 33554432)⟩
  cosine := ⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩
  half := fun _ => leaf23Half
  fresnel := (some leaf23F)
  reflection := (some leaf23R)
  transmission := none }
private noncomputable def leaf24Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-2744939 : Rat) / 4194304),((-16768491 : Rat) / 33554432)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((-15133665 : Rat) / 268435456),((9807315 : Rat) / 67108864)⟩),
  (node23,⟨((-15606593 : Rat) / 536870912),((10113795 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((6096891 : Rat) / 1073741824)⟩),
  (node25,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node26,⟨((-11046279 : Rat) / 33554432),((-7361843 : Rat) / 33554432)⟩),
  (node27,⟨((-2847869 : Rat) / 16777216),((-14723685 : Rat) / 134217728)⟩),
  (node28,⟨((12921505 : Rat) / 1073741824),((15469281 : Rat) / 536870912)⟩),
  (node29,⟨((403797 : Rat) / 33554432),((578679 : Rat) / 16777216)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((12921503 : Rat) / 1073741824),((2368307 : Rat) / 67108864)⟩),
  (node34,⟨((7361841 : Rat) / 67108864),((12606919 : Rat) / 67108864)⟩),
  (node35,⟨((-2222909 : Rat) / 8388608),((360137 : Rat) / 524288)⟩),
  (node36,⟨((-12980265 : Rat) / 8388608),((-1224637 : Rat) / 2097152)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1080459 : Rat) / 4194304)⟩),
]
private noncomputable def leaf24F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-2222909 : Rat) / 8388608),((360137 : Rat) / 524288)⟩),
  (node40,⟨((-15066259 : Rat) / 67108864),((4881817 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1080459 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9454017 : Rat) / 67108864)⟩),
  (node42,⟨((-3766565 : Rat) / 16777216),((12127139 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((8765907 : Rat) / 16777216)⟩),
  (node44,⟨((16022617 : Rat) / 33554432),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((4446475 : Rat) / 4194304),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-16138943 : Rat) / 268435456)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf24R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-2222909 : Rat) / 8388608),((360137 : Rat) / 524288)⟩),
  (node40,⟨((-15066259 : Rat) / 67108864),((4881817 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1080459 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9454017 : Rat) / 67108864)⟩),
  (node42,⟨((-3766565 : Rat) / 16777216),((12127139 : Rat) / 16777216)⟩),
  (node63,⟨((-15066261 : Rat) / 33554432),((3031785 : Rat) / 2097152)⟩),
  (node64,⟨((-15524367 : Rat) / 134217728),((12495879 : Rat) / 33554432)⟩),
  (node65,⟨((-11115587 : Rat) / 16777216),((-10659825 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf24 : RationalAlbedoRangeWitness := {
  sine := ⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩
  cosine := ⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩
  half := fun _ => leaf24Half
  fresnel := (some leaf24F)
  reflection := (some leaf24R)
  transmission := none }
private noncomputable def leaf25Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16252927 : Rat) / 16777216),((16515073 : Rat) / 16777216)⟩),
  (node3,⟨((16777151 : Rat) / 1073741824),((8388625 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node15,⟨((-6552141 : Rat) / 8388608),((-5892857 : Rat) / 8388608)⟩),
  (node16,⟨((16558533 : Rat) / 33554432),((5117721 : Rat) / 8388608)⟩),
  (node17,⟨((13083547 : Rat) / 33554432),((8497951 : Rat) / 16777216)⟩),
  (node18,⟨((5238147 : Rat) / 8388608),((11940351 : Rat) / 16777216)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5447285 : Rat) / 8388608),((-8412893 : Rat) / 16777216)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((-13770689 : Rat) / 268435456),((9692725 : Rat) / 67108864)⟩),
  (node23,⟨((-221891 : Rat) / 8388608),((1249453 : Rat) / 16777216)⟩),
  (node24,⟨((0 : Rat) / 1),((11910499 : Rat) / 2147483648)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-13583113 : Rat) / 33554432),((-9625937 : Rat) / 33554432)⟩),
  (node27,⟨((-7003793 : Rat) / 33554432),((-601621 : Rat) / 4194304)⟩),
  (node28,⟨((5522885 : Rat) / 268435456),((11695175 : Rat) / 268435456)⟩),
  (node29,⟨((11045769 : Rat) / 536870912),((3295997 : Rat) / 67108864)⟩),
  (node31,⟨((14755511 : Rat) / 536870912),((15171337 : Rat) / 268435456)⟩),
  (node32,⟨((12977427 : Rat) / 17179869184),((6859585 : Rat) / 2147483648)⟩),
  (node33,⟨((11451313 : Rat) / 536870912),((14041437 : Rat) / 268435456)⟩),
  (node34,⟨((9801049 : Rat) / 67108864),((15348493 : Rat) / 67108864)⟩),
  (node35,⟨((-12154499 : Rat) / 67108864),((1069393 : Rat) / 2097152)⟩),
  (node36,⟨((-5994469 : Rat) / 4194304),((-10521969 : Rat) / 16777216)⟩),
  (node37,⟨((16129033 : Rat) / 134217728),((12984979 : Rat) / 33554432)⟩),
]
private noncomputable def leaf25F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12154499 : Rat) / 67108864),((1069393 : Rat) / 2097152)⟩),
  (node40,⟨((-10297477 : Rat) / 67108864),((14496097 : Rat) / 33554432)⟩),
  (node25,⟨((16129033 : Rat) / 134217728),((12984979 : Rat) / 33554432)⟩),
  (node41,⟨((2142137 : Rat) / 33554432),((7101161 : Rat) / 33554432)⟩),
  (node42,⟨((-12026407 : Rat) / 134217728),((5399315 : Rat) / 8388608)⟩),
  (node43,⟨((0 : Rat) / 1),((13901045 : Rat) / 33554432)⟩),
  (node44,⟨((9826693 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10908117 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10078035 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf25R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12154499 : Rat) / 67108864),((1069393 : Rat) / 2097152)⟩),
  (node40,⟨((-10297477 : Rat) / 67108864),((14496097 : Rat) / 33554432)⟩),
  (node25,⟨((16129033 : Rat) / 134217728),((12984979 : Rat) / 33554432)⟩),
  (node41,⟨((2142137 : Rat) / 33554432),((7101161 : Rat) / 33554432)⟩),
  (node42,⟨((-12026407 : Rat) / 134217728),((5399315 : Rat) / 8388608)⟩),
  (node63,⟨((-1503301 : Rat) / 8388608),((10798631 : Rat) / 8388608)⟩),
  (node64,⟨((-9308021 : Rat) / 134217728),((16715527 : Rat) / 33554432)⟩),
  (node65,⟨((-646159 : Rat) / 1048576),((-8882119 : Rat) / 268435456)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf25 : RationalAlbedoRangeWitness := {
  sine := ⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩
  cosine := ⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩
  half := fun _ => leaf25Half
  fresnel := (some leaf25F)
  reflection := (some leaf25R)
  transmission := none }
private noncomputable def leaf26Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((16515071 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node3,⟨((-8388609 : Rat) / 70368744177664),((8388641 : Rat) / 536870912)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((-3792827 : Rat) / 17592186044416),((7585683 : Rat) / 268435456)⟩),
  (node15,⟨((-3391349 : Rat) / 4194304),((-6129909 : Rat) / 8388608)⟩),
  (node16,⟨((2239691 : Rat) / 4194304),((5484223 : Rat) / 8388608)⟩),
  (node17,⟨((11617539 : Rat) / 33554432),((15636905 : Rat) / 33554432)⟩),
  (node18,⟨((1233991 : Rat) / 2097152),((5726515 : Rat) / 8388608)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-10449931 : Rat) / 16777216),((-7927563 : Rat) / 16777216)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((-13312929 : Rat) / 536870912),((11634045 : Rat) / 67108864)⟩),
  (node23,⟨((-13728959 : Rat) / 1073741824),((5998805 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((8579651 : Rat) / 1073741824)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-6514373 : Rat) / 16777216),((-9070627 : Rat) / 33554432)⟩),
  (node27,⟨((-13435895 : Rat) / 67108864),((-4535313 : Rat) / 33554432)⟩),
  (node28,⟨((9808093 : Rat) / 536870912),((10760027 : Rat) / 268435456)⟩),
  (node29,⟨((2452023 : Rat) / 134217728),((12904941 : Rat) / 268435456)⟩),
  (node31,⟨((0 : Rat) / 1),((7585683 : Rat) / 268435456)⟩),
  (node32,⟨((0 : Rat) / 1),((13719223 : Rat) / 17179869184)⟩),
  (node33,⟨((9808091 : Rat) / 536870912),((13119305 : Rat) / 268435456)⟩),
  (node34,⟨((283457 : Rat) / 2097152),((14835951 : Rat) / 67108864)⟩),
  (node35,⟨((-12696687 : Rat) / 134217728),((11095517 : Rat) / 16777216)⟩),
  (node36,⟨((-6212829 : Rat) / 4194304),((-320547 : Rat) / 524288)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((876915 : Rat) / 4194304)⟩),
]
private noncomputable def leaf26F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12696687 : Rat) / 134217728),((11095517 : Rat) / 16777216)⟩),
  (node40,⟨((-10756827 : Rat) / 134217728),((9400291 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((876915 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15346013 : Rat) / 134217728)⟩),
  (node42,⟨((-2689207 : Rat) / 33554432),((707409 : Rat) / 1048576)⟩),
  (node43,⟨((0 : Rat) / 1),((3817959 : Rat) / 8388608)⟩),
  (node44,⟨((9141297 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10147293 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-14069479 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf26R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((-12696687 : Rat) / 134217728),((11095517 : Rat) / 16777216)⟩),
  (node40,⟨((-10756827 : Rat) / 134217728),((9400291 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((876915 : Rat) / 4194304)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15346013 : Rat) / 134217728)⟩),
  (node42,⟨((-2689207 : Rat) / 33554432),((707409 : Rat) / 1048576)⟩),
  (node63,⟨((-10756829 : Rat) / 67108864),((11318545 : Rat) / 8388608)⟩),
  (node64,⟨((-2248961 : Rat) / 67108864),((4732801 : Rat) / 16777216)⟩),
  (node65,⟨((-9737281 : Rat) / 16777216),((-16720379 : Rat) / 67108864)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf26 : RationalAlbedoRangeWitness := {
  sine := ⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩
  cosine := ⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩
  half := fun _ => leaf26Half
  fresnel := (some leaf26F)
  reflection := (some leaf26R)
  transmission := none }
private noncomputable def leaf27Half : RationalExpressionWitness := [
  (node0,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node2,⟨((15990783 : Rat) / 16777216),((16252929 : Rat) / 16777216)⟩),
  (node3,⟨((16777183 : Rat) / 536870912),((12582929 : Rat) / 268435456)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node8,⟨((7023061 : Rat) / 16777216),((7329049 : Rat) / 16777216)⟩),
  (node9,⟨((11759611 : Rat) / 67108864),((12806645 : Rat) / 67108864)⟩),
  (node10,⟨((15349755 : Rat) / 33554432),((16438525 : Rat) / 33554432)⟩),
  (node11,⟨((11347381 : Rat) / 16777216),((733933 : Rat) / 1048576)⟩),
  (node12,⟨((3183481 : Rat) / 4194304),((13565391 : Rat) / 16777216)⟩),
  (node13,⟨((14755569 : Rat) / 8388608),((15171305 : Rat) / 8388608)⟩),
  (node14,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node15,⟨((-12643171 : Rat) / 16777216),((-11311611 : Rat) / 16777216)⟩),
  (node16,⟨((15253131 : Rat) / 33554432),((4763895 : Rat) / 8388608)⟩),
  (node17,⟨((14498851 : Rat) / 33554432),((9150651 : Rat) / 16777216)⟩),
  (node18,⟨((2757095 : Rat) / 4194304),((12390419 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-4929149 : Rat) / 8388608),((-7568375 : Rat) / 16777216)⟩),
  (node21,⟨((5016951 : Rat) / 8388608),((5418037 : Rat) / 8388608)⟩),
  (node22,⟨((11238655 : Rat) / 1073741824),((13070797 : Rat) / 67108864)⟩),
  (node23,⟨((5619327 : Rat) / 1073741824),((3369815 : Rat) / 33554432)⟩),
  (node24,⟨((941063 : Rat) / 34359738368),((2707399 : Rat) / 268435456)⟩),
  (node25,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node26,⟨((-2249625 : Rat) / 4194304),((-1700773 : Rat) / 4194304)⟩),
  (node27,⟨((-1159963 : Rat) / 4194304),((-13606183 : Rat) / 67108864)⟩),
  (node28,⟨((11034501 : Rat) / 268435456),((10265459 : Rat) / 134217728)⟩),
  (node29,⟨((2760463 : Rat) / 67108864),((11619159 : Rat) / 134217728)⟩),
  (node31,⟨((14755539 : Rat) / 268435456),((11378495 : Rat) / 134217728)⟩),
  (node32,⟨((3244369 : Rat) / 1073741824),((15434045 : Rat) / 2147483648)⟩),
  (node33,⟨((11852943 : Rat) / 268435456),((3145947 : Rat) / 33554432)⟩),
  (node34,⟨((7050875 : Rat) / 33554432),((10274263 : Rat) / 33554432)⟩),
  (node35,⟨((9176001 : Rat) / 536870912),((16036625 : Rat) / 33554432)⟩),
  (node36,⟨((-11040305 : Rat) / 8388608),((-11109013 : Rat) / 16777216)⟩),
  (node37,⟨((12047425 : Rat) / 67108864),((13537291 : Rat) / 33554432)⟩),
]
private noncomputable def leaf27F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9176001 : Rat) / 536870912),((16036625 : Rat) / 33554432)⟩),
  (node40,⟨((15364555 : Rat) / 1073741824),((13586473 : Rat) / 33554432)⟩),
  (node25,⟨((12047425 : Rat) / 67108864),((13537291 : Rat) / 33554432)⟩),
  (node41,⟨((3200097 : Rat) / 33554432),((14806413 : Rat) / 67108864)⟩),
  (node42,⟨((3680239 : Rat) / 33554432),((10494841 : Rat) / 16777216)⟩),
  (node43,⟨((3229179 : Rat) / 268435456),((13129913 : Rat) / 33554432)⟩),
  (node44,⟨((10212259 : Rat) / 16777216),((16575393 : Rat) / 16777216)⟩),
  (node45,⟨((5668057 : Rat) / 4194304),((1181049 : Rat) / 524288)⟩),
  (node46,⟨((-10508177 : Rat) / 8388608),((-11790023 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf27R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((17 : Rat) / 32),((35 : Rat) / 64)⟩),
  (node5,⟨((9469951 : Rat) / 33554432),((10035201 : Rat) / 33554432)⟩),
  (node6,⟨((11759615 : Rat) / 16777216),((12042241 : Rat) / 16777216)⟩),
  (node7,⟨((14046123 : Rat) / 16777216),((1776739 : Rat) / 2097152)⟩),
  (node2,⟨((9176001 : Rat) / 536870912),((16036625 : Rat) / 33554432)⟩),
  (node40,⟨((15364555 : Rat) / 1073741824),((13586473 : Rat) / 33554432)⟩),
  (node25,⟨((12047425 : Rat) / 67108864),((13537291 : Rat) / 33554432)⟩),
  (node41,⟨((3200097 : Rat) / 33554432),((14806413 : Rat) / 67108864)⟩),
  (node42,⟨((3680239 : Rat) / 33554432),((10494841 : Rat) / 16777216)⟩),
  (node63,⟨((14720955 : Rat) / 67108864),((5247421 : Rat) / 4194304)⟩),
  (node64,⟨((10570859 : Rat) / 268435456),((1058517 : Rat) / 2097152)⟩),
  (node65,⟨((-4257181 : Rat) / 8388608),((-14232319 : Rat) / 536870912)⟩),
  (node30,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
  (node89,⟨((0 : Rat) / 1),((0 : Rat) / 1)⟩),
]
private noncomputable def leaf27 : RationalAlbedoRangeWitness := {
  sine := ⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩
  cosine := ⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩
  half := fun _ => leaf27Half
  fresnel := (some leaf27F)
  reflection := (some leaf27R)
  transmission := none }
noncomputable def certificate : RationalAlbedoCertificate := (.splitU ((1 : Rat) / 2) (.splitV ((1 : Rat) / 2) (.leaf none) (.splitU ((1 : Rat) / 4) (.leaf none) (.splitV ((3 : Rat) / 4) (.leaf none) (.splitU ((3 : Rat) / 8) (.splitV ((7 : Rat) / 8) (.leaf none) (.splitU ((5 : Rat) / 16) (.splitV ((15 : Rat) / 16) (.leaf none) (.splitU ((9 : Rat) / 32) (.leaf none) (.splitV ((31 : Rat) / 32) (.leaf none) (.splitU ((19 : Rat) / 64) (.leaf none) (.splitV ((63 : Rat) / 64) (.leaf (some leaf0)) (.leaf (some leaf1))))))) (.splitV ((15 : Rat) / 16) (.leaf none) (.splitU ((11 : Rat) / 32) (.splitV ((31 : Rat) / 32) (.splitU ((21 : Rat) / 64) (.splitV ((61 : Rat) / 64) (.leaf (some leaf2)) (.leaf (some leaf3))) (.splitV ((61 : Rat) / 64) (.leaf (some leaf4)) (.leaf (some leaf5)))) (.splitU ((21 : Rat) / 64) (.splitV ((63 : Rat) / 64) (.leaf (some leaf6)) (.leaf (some leaf7))) (.splitV ((63 : Rat) / 64) (.leaf (some leaf8)) (.leaf (some leaf9))))) (.splitV ((31 : Rat) / 32) (.splitU ((23 : Rat) / 64) (.splitV ((61 : Rat) / 64) (.leaf none) (.leaf (some leaf10))) (.splitV ((61 : Rat) / 64) (.leaf none) (.leaf (some leaf11)))) (.splitU ((23 : Rat) / 64) (.splitV ((63 : Rat) / 64) (.leaf (some leaf12)) (.leaf (some leaf13))) (.splitV ((63 : Rat) / 64) (.leaf (some leaf14)) (.leaf (some leaf15))))))))) (.splitV ((7 : Rat) / 8) (.leaf none) (.splitU ((7 : Rat) / 16) (.splitV ((15 : Rat) / 16) (.leaf none) (.splitU ((13 : Rat) / 32) (.splitV ((31 : Rat) / 32) (.splitU ((25 : Rat) / 64) (.splitV ((61 : Rat) / 64) (.leaf none) (.leaf (some leaf16))) (.leaf none)) (.splitU ((25 : Rat) / 64) (.splitV ((63 : Rat) / 64) (.leaf (some leaf17)) (.leaf (some leaf18))) (.splitV ((63 : Rat) / 64) (.leaf (some leaf19)) (.leaf (some leaf20))))) (.splitV ((31 : Rat) / 32) (.leaf none) (.splitU ((27 : Rat) / 64) (.splitV ((63 : Rat) / 64) (.leaf (some leaf21)) (.leaf (some leaf22))) (.splitV ((63 : Rat) / 64) (.leaf none) (.leaf (some leaf23))))))) (.leaf none))))))) (.splitV ((1 : Rat) / 2) (.leaf none) (.splitU ((3 : Rat) / 4) (.splitV ((3 : Rat) / 4) (.leaf none) (.splitU ((5 : Rat) / 8) (.splitV ((7 : Rat) / 8) (.leaf none) (.splitU ((9 : Rat) / 16) (.leaf none) (.splitV ((15 : Rat) / 16) (.leaf none) (.splitU ((19 : Rat) / 32) (.splitV ((31 : Rat) / 32) (.leaf none) (.splitU ((37 : Rat) / 64) (.splitV ((63 : Rat) / 64) (.leaf none) (.leaf (some leaf24))) (.splitV ((63 : Rat) / 64) (.leaf (some leaf25)) (.leaf (some leaf26))))) (.splitV ((31 : Rat) / 32) (.splitU ((39 : Rat) / 64) (.leaf none) (.splitV ((61 : Rat) / 64) (.leaf none) (.leaf (some leaf27)))) (.leaf none)))))) (.leaf none))) (.leaf none))))
noncomputable def tableUpper : Rat := installedEntryQ 1 32 34
theorem certificate_accepted : checkRationalAlbedoCertificate params certificate tableUpper = true := by
  decide +kernel
theorem physical_bound (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta) :
    visibleNormalAlbedo mu alpha eta ≤ (tableUpper : ℝ) := by
  apply checkRationalAlbedoCertificate_visible_sound params certificate tableUpper certificate_accepted mu alpha eta hm ha he
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) hm.1
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) ha.1
  · exact le_trans (by norm_num [params,installedAlbedoCellParameters,installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth]) he.1
theorem installed_cell_bound : InstalledVisibleAlbedoCellBound 1 32 34 := by
  exact installedVisibleAlbedoCell_of_certificate 1 32 34 (by decide) (by decide) (by decide) certificate certificate_accepted
end Cell1_32_34
end MtlxSpec.Certified.AlbedoCertificates
