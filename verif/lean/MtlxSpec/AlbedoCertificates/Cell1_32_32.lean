import MtlxSpec.AlbedoCellOracle
namespace MtlxSpec.Certified.AlbedoCertificates
namespace Cell1_32_32
open MtlxSpec.AlbedoTableLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
noncomputable def params : RationalAlbedoParameters := installedAlbedoCellParameters 1 32 32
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-2416645 : Rat) / 8388608),((-387367 : Rat) / 2097152)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((11407731 : Rat) / 33554432),((16558543 : Rat) / 33554432)⟩),
  (node23,⟨((5703865 : Rat) / 33554432),((533625 : Rat) / 2097152)⟩),
  (node24,⟨((15513455 : Rat) / 536870912),((4345027 : Rat) / 67108864)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((4869399 : Rat) / 8388608),((6148307 : Rat) / 8388608)⟩),
  (node27,⟨((9738797 : Rat) / 33554432),((3170221 : Rat) / 8388608)⟩),
  (node28,⟨((11306305 : Rat) / 134217728),((9584715 : Rat) / 67108864)⟩),
  (node29,⟨((3796167 : Rat) / 33554432),((13929743 : Rat) / 67108864)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((1910385 : Rat) / 16777216),((3534529 : Rat) / 16777216)⟩),
  (node34,⟨((11322709 : Rat) / 33554432),((7700621 : Rat) / 16777216)⟩),
  (node35,⟨((6213457 : Rat) / 16777216),((12651027 : Rat) / 16777216)⟩),
  (node36,⟨((2652219 : Rat) / 4194304),((9394835 : Rat) / 8388608)⟩),
  (node37,⟨((1979549 : Rat) / 33554432),((5540881 : Rat) / 33554432)⟩),
]
private noncomputable def leaf0F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((6213457 : Rat) / 16777216),((12651027 : Rat) / 16777216)⟩),
  (node40,⟨((2661889 : Rat) / 8388608),((10956113 : Rat) / 16777216)⟩),
  (node25,⟨((1979549 : Rat) / 33554432),((5540881 : Rat) / 33554432)⟩),
  (node41,⟨((15836391 : Rat) / 536870912),((2857017 : Rat) / 33554432)⟩),
  (node42,⟨((11637329 : Rat) / 33554432),((12384623 : Rat) / 16777216)⟩),
  (node43,⟨((8072103 : Rat) / 67108864),((9142095 : Rat) / 16777216)⟩),
  (node44,⟨((15270241 : Rat) / 33554432),((14759191 : Rat) / 16777216)⟩),
  (node45,⟨((4237681 : Rat) / 4194304),((8413111 : Rat) / 4194304)⟩),
  (node46,⟨((-8437615 : Rat) / 8388608),((-11104511 : Rat) / 1073741824)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf0R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((6213457 : Rat) / 16777216),((12651027 : Rat) / 16777216)⟩),
  (node40,⟨((2661889 : Rat) / 8388608),((10956113 : Rat) / 16777216)⟩),
  (node25,⟨((1979549 : Rat) / 33554432),((5540881 : Rat) / 33554432)⟩),
  (node41,⟨((15836391 : Rat) / 536870912),((2857017 : Rat) / 33554432)⟩),
  (node42,⟨((11637329 : Rat) / 33554432),((12384623 : Rat) / 16777216)⟩),
  (node63,⟨((727333 : Rat) / 1048576),((774039 : Rat) / 524288)⟩),
  (node64,⟨((10984735 : Rat) / 268435456),((2045087 : Rat) / 8388608)⟩),
  (node65,⟨((-15928413 : Rat) / 33554432),((-8596867 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-9316293 : Rat) / 33554432),((-11777367 : Rat) / 67108864)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((5879009 : Rat) / 16777216),((4216933 : Rat) / 8388608)⟩),
  (node23,⟨((11758017 : Rat) / 67108864),((8697425 : Rat) / 33554432)⟩),
  (node24,⟨((8240399 : Rat) / 268435456),((2254403 : Rat) / 33554432)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((4626483 : Rat) / 8388608),((11851023 : Rat) / 16777216)⟩),
  (node27,⟨((9252965 : Rat) / 33554432),((1527671 : Rat) / 4194304)⟩),
  (node28,⟨((637899 : Rat) / 8388608),((2225665 : Rat) / 16777216)⟩),
  (node29,⟨((14326583 : Rat) / 134217728),((13411467 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((7163291 : Rat) / 67108864),((13463561 : Rat) / 67108864)⟩),
  (node34,⟨((10962667 : Rat) / 33554432),((15029341 : Rat) / 33554432)⟩),
  (node35,⟨((6562721 : Rat) / 16777216),((6655251 : Rat) / 8388608)⟩),
  (node36,⟨((10329059 : Rat) / 16777216),((9351765 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11445737 : Rat) / 134217728)⟩),
]
private noncomputable def leaf1F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((6562721 : Rat) / 16777216),((6655251 : Rat) / 8388608)⟩),
  (node40,⟨((11246065 : Rat) / 33554432),((11527235 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11445737 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((11803417 : Rat) / 268435456)⟩),
  (node42,⟨((702879 : Rat) / 2097152),((6132475 : Rat) / 8388608)⟩),
  (node43,⟨((15076869 : Rat) / 134217728),((2241567 : Rat) / 4194304)⟩),
  (node44,⟨((15621895 : Rat) / 33554432),((232697 : Rat) / 262144)⟩),
  (node45,⟨((8670539 : Rat) / 8388608),((4244581 : Rat) / 2097152)⟩),
  (node46,⟨((-8589717 : Rat) / 8388608),((-9021791 : Rat) / 268435456)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf1R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((6562721 : Rat) / 16777216),((6655251 : Rat) / 8388608)⟩),
  (node40,⟨((11246065 : Rat) / 33554432),((11527235 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11445737 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((11803417 : Rat) / 268435456)⟩),
  (node42,⟨((702879 : Rat) / 2097152),((6132475 : Rat) / 8388608)⟩),
  (node63,⟨((11246063 : Rat) / 16777216),((12264951 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1045923 : Rat) / 8388608)⟩),
  (node65,⟨((-8650753 : Rat) / 16777216),((-12593523 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((5451607 : Rat) / 67108864),((3739459 : Rat) / 33554432)⟩),
  (node15,⟨((-5887759 : Rat) / 8388608),((-10428333 : Rat) / 16777216)⟩),
  (node16,⟨((12964025 : Rat) / 33554432),((8264949 : Rat) / 16777216)⟩),
  (node17,⟨((4256133 : Rat) / 8388608),((10295205 : Rat) / 16777216)⟩),
  (node18,⟨((5975201 : Rat) / 8388608),((13142485 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-6337867 : Rat) / 16777216),((-8911833 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((8398577 : Rat) / 33554432),((6922291 : Rat) / 16777216)⟩),
  (node23,⟨((524911 : Rat) / 4194304),((7138613 : Rat) / 33554432)⟩),
  (node24,⟨((8408555 : Rat) / 536870912),((12149763 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((1268687 : Rat) / 2097152),((12599397 : Rat) / 16777216)⟩),
  (node27,⟨((10149495 : Rat) / 33554432),((12993129 : Rat) / 33554432)⟩),
  (node28,⟨((767501 : Rat) / 8388608),((10062541 : Rat) / 67108864)⟩),
  (node29,⟨((7191077 : Rat) / 67108864),((13099983 : Rat) / 67108864)⟩),
  (node31,⟨((5451607 : Rat) / 67108864),((3739459 : Rat) / 33554432)⟩),
  (node32,⟨((1771451 : Rat) / 268435456),((13335757 : Rat) / 1073741824)⟩),
  (node33,⟨((15267879 : Rat) / 134217728),((13933469 : Rat) / 67108864)⟩),
  (node34,⟨((11317077 : Rat) / 33554432),((7644685 : Rat) / 16777216)⟩),
  (node35,⟨((2303965 : Rat) / 8388608),((5291387 : Rat) / 8388608)⟩),
  (node36,⟨((11137165 : Rat) / 16777216),((9630957 : Rat) / 8388608)⟩),
  (node37,⟨((5982115 : Rat) / 33554432),((5543633 : Rat) / 16777216)⟩),
]
private noncomputable def leaf2F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2303965 : Rat) / 8388608),((5291387 : Rat) / 8388608)⟩),
  (node40,⟨((987035 : Rat) / 4194304),((9164953 : Rat) / 16777216)⟩),
  (node25,⟨((5982115 : Rat) / 33554432),((5543633 : Rat) / 16777216)⟩),
  (node41,⟨((11964229 : Rat) / 134217728),((714609 : Rat) / 4194304)⟩),
  (node42,⟨((1360917 : Rat) / 4194304),((6011695 : Rat) / 8388608)⟩),
  (node43,⟨((14130363 : Rat) / 134217728),((4308281 : Rat) / 8388608)⟩),
  (node44,⟨((16321307 : Rat) / 33554432),((7505461 : Rat) / 8388608)⟩),
  (node45,⟨((4529365 : Rat) / 4194304),((2139151 : Rat) / 1048576)⟩),
  (node46,⟨((-8724601 : Rat) / 8388608),((-10721951 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf2R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2303965 : Rat) / 8388608),((5291387 : Rat) / 8388608)⟩),
  (node40,⟨((987035 : Rat) / 4194304),((9164953 : Rat) / 16777216)⟩),
  (node25,⟨((5982115 : Rat) / 33554432),((5543633 : Rat) / 16777216)⟩),
  (node41,⟨((11964229 : Rat) / 134217728),((714609 : Rat) / 4194304)⟩),
  (node42,⟨((1360917 : Rat) / 4194304),((6011695 : Rat) / 8388608)⟩),
  (node63,⟨((10887335 : Rat) / 16777216),((12023391 : Rat) / 8388608)⟩),
  (node64,⟨((485251 : Rat) / 4194304),((7945689 : Rat) / 16777216)⟩),
  (node65,⟨((-13419497 : Rat) / 33554432),((-14173407 : Rat) / 536870912)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node15,⟨((-12229819 : Rat) / 16777216),((-10895765 : Rat) / 16777216)⟩),
  (node16,⟨((14152251 : Rat) / 33554432),((8914977 : Rat) / 16777216)⟩),
  (node17,⟨((15724477 : Rat) / 33554432),((9701091 : Rat) / 16777216)⟩),
  (node18,⟨((11485053 : Rat) / 16777216),((6378819 : Rat) / 8388608)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-6152277 : Rat) / 16777216),((-4282403 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((8769757 : Rat) / 33554432),((14191609 : Rat) / 33554432)⟩),
  (node23,⟨((2192439 : Rat) / 16777216),((7317549 : Rat) / 33554432)⟩),
  (node24,⟨((9168221 : Rat) / 536870912),((12766487 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((9754275 : Rat) / 16777216),((6115227 : Rat) / 8388608)⟩),
  (node27,⟨((4877137 : Rat) / 16777216),((12612657 : Rat) / 33554432)⟩),
  (node28,⟨((5671135 : Rat) / 67108864),((9481855 : Rat) / 67108864)⟩),
  (node29,⟨((3408581 : Rat) / 33554432),((6336739 : Rat) / 33554432)⟩),
  (node31,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node32,⟨((1574621 : Rat) / 536870912),((7501367 : Rat) / 1073741824)⟩),
  (node33,⟨((7013989 : Rat) / 67108864),((6571157 : Rat) / 33554432)⟩),
  (node34,⟨((10847819 : Rat) / 33554432),((14848955 : Rat) / 33554432)⟩),
  (node35,⟨((2477145 : Rat) / 8388608),((11317309 : Rat) / 16777216)⟩),
  (node36,⟨((5510473 : Rat) / 8388608),((9753357 : Rat) / 8388608)⟩),
  (node37,⟨((16425437 : Rat) / 134217728),((2168791 : Rat) / 8388608)⟩),
]
private noncomputable def leaf3F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2477145 : Rat) / 8388608),((11317309 : Rat) / 16777216)⟩),
  (node40,⟨((2122453 : Rat) / 8388608),((9801079 : Rat) / 16777216)⟩),
  (node25,⟨((16425437 : Rat) / 134217728),((2168791 : Rat) / 8388608)⟩),
  (node41,⟨((4106359 : Rat) / 67108864),((1118283 : Rat) / 8388608)⟩),
  (node42,⟨((10542991 : Rat) / 33554432),((6018823 : Rat) / 8388608)⟩),
  (node43,⟨((13250667 : Rat) / 134217728),((8637007 : Rat) / 16777216)⟩),
  (node44,⟨((16280417 : Rat) / 33554432),((3780221 : Rat) / 4194304)⟩),
  (node45,⟨((9036035 : Rat) / 8388608),((8619285 : Rat) / 4194304)⟩),
  (node46,⟨((-8849963 : Rat) / 8388608),((-10358831 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf3R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2477145 : Rat) / 8388608),((11317309 : Rat) / 16777216)⟩),
  (node40,⟨((2122453 : Rat) / 8388608),((9801079 : Rat) / 16777216)⟩),
  (node25,⟨((16425437 : Rat) / 134217728),((2168791 : Rat) / 8388608)⟩),
  (node41,⟨((4106359 : Rat) / 67108864),((1118283 : Rat) / 8388608)⟩),
  (node42,⟨((10542991 : Rat) / 33554432),((6018823 : Rat) / 8388608)⟩),
  (node63,⟨((5271495 : Rat) / 8388608),((12037647 : Rat) / 8388608)⟩),
  (node64,⟨((10321927 : Rat) / 134217728),((1556107 : Rat) / 4194304)⟩),
  (node65,⟨((-14721023 : Rat) / 33554432),((-8656719 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((5451607 : Rat) / 67108864),((3739459 : Rat) / 33554432)⟩),
  (node15,⟨((-5887759 : Rat) / 8388608),((-10428333 : Rat) / 16777216)⟩),
  (node16,⟨((12964025 : Rat) / 33554432),((8264949 : Rat) / 16777216)⟩),
  (node17,⟨((4256133 : Rat) / 8388608),((10295205 : Rat) / 16777216)⟩),
  (node18,⟨((5975201 : Rat) / 8388608),((13142485 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-14950637 : Rat) / 33554432),((-1372549 : Rat) / 4194304)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((12247349 : Rat) / 67108864),((11776023 : Rat) / 33554432)⟩),
  (node23,⟨((3061837 : Rat) / 33554432),((12144025 : Rat) / 67108864)⟩),
  (node24,⟨((8940549 : Rat) / 1073741824),((137349 : Rat) / 4194304)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((4798331 : Rat) / 8388608),((11991417 : Rat) / 16777216)⟩),
  (node27,⟨((9596661 : Rat) / 33554432),((6183075 : Rat) / 16777216)⟩),
  (node28,⟨((5489343 : Rat) / 67108864),((9114843 : Rat) / 67108864)⟩),
  (node29,⟨((6048127 : Rat) / 67108864),((2828107 : Rat) / 16777216)⟩),
  (node31,⟨((5451607 : Rat) / 67108864),((3739459 : Rat) / 33554432)⟩),
  (node32,⟨((1771451 : Rat) / 268435456),((13335757 : Rat) / 1073741824)⟩),
  (node33,⟨((12981979 : Rat) / 134217728),((6072957 : Rat) / 33554432)⟩),
  (node34,⟨((5217775 : Rat) / 16777216),((7137483 : Rat) / 16777216)⟩),
  (node35,⟨((224909 : Rat) / 1048576),((4880983 : Rat) / 8388608)⟩),
  (node36,⟨((2819713 : Rat) / 4194304),((9940521 : Rat) / 8388608)⟩),
  (node37,⟨((12814429 : Rat) / 67108864),((6011923 : Rat) / 16777216)⟩),
]
private noncomputable def leaf4F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((224909 : Rat) / 1048576),((4880983 : Rat) / 8388608)⟩),
  (node40,⟨((6166567 : Rat) / 33554432),((8454113 : Rat) / 16777216)⟩),
  (node25,⟨((12814429 : Rat) / 67108864),((6011923 : Rat) / 16777216)⟩),
  (node41,⟨((3203607 : Rat) / 33554432),((1549949 : Rat) / 8388608)⟩),
  (node42,⟨((9370173 : Rat) / 33554432),((2888503 : Rat) / 4194304)⟩),
  (node43,⟨((327081 : Rat) / 4194304),((3978467 : Rat) / 8388608)⟩),
  (node44,⟨((8820281 : Rat) / 16777216),((15468893 : Rat) / 16777216)⟩),
  (node45,⟨((9790949 : Rat) / 8388608),((8817659 : Rat) / 4194304)⟩),
  (node46,⟨((-9246711 : Rat) / 8388608),((-11218727 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf4R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((224909 : Rat) / 1048576),((4880983 : Rat) / 8388608)⟩),
  (node40,⟨((6166567 : Rat) / 33554432),((8454113 : Rat) / 16777216)⟩),
  (node25,⟨((12814429 : Rat) / 67108864),((6011923 : Rat) / 16777216)⟩),
  (node41,⟨((3203607 : Rat) / 33554432),((1549949 : Rat) / 8388608)⟩),
  (node42,⟨((9370173 : Rat) / 33554432),((2888503 : Rat) / 4194304)⟩),
  (node63,⟨((2342543 : Rat) / 4194304),((11554013 : Rat) / 8388608)⟩),
  (node64,⟨((1789233 : Rat) / 16777216),((16560993 : Rat) / 33554432)⟩),
  (node65,⟨((-13723039 : Rat) / 33554432),((-13838271 : Rat) / 2147483648)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node15,⟨((-12229819 : Rat) / 16777216),((-10895765 : Rat) / 16777216)⟩),
  (node16,⟨((14152251 : Rat) / 33554432),((8914977 : Rat) / 16777216)⟩),
  (node17,⟨((15724477 : Rat) / 33554432),((9701091 : Rat) / 16777216)⟩),
  (node18,⟨((11485053 : Rat) / 16777216),((6378819 : Rat) / 8388608)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-14512843 : Rat) / 33554432),((-10552815 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((13122937 : Rat) / 67108864),((762725 : Rat) / 2097152)⟩),
  (node23,⟨((1640367 : Rat) / 16777216),((12584963 : Rat) / 67108864)⟩),
  (node24,⟨((10264601 : Rat) / 1073741824),((4720131 : Rat) / 134217728)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((1152871 : Rat) / 2097152),((2910069 : Rat) / 4194304)⟩),
  (node27,⟨((9222967 : Rat) / 33554432),((3001009 : Rat) / 8388608)⟩),
  (node28,⟨((10140313 : Rat) / 134217728),((2147211 : Rat) / 16777216)⟩),
  (node29,⟨((11423387 : Rat) / 134217728),((10948911 : Rat) / 67108864)⟩),
  (node31,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node32,⟨((1574621 : Rat) / 536870912),((7501367 : Rat) / 1073741824)⟩),
  (node33,⟨((11817041 : Rat) / 134217728),((11417747 : Rat) / 67108864)⟩),
  (node34,⟨((4978165 : Rat) / 16777216),((13840449 : Rat) / 33554432)⟩),
  (node35,⟨((7953727 : Rat) / 33554432),((5301669 : Rat) / 8388608)⟩),
  (node36,⟨((11179961 : Rat) / 16777216),((2528471 : Rat) / 2097152)⟩),
  (node37,⟨((8811151 : Rat) / 67108864),((9451937 : Rat) / 33554432)⟩),
]
private noncomputable def leaf5F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((7953727 : Rat) / 33554432),((5301669 : Rat) / 8388608)⟩),
  (node40,⟨((13629733 : Rat) / 67108864),((4591381 : Rat) / 8388608)⟩),
  (node25,⟨((8811151 : Rat) / 67108864),((9451937 : Rat) / 33554432)⟩),
  (node41,⟨((4405575 : Rat) / 67108864),((9747311 : Rat) / 67108864)⟩),
  (node42,⟨((9017653 : Rat) / 33554432),((11619591 : Rat) / 16777216)⟩),
  (node43,⟨((2423467 : Rat) / 33554432),((16095031 : Rat) / 33554432)⟩),
  (node44,⟨((8729699 : Rat) / 16777216),((15565483 : Rat) / 16777216)⟩),
  (node45,⟨((9690399 : Rat) / 8388608),((4436359 : Rat) / 2097152)⟩),
  (node46,⟨((-9356829 : Rat) / 8388608),((-10414327 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf5R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((7953727 : Rat) / 33554432),((5301669 : Rat) / 8388608)⟩),
  (node40,⟨((13629733 : Rat) / 67108864),((4591381 : Rat) / 8388608)⟩),
  (node25,⟨((8811151 : Rat) / 67108864),((9451937 : Rat) / 33554432)⟩),
  (node41,⟨((4405575 : Rat) / 67108864),((9747311 : Rat) / 67108864)⟩),
  (node42,⟨((9017653 : Rat) / 33554432),((11619591 : Rat) / 16777216)⟩),
  (node63,⟨((2254413 : Rat) / 4194304),((1452449 : Rat) / 1048576)⟩),
  (node64,⟨((1183985 : Rat) / 16777216),((13092477 : Rat) / 33554432)⟩),
  (node65,⟨((-14933535 : Rat) / 33554432),((-14738955 : Rat) / 134217728)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-11904765 : Rat) / 33554432),((-16378217 : Rat) / 67108864)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((4584773 : Rat) / 16777216),((14567307 : Rat) / 33554432)⟩),
  (node23,⟨((9169545 : Rat) / 67108864),((1877817 : Rat) / 8388608)⟩),
  (node24,⟨((5011591 : Rat) / 268435456),((6725687 : Rat) / 134217728)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((145725 : Rat) / 262144),((11833071 : Rat) / 16777216)⟩),
  (node27,⟨((9326399 : Rat) / 33554432),((12202855 : Rat) / 33554432)⟩),
  (node28,⟨((2592257 : Rat) / 33554432),((8875709 : Rat) / 67108864)⟩),
  (node29,⟨((12874823 : Rat) / 134217728),((12238553 : Rat) / 67108864)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((12973235 : Rat) / 134217728),((6223463 : Rat) / 33554432)⟩),
  (node34,⟨((10432035 : Rat) / 33554432),((14450771 : Rat) / 33554432)⟩),
  (node35,⟨((5322879 : Rat) / 16777216),((3019981 : Rat) / 4194304)⟩),
  (node36,⟨((1353483 : Rat) / 2097152),((4906281 : Rat) / 4194304)⟩),
  (node37,⟨((1054875 : Rat) / 16777216),((3006977 : Rat) / 16777216)⟩),
]
private noncomputable def leaf6F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((5322879 : Rat) / 16777216),((3019981 : Rat) / 4194304)⟩),
  (node40,⟨((2280359 : Rat) / 8388608),((10461523 : Rat) / 16777216)⟩),
  (node25,⟨((1054875 : Rat) / 16777216),((3006977 : Rat) / 16777216)⟩),
  (node41,⟨((8438999 : Rat) / 268435456),((12403781 : Rat) / 134217728)⟩),
  (node42,⟨((5088155 : Rat) / 16777216),((12011997 : Rat) / 16777216)⟩),
  (node43,⟨((12344989 : Rat) / 134217728),((537515 : Rat) / 1048576)⟩),
  (node44,⟨((16353951 : Rat) / 33554432),((15234093 : Rat) / 16777216)⟩),
  (node45,⟨((567303 : Rat) / 524288),((8683817 : Rat) / 4194304)⟩),
  (node46,⟨((-8979027 : Rat) / 8388608),((-11011839 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf6R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((5322879 : Rat) / 16777216),((3019981 : Rat) / 4194304)⟩),
  (node40,⟨((2280359 : Rat) / 8388608),((10461523 : Rat) / 16777216)⟩),
  (node25,⟨((1054875 : Rat) / 16777216),((3006977 : Rat) / 16777216)⟩),
  (node41,⟨((8438999 : Rat) / 268435456),((12403781 : Rat) / 134217728)⟩),
  (node42,⟨((5088155 : Rat) / 16777216),((12011997 : Rat) / 16777216)⟩),
  (node63,⟨((10176309 : Rat) / 16777216),((6005999 : Rat) / 4194304)⟩),
  (node64,⟨((10237439 : Rat) / 268435456),((8611633 : Rat) / 33554432)⟩),
  (node65,⟨((-16021825 : Rat) / 33554432),((-16331165 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-11473373 : Rat) / 33554432),((-15561169 : Rat) / 67108864)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((4800469 : Rat) / 16777216),((14975831 : Rat) / 33554432)⟩),
  (node23,⟨((9600937 : Rat) / 67108864),((15443827 : Rat) / 67108864)⟩),
  (node24,⟨((1373559 : Rat) / 67108864),((3554103 : Rat) / 67108864)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((2215285 : Rat) / 4194304),((11404277 : Rat) / 16777216)⟩),
  (node27,⟨((8861139 : Rat) / 33554432),((5880331 : Rat) / 16777216)⟩),
  (node28,⟨((9360287 : Rat) / 134217728),((2061027 : Rat) / 16777216)⟩),
  (node29,⟨((3026851 : Rat) / 33554432),((2949553 : Rat) / 16777216)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((12107403 : Rat) / 134217728),((5925153 : Rat) / 33554432)⟩),
  (node34,⟨((2519477 : Rat) / 8388608),((14100183 : Rat) / 33554432)⟩),
  (node35,⟨((5711875 : Rat) / 16777216),((401721 : Rat) / 524288)⟩),
  (node36,⟨((1317937 : Rat) / 2097152),((4894647 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12450581 : Rat) / 134217728)⟩),
]
private noncomputable def leaf7F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((5711875 : Rat) / 16777216),((401721 : Rat) / 524288)⟩),
  (node40,⟨((9788031 : Rat) / 33554432),((11132821 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12450581 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12839663 : Rat) / 268435456)⟩),
  (node42,⟨((4894015 : Rat) / 16777216),((11935301 : Rat) / 16777216)⟩),
  (node43,⟨((2855227 : Rat) / 33554432),((8490767 : Rat) / 16777216)⟩),
  (node44,⟨((16572897 : Rat) / 33554432),((15349603 : Rat) / 16777216)⟩),
  (node45,⟨((9198369 : Rat) / 8388608),((8749661 : Rat) / 4194304)⟩),
  (node46,⟨((-9110715 : Rat) / 8388608),((-12956175 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf7R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((5711875 : Rat) / 16777216),((401721 : Rat) / 524288)⟩),
  (node40,⟨((9788031 : Rat) / 33554432),((11132821 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12450581 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12839663 : Rat) / 268435456)⟩),
  (node42,⟨((4894015 : Rat) / 16777216),((11935301 : Rat) / 16777216)⟩),
  (node63,⟨((9788029 : Rat) / 16777216),((5967651 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8857337 : Rat) / 67108864)⟩),
  (node65,⟨((-8650753 : Rat) / 16777216),((-12348547 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-14041303 : Rat) / 33554432),((-1261239 : Rat) / 4194304)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((14066017 : Rat) / 67108864),((12666503 : Rat) / 33554432)⟩),
  (node23,⟨((439563 : Rat) / 4194304),((3265583 : Rat) / 16777216)⟩),
  (node24,⟨((11792945 : Rat) / 1073741824),((10170015 : Rat) / 268435456)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((8818399 : Rat) / 16777216),((5631035 : Rat) / 8388608)⟩),
  (node27,⟨((4409199 : Rat) / 16777216),((11614011 : Rat) / 33554432)⟩),
  (node28,⟨((9270207 : Rat) / 134217728),((2009947 : Rat) / 16777216)⟩),
  (node29,⟨((2686081 : Rat) / 33554432),((10582293 : Rat) / 67108864)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((677671 : Rat) / 8388608),((5395333 : Rat) / 33554432)⟩),
  (node34,⟨((298033 : Rat) / 1048576),((3363753 : Rat) / 8388608)⟩),
  (node35,⟨((2192385 : Rat) / 8388608),((11489373 : Rat) / 16777216)⟩),
  (node36,⟨((2748941 : Rat) / 4194304),((10215459 : Rat) / 8388608)⟩),
  (node37,⟨((9063541 : Rat) / 134217728),((6578317 : Rat) / 33554432)⟩),
]
private noncomputable def leaf8F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2192385 : Rat) / 8388608),((11489373 : Rat) / 16777216)⟩),
  (node40,⟨((15027733 : Rat) / 67108864),((9950091 : Rat) / 16777216)⟩),
  (node25,⟨((9063541 : Rat) / 134217728),((6578317 : Rat) / 33554432)⟩),
  (node41,⟨((2265885 : Rat) / 67108864),((3391945 : Rat) / 33554432)⟩),
  (node42,⟨((1080851 : Rat) / 4194304),((11646065 : Rat) / 16777216)⟩),
  (node43,⟨((4456477 : Rat) / 67108864),((2021057 : Rat) / 4194304)⟩),
  (node44,⟨((8692987 : Rat) / 16777216),((7831549 : Rat) / 8388608)⟩),
  (node45,⟨((9649647 : Rat) / 8388608),((8928361 : Rat) / 4194304)⟩),
  (node46,⟨((-9468115 : Rat) / 8388608),((-10088311 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf8R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2192385 : Rat) / 8388608),((11489373 : Rat) / 16777216)⟩),
  (node40,⟨((15027733 : Rat) / 67108864),((9950091 : Rat) / 16777216)⟩),
  (node25,⟨((9063541 : Rat) / 134217728),((6578317 : Rat) / 33554432)⟩),
  (node41,⟨((2265885 : Rat) / 67108864),((3391945 : Rat) / 33554432)⟩),
  (node42,⟨((1080851 : Rat) / 4194304),((11646065 : Rat) / 16777216)⟩),
  (node63,⟨((8646807 : Rat) / 16777216),((5823033 : Rat) / 4194304)⟩),
  (node64,⟨((9342513 : Rat) / 268435456),((9132805 : Rat) / 33554432)⟩),
  (node65,⟨((-16133691 : Rat) / 33554432),((-15288821 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-6766245 : Rat) / 16777216),((-2396641 : Rat) / 8388608)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((15083643 : Rat) / 67108864),((13169851 : Rat) / 33554432)⟩),
  (node23,⟨((7541821 : Rat) / 67108864),((6790705 : Rat) / 33554432)⟩),
  (node24,⟨((13561025 : Rat) / 1073741824),((5497179 : Rat) / 134217728)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((16756965 : Rat) / 33554432),((10853967 : Rat) / 16777216)⟩),
  (node27,⟨((4189241 : Rat) / 16777216),((5596577 : Rat) / 16777216)⟩),
  (node28,⟨((16736735 : Rat) / 268435456),((14935339 : Rat) / 134217728)⟩),
  (node29,⟨((10063495 : Rat) / 134217728),((2554065 : Rat) / 16777216)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((5031747 : Rat) / 67108864),((5134177 : Rat) / 33554432)⟩),
  (node34,⟨((2296991 : Rat) / 8388608),((13125335 : Rat) / 33554432)⟩),
  (node35,⟨((9640191 : Rat) / 33554432),((774989 : Rat) / 1048576)⟩),
  (node36,⟨((5354819 : Rat) / 8388608),((10219347 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3414135 : Rat) / 33554432)⟩),
]
private noncomputable def leaf9F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((9640191 : Rat) / 33554432),((774989 : Rat) / 1048576)⟩),
  (node40,⟨((16519705 : Rat) / 67108864),((10738565 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3414135 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((3520827 : Rat) / 67108864)⟩),
  (node42,⟨((2064963 : Rat) / 8388608),((11618773 : Rat) / 16777216)⟩),
  (node43,⟨((508317 : Rat) / 8388608),((16092765 : Rat) / 33554432)⟩),
  (node44,⟨((8730833 : Rat) / 16777216),((15760583 : Rat) / 16777216)⟩),
  (node45,⟨((4845829 : Rat) / 4194304),((4491965 : Rat) / 2097152)⟩),
  (node46,⟨((-9579253 : Rat) / 8388608),((-10424399 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf9R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((9640191 : Rat) / 33554432),((774989 : Rat) / 1048576)⟩),
  (node40,⟨((16519705 : Rat) / 67108864),((10738565 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3414135 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((3520827 : Rat) / 67108864)⟩),
  (node42,⟨((2064963 : Rat) / 8388608),((11618773 : Rat) / 16777216)⟩),
  (node63,⟨((16519703 : Rat) / 33554432),((5809387 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((2364401 : Rat) / 16777216)⟩),
  (node65,⟨((-8650753 : Rat) / 16777216),((-12048413 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node15,⟨((-12229819 : Rat) / 16777216),((-10895765 : Rat) / 16777216)⟩),
  (node16,⟨((14152251 : Rat) / 33554432),((8914977 : Rat) / 16777216)⟩),
  (node17,⟨((15724477 : Rat) / 33554432),((9701091 : Rat) / 16777216)⟩),
  (node18,⟨((11485053 : Rat) / 16777216),((6378819 : Rat) / 8388608)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-16594801 : Rat) / 33554432),((-1553387 : Rat) / 4194304)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((8959021 : Rat) / 67108864),((10329319 : Rat) / 33554432)⟩),
  (node23,⟨((2239755 : Rat) / 33554432),((10652111 : Rat) / 67108864)⟩),
  (node24,⟨((4784109 : Rat) / 1073741824),((13526377 : Rat) / 536870912)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((4298395 : Rat) / 8388608),((2736179 : Rat) / 4194304)⟩),
  (node27,⟨((8596789 : Rat) / 33554432),((11286739 : Rat) / 33554432)⟩),
  (node28,⟨((8810135 : Rat) / 134217728),((15186129 : Rat) / 134217728)⟩),
  (node29,⟨((2352037 : Rat) / 33554432),((9283863 : Rat) / 67108864)⟩),
  (node31,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node32,⟨((1574621 : Rat) / 536870912),((7501367 : Rat) / 1073741824)⟩),
  (node33,⟨((4900901 : Rat) / 67108864),((9752699 : Rat) / 67108864)⟩),
  (node34,⟨((9067715 : Rat) / 33554432),((12791527 : Rat) / 33554432)⟩),
  (node35,⟨((11750543 : Rat) / 67108864),((4927173 : Rat) / 8388608)⟩),
  (node36,⟨((11275445 : Rat) / 16777216),((10441445 : Rat) / 8388608)⟩),
  (node37,⟨((2383419 : Rat) / 16777216),((5189103 : Rat) / 16777216)⟩),
]
private noncomputable def leaf10F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((11750543 : Rat) / 67108864),((4927173 : Rat) / 8388608)⟩),
  (node40,⟨((157313 : Rat) / 1048576),((2133529 : Rat) / 4194304)⟩),
  (node25,⟨((2383419 : Rat) / 16777216),((5189103 : Rat) / 16777216)⟩),
  (node41,⟨((9533675 : Rat) / 134217728),((5351263 : Rat) / 33554432)⟩),
  (node42,⟨((14834869 : Rat) / 67108864),((11209749 : Rat) / 16777216)⟩),
  (node43,⟨((819837 : Rat) / 16777216),((7489829 : Rat) / 16777216)⟩),
  (node44,⟨((4643693 : Rat) / 8388608),((3989345 : Rat) / 4194304)⟩),
  (node45,⟨((10309459 : Rat) / 8388608),((9096109 : Rat) / 4194304)⟩),
  (node46,⟨((-9803611 : Rat) / 8388608),((-15366807 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf10R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((11750543 : Rat) / 67108864),((4927173 : Rat) / 8388608)⟩),
  (node40,⟨((157313 : Rat) / 1048576),((2133529 : Rat) / 4194304)⟩),
  (node25,⟨((2383419 : Rat) / 16777216),((5189103 : Rat) / 16777216)⟩),
  (node41,⟨((9533675 : Rat) / 134217728),((5351263 : Rat) / 33554432)⟩),
  (node42,⟨((14834869 : Rat) / 67108864),((11209749 : Rat) / 16777216)⟩),
  (node63,⟨((3708717 : Rat) / 8388608),((5604875 : Rat) / 4194304)⟩),
  (node64,⟨((8429933 : Rat) / 134217728),((13868463 : Rat) / 33554432)⟩),
  (node65,⟨((-7597011 : Rat) / 16777216),((-11635011 : Rat) / 134217728)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node15,⟨((-12229819 : Rat) / 16777216),((-10895765 : Rat) / 16777216)⟩),
  (node16,⟨((14152251 : Rat) / 33554432),((8914977 : Rat) / 16777216)⟩),
  (node17,⟨((15724477 : Rat) / 33554432),((9701091 : Rat) / 16777216)⟩),
  (node18,⟨((11485053 : Rat) / 16777216),((6378819 : Rat) / 8388608)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-9265191 : Rat) / 16777216),((-14169601 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((10175719 : Rat) / 134217728),((4293407 : Rat) / 16777216)⟩),
  (node23,⟨((5087859 : Rat) / 134217728),((8855153 : Rat) / 67108864)⟩),
  (node24,⟨((12343553 : Rat) / 8589934592),((9347647 : Rat) / 536870912)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((7881773 : Rat) / 16777216),((10150471 : Rat) / 16777216)⟩),
  (node27,⟨((15763545 : Rat) / 67108864),((5233837 : Rat) / 16777216)⟩),
  (node28,⟨((7405559 : Rat) / 134217728),((13062025 : Rat) / 134217728)⟩),
  (node29,⟨((15196853 : Rat) / 268435456),((7699469 : Rat) / 67108864)⟩),
  (node31,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node32,⟨((1574621 : Rat) / 536870912),((7501367 : Rat) / 1073741824)⟩),
  (node33,⟨((15984163 : Rat) / 268435456),((8168305 : Rat) / 67108864)⟩),
  (node34,⟨((1023493 : Rat) / 4194304),((5853235 : Rat) / 16777216)⟩),
  (node35,⟨((14583405 : Rat) / 134217728),((9072171 : Rat) / 16777216)⟩),
  (node36,⟨((2823955 : Rat) / 4194304),((10724211 : Rat) / 8388608)⟩),
  (node37,⟨((2604335 : Rat) / 16777216),((5746657 : Rat) / 16777216)⟩),
]
private noncomputable def leaf11F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((14583405 : Rat) / 134217728),((9072171 : Rat) / 16777216)⟩),
  (node40,⟨((3123817 : Rat) / 33554432),((1964183 : Rat) / 4194304)⟩),
  (node25,⟨((2604335 : Rat) / 16777216),((5746657 : Rat) / 16777216)⟩),
  (node41,⟨((10417339 : Rat) / 134217728),((11852481 : Rat) / 67108864)⟩),
  (node42,⟨((11456303 : Rat) / 67108864),((10819853 : Rat) / 16777216)⟩),
  (node43,⟨((7822923 : Rat) / 268435456),((13955739 : Rat) / 33554432)⟩),
  (node44,⟨((9799345 : Rat) / 16777216),((4072071 : Rat) / 4194304)⟩),
  (node45,⟨((10877759 : Rat) / 8388608),((2321183 : Rat) / 1048576)⟩),
  (node46,⟨((-10180857 : Rat) / 8388608),((-9956603 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf11R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((14583405 : Rat) / 134217728),((9072171 : Rat) / 16777216)⟩),
  (node40,⟨((3123817 : Rat) / 33554432),((1964183 : Rat) / 4194304)⟩),
  (node25,⟨((2604335 : Rat) / 16777216),((5746657 : Rat) / 16777216)⟩),
  (node41,⟨((10417339 : Rat) / 134217728),((11852481 : Rat) / 67108864)⟩),
  (node42,⟨((11456303 : Rat) / 67108864),((10819853 : Rat) / 16777216)⟩),
  (node63,⟨((5728151 : Rat) / 16777216),((5409927 : Rat) / 4194304)⟩),
  (node64,⟨((14226935 : Rat) / 268435456),((14824389 : Rat) / 33554432)⟩),
  (node65,⟨((-7761569 : Rat) / 16777216),((-15622615 : Rat) / 268435456)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-250869 : Rat) / 524288),((-11881977 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((10037391 : Rat) / 67108864),((5437219 : Rat) / 16777216)⟩),
  (node23,⟨((5018695 : Rat) / 67108864),((11214265 : Rat) / 67108864)⟩),
  (node24,⟨((12010239 : Rat) / 2147483648),((7495865 : Rat) / 268435456)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((16439379 : Rat) / 33554432),((10589109 : Rat) / 16777216)⟩),
  (node27,⟨((8219689 : Rat) / 33554432),((2730005 : Rat) / 8388608)⟩),
  (node28,⟨((8054171 : Rat) / 134217728),((3553833 : Rat) / 33554432)⟩),
  (node29,⟨((4402405 : Rat) / 67108864),((8981633 : Rat) / 67108864)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((4451611 : Rat) / 67108864),((4595003 : Rat) / 33554432)⟩),
  (node34,⟨((2160521 : Rat) / 8388608),((6208517 : Rat) / 16777216)⟩),
  (node35,⟨((6780985 : Rat) / 33554432),((10885347 : Rat) / 16777216)⟩),
  (node36,⟨((1388249 : Rat) / 2097152),((10599733 : Rat) / 8388608)⟩),
  (node37,⟨((9821191 : Rat) / 134217728),((3629783 : Rat) / 16777216)⟩),
]
private noncomputable def leaf12F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((6780985 : Rat) / 33554432),((10885347 : Rat) / 16777216)⟩),
  (node40,⟨((1452511 : Rat) / 8388608),((9426989 : Rat) / 16777216)⟩),
  (node25,⟨((9821191 : Rat) / 134217728),((3629783 : Rat) / 16777216)⟩),
  (node41,⟨((4910595 : Rat) / 134217728),((1871607 : Rat) / 16777216)⟩),
  (node42,⟨((14075385 : Rat) / 67108864),((11298597 : Rat) / 16777216)⟩),
  (node43,⟨((2952165 : Rat) / 67108864),((1902257 : Rat) / 4194304)⟩),
  (node44,⟨((9168187 : Rat) / 16777216),((2004897 : Rat) / 2097152)⟩),
  (node45,⟨((5088571 : Rat) / 4194304),((9142735 : Rat) / 4194304)⟩),
  (node46,⟨((-9896863 : Rat) / 8388608),((-14308271 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf12R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((6780985 : Rat) / 33554432),((10885347 : Rat) / 16777216)⟩),
  (node40,⟨((1452511 : Rat) / 8388608),((9426989 : Rat) / 16777216)⟩),
  (node25,⟨((9821191 : Rat) / 134217728),((3629783 : Rat) / 16777216)⟩),
  (node41,⟨((4910595 : Rat) / 134217728),((1871607 : Rat) / 16777216)⟩),
  (node42,⟨((14075385 : Rat) / 67108864),((11298597 : Rat) / 16777216)⟩),
  (node63,⟨((1759423 : Rat) / 4194304),((5649299 : Rat) / 4194304)⟩),
  (node64,⟨((8239569 : Rat) / 268435456),((9777895 : Rat) / 33554432)⟩),
  (node65,⟨((-16271559 : Rat) / 33554432),((-13998641 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-7736905 : Rat) / 16777216),((-5644615 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((11201003 : Rat) / 67108864),((11467185 : Rat) / 33554432)⟩),
  (node23,⟨((5600501 : Rat) / 67108864),((92387 : Rat) / 524288)⟩),
  (node24,⟨((58423 : Rat) / 8388608),((8335311 : Rat) / 268435456)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((976205 : Rat) / 2097152),((637837 : Rat) / 1048576)⟩),
  (node27,⟨((15619279 : Rat) / 67108864),((10524311 : Rat) / 33554432)⟩),
  (node28,⟨((3635315 : Rat) / 67108864),((3300939 : Rat) / 33554432)⟩),
  (node29,⟨((16410795 : Rat) / 268435456),((8685707 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((8205397 : Rat) / 134217728),((8737801 : Rat) / 67108864)⟩),
  (node34,⟨((16592993 : Rat) / 67108864),((12107683 : Rat) / 33554432)⟩),
  (node35,⟨((1940107 : Rat) / 8388608),((11956831 : Rat) / 16777216)⟩),
  (node36,⟨((5410779 : Rat) / 8388608),((10641159 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15123951 : Rat) / 134217728)⟩),
]
private noncomputable def leaf13F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((1940107 : Rat) / 8388608),((11956831 : Rat) / 16777216)⟩),
  (node40,⟨((6649245 : Rat) / 33554432),((5177461 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15123951 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15596575 : Rat) / 268435456)⟩),
  (node42,⟨((13298489 : Rat) / 67108864),((11329709 : Rat) / 16777216)⟩),
  (node43,⟨((10541069 : Rat) / 268435456),((3825495 : Rat) / 8388608)⟩),
  (node44,⟨((9126225 : Rat) / 16777216),((125925 : Rat) / 131072)⟩),
  (node45,⟨((10130563 : Rat) / 8388608),((4593947 : Rat) / 2097152)⟩),
  (node46,⟨((-9987181 : Rat) / 8388608),((-13935639 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf13R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((1940107 : Rat) / 8388608),((11956831 : Rat) / 16777216)⟩),
  (node40,⟨((6649245 : Rat) / 33554432),((5177461 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15123951 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15596575 : Rat) / 268435456)⟩),
  (node42,⟨((13298489 : Rat) / 67108864),((11329709 : Rat) / 16777216)⟩),
  (node63,⟨((1662311 : Rat) / 4194304),((5664855 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1276657 : Rat) / 8388608)⟩),
  (node65,⟨((-8650753 : Rat) / 16777216),((-11670587 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-4482077 : Rat) / 8388608),((-6774023 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((12584015 : Rat) / 134217728),((9208369 : Rat) / 33554432)⟩),
  (node23,⟨((6292007 : Rat) / 134217728),((2374033 : Rat) / 16777216)⟩),
  (node24,⟨((2359709 : Rat) / 1073741824),((1343735 : Rat) / 67108864)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((1884009 : Rat) / 4194304),((4910335 : Rat) / 8388608)⟩),
  (node27,⟨((15072071 : Rat) / 67108864),((10127567 : Rat) / 33554432)⟩),
  (node28,⟨((13540227 : Rat) / 268435456),((12227013 : Rat) / 134217728)⟩),
  (node29,⟨((14130153 : Rat) / 268435456),((3728621 : Rat) / 33554432)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((14326979 : Rat) / 268435456),((3832807 : Rat) / 33554432)⟩),
  (node34,⟨((15503767 : Rat) / 67108864),((11340533 : Rat) / 33554432)⟩),
  (node35,⟨((9308411 : Rat) / 67108864),((321129 : Rat) / 524288)⟩),
  (node36,⟨((5574415 : Rat) / 8388608),((2739857 : Rat) / 2097152)⟩),
  (node37,⟨((2688367 : Rat) / 33554432),((8093231 : Rat) / 33554432)⟩),
]
private noncomputable def leaf14F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((9308411 : Rat) / 67108864),((321129 : Rat) / 524288)⟩),
  (node40,⟨((7975579 : Rat) / 67108864),((4449695 : Rat) / 8388608)⟩),
  (node25,⟨((2688367 : Rat) / 33554432),((8093231 : Rat) / 33554432)⟩),
  (node41,⟨((10753467 : Rat) / 268435456),((8346145 : Rat) / 67108864)⟩),
  (node42,⟨((10663945 : Rat) / 67108864),((10985927 : Rat) / 16777216)⟩),
  (node43,⟨((6778223 : Rat) / 268435456),((14387441 : Rat) / 33554432)⟩),
  (node44,⟨((9583495 : Rat) / 16777216),((8176789 : Rat) / 8388608)⟩),
  (node45,⟨((10638155 : Rat) / 8388608),((291311 : Rat) / 131072)⟩),
  (node46,⟨((-10255297 : Rat) / 8388608),((-8998187 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf14R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((9308411 : Rat) / 67108864),((321129 : Rat) / 524288)⟩),
  (node40,⟨((7975579 : Rat) / 67108864),((4449695 : Rat) / 8388608)⟩),
  (node25,⟨((2688367 : Rat) / 33554432),((8093231 : Rat) / 33554432)⟩),
  (node41,⟨((10753467 : Rat) / 268435456),((8346145 : Rat) / 67108864)⟩),
  (node42,⟨((10663945 : Rat) / 67108864),((10985927 : Rat) / 16777216)⟩),
  (node63,⟨((1332993 : Rat) / 4194304),((1373241 : Rat) / 1048576)⟩),
  (node64,⟨((6835125 : Rat) / 268435456),((1324887 : Rat) / 4194304)⟩),
  (node65,⟨((-8223557 : Rat) / 16777216),((-12356239 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-8639321 : Rat) / 16777216),((-12872185 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((15182679 : Rat) / 134217728),((4942115 : Rat) / 16777216)⟩),
  (node23,⟨((7591339 : Rat) / 134217728),((10193113 : Rat) / 67108864)⟩),
  (node24,⟨((13739687 : Rat) / 4294967296),((12385793 : Rat) / 536870912)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((7160091 : Rat) / 16777216),((9464799 : Rat) / 16777216)⟩),
  (node27,⟨((14320181 : Rat) / 67108864),((9760575 : Rat) / 33554432)⟩),
  (node28,⟨((12222979 : Rat) / 268435456),((5678465 : Rat) / 67108864)⟩),
  (node29,⟨((3270427 : Rat) / 67108864),((14453379 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((13081707 : Rat) / 268435456),((7278783 : Rat) / 67108864)⟩),
  (node34,⟨((14814675 : Rat) / 67108864),((11050689 : Rat) / 33554432)⟩),
  (node35,⟨((5762605 : Rat) / 33554432),((11543425 : Rat) / 16777216)⟩),
  (node36,⟨((5435243 : Rat) / 8388608),((11053587 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8469697 : Rat) / 67108864)⟩),
]
private noncomputable def leaf15F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((5762605 : Rat) / 33554432),((11543425 : Rat) / 16777216)⟩),
  (node40,⟨((9874963 : Rat) / 67108864),((9996901 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8469697 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1091797 : Rat) / 16777216)⟩),
  (node42,⟨((4937481 : Rat) / 33554432),((11088699 : Rat) / 16777216)⟩),
  (node43,⟨((5812339 : Rat) / 268435456),((14657885 : Rat) / 33554432)⟩),
  (node44,⟨((9448273 : Rat) / 16777216),((8206973 : Rat) / 8388608)⟩),
  (node45,⟨((2622013 : Rat) / 2097152),((9356363 : Rat) / 4194304)⟩),
  (node46,⟨((-10324119 : Rat) / 8388608),((-8397775 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf15R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((5762605 : Rat) / 33554432),((11543425 : Rat) / 16777216)⟩),
  (node40,⟨((9874963 : Rat) / 67108864),((9996901 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8469697 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((1091797 : Rat) / 16777216)⟩),
  (node42,⟨((4937481 : Rat) / 33554432),((11088699 : Rat) / 16777216)⟩),
  (node63,⟨((9874961 : Rat) / 33554432),((2772175 : Rat) / 2097152)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((11195891 : Rat) / 67108864)⟩),
  (node65,⟨((-8650753 : Rat) / 16777216),((-11179269 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node15,⟨((-12229819 : Rat) / 16777216),((-10895765 : Rat) / 16777216)⟩),
  (node16,⟨((14152251 : Rat) / 33554432),((8914977 : Rat) / 16777216)⟩),
  (node17,⟨((15724477 : Rat) / 33554432),((9701091 : Rat) / 16777216)⟩),
  (node18,⟨((11485053 : Rat) / 16777216),((6378819 : Rat) / 8388608)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-10150471 : Rat) / 16777216),((-7881773 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((12373919 : Rat) / 536870912),((13985737 : Rat) / 67108864)⟩),
  (node23,⟨((6186959 : Rat) / 536870912),((1802849 : Rat) / 16777216)⟩),
  (node24,⟨((9126295 : Rat) / 68719476736),((1549847 : Rat) / 134217728)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((14169601 : Rat) / 33554432),((9265191 : Rat) / 16777216)⟩),
  (node27,⟨((27675 : Rat) / 131072),((9554729 : Rat) / 33554432)⟩),
  (node28,⟨((5983637 : Rat) / 134217728),((2720739 : Rat) / 33554432)⟩),
  (node29,⟨((12002923 : Rat) / 268435456),((3108201 : Rat) / 33554432)⟩),
  (node31,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node32,⟨((1574621 : Rat) / 536870912),((7501367 : Rat) / 1073741824)⟩),
  (node33,⟨((12790233 : Rat) / 268435456),((3342619 : Rat) / 33554432)⟩),
  (node34,⟨((7324351 : Rat) / 33554432),((2647637 : Rat) / 8388608)⟩),
  (node35,⟨((4900593 : Rat) / 134217728),((4129621 : Rat) / 8388608)⟩),
  (node36,⟨((11223517 : Rat) / 16777216),((10943071 : Rat) / 8388608)⟩),
  (node37,⟨((11515011 : Rat) / 67108864),((12848457 : Rat) / 33554432)⟩),
]
private noncomputable def leaf16F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((4900593 : Rat) / 134217728),((4129621 : Rat) / 8388608)⟩),
  (node40,⟨((8397795 : Rat) / 268435456),((14305429 : Rat) / 33554432)⟩),
  (node25,⟨((11515011 : Rat) / 67108864),((12848457 : Rat) / 33554432)⟩),
  (node41,⟨((5757505 : Rat) / 67108864),((3312493 : Rat) / 16777216)⟩),
  (node42,⟨((15713907 : Rat) / 134217728),((10465209 : Rat) / 16777216)⟩),
  (node43,⟨((3679497 : Rat) / 268435456),((6527937 : Rat) / 16777216)⟩),
  (node44,⟨((5124639 : Rat) / 8388608),((1034203 : Rat) / 1048576)⟩),
  (node45,⟨((11377207 : Rat) / 8388608),((2358087 : Rat) / 1048576)⟩),
  (node46,⟨((-10476089 : Rat) / 8388608),((-11954395 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf16R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((4900593 : Rat) / 134217728),((4129621 : Rat) / 8388608)⟩),
  (node40,⟨((8397795 : Rat) / 268435456),((14305429 : Rat) / 33554432)⟩),
  (node25,⟨((11515011 : Rat) / 67108864),((12848457 : Rat) / 33554432)⟩),
  (node41,⟨((5757505 : Rat) / 67108864),((3312493 : Rat) / 16777216)⟩),
  (node42,⟨((15713907 : Rat) / 134217728),((10465209 : Rat) / 16777216)⟩),
  (node63,⟨((7856953 : Rat) / 33554432),((5232605 : Rat) / 4194304)⟩),
  (node64,⟨((10785209 : Rat) / 268435456),((16029097 : Rat) / 33554432)⟩),
  (node65,⟨((-7976677 : Rat) / 16777216),((-11969903 : Rat) / 536870912)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-4910335 : Rat) / 8388608),((-1884009 : Rat) / 4194304)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((11463775 : Rat) / 268435456),((15368685 : Rat) / 67108864)⟩),
  (node23,⟨((5731887 : Rat) / 268435456),((15848957 : Rat) / 134217728)⟩),
  (node24,⟨((15666259 : Rat) / 34359738368),((7486029 : Rat) / 536870912)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((6774023 : Rat) / 16777216),((4482077 : Rat) / 8388608)⟩),
  (node27,⟨((13548045 : Rat) / 67108864),((9244285 : Rat) / 33554432)⟩),
  (node28,⟨((10940403 : Rat) / 268435456),((5093623 : Rat) / 67108864)⟩),
  (node29,⟨((11062795 : Rat) / 268435456),((6029377 : Rat) / 67108864)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((11259621 : Rat) / 268435456),((6237749 : Rat) / 67108864)⟩),
  (node34,⟨((6872137 : Rat) / 33554432),((1278745 : Rat) / 4194304)⟩),
  (node35,⟨((9400339 : Rat) / 134217728),((9673171 : Rat) / 16777216)⟩),
  (node36,⟨((11109449 : Rat) / 16777216),((11284219 : Rat) / 8388608)⟩),
  (node37,⟨((11920873 : Rat) / 134217728),((4564649 : Rat) / 16777216)⟩),
]
private noncomputable def leaf17F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((9400339 : Rat) / 134217728),((9673171 : Rat) / 16777216)⟩),
  (node40,⟨((1006793 : Rat) / 16777216),((16754427 : Rat) / 33554432)⟩),
  (node25,⟨((11920873 : Rat) / 134217728),((4564649 : Rat) / 16777216)⟩),
  (node41,⟨((1490109 : Rat) / 33554432),((4707295 : Rat) / 33554432)⟩),
  (node42,⟨((14014779 : Rat) / 134217728),((5365431 : Rat) / 8388608)⟩),
  (node43,⟨((2926797 : Rat) / 268435456),((13727117 : Rat) / 33554432)⟩),
  (node44,⟨((9913657 : Rat) / 16777216),((4148573 : Rat) / 4194304)⟩),
  (node45,⟨((11004651 : Rat) / 8388608),((9459165 : Rat) / 4194304)⟩),
  (node46,⟨((-10529723 : Rat) / 8388608),((-10464171 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf17R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((9400339 : Rat) / 134217728),((9673171 : Rat) / 16777216)⟩),
  (node40,⟨((1006793 : Rat) / 16777216),((16754427 : Rat) / 33554432)⟩),
  (node25,⟨((11920873 : Rat) / 134217728),((4564649 : Rat) / 16777216)⟩),
  (node41,⟨((1490109 : Rat) / 33554432),((4707295 : Rat) / 33554432)⟩),
  (node42,⟨((14014779 : Rat) / 134217728),((5365431 : Rat) / 8388608)⟩),
  (node63,⟨((7007389 : Rat) / 33554432),((10730863 : Rat) / 8388608)⟩),
  (node64,⟨((9958051 : Rat) / 536870912),((364949 : Rat) / 1048576)⟩),
  (node65,⟨((-16679127 : Rat) / 33554432),((-10197695 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-9464799 : Rat) / 16777216),((-7160091 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((8578855 : Rat) / 134217728),((8436233 : Rat) / 33554432)⟩),
  (node23,⟨((4289427 : Rat) / 134217728),((4349933 : Rat) / 33554432)⟩),
  (node24,⟨((4386707 : Rat) / 4294967296),((4511337 : Rat) / 268435456)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((12872185 : Rat) / 33554432),((8639321 : Rat) / 16777216)⟩),
  (node27,⟨((1609023 : Rat) / 8388608),((8909301 : Rat) / 33554432)⟩),
  (node28,⟨((9876079 : Rat) / 268435456),((9462315 : Rat) / 134217728)⟩),
  (node29,⟨((10150247 : Rat) / 268435456),((11717985 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((5075123 : Rat) / 134217728),((2955543 : Rat) / 33554432)⟩),
  (node34,⟨((6524815 : Rat) / 33554432),((9958493 : Rat) / 33554432)⟩),
  (node35,⟨((3613229 : Rat) / 33554432),((5592479 : Rat) / 8388608)⟩),
  (node36,⟨((10842975 : Rat) / 16777216),((11454217 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9615277 : Rat) / 67108864)⟩),
]
private noncomputable def leaf18F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((3613229 : Rat) / 33554432),((5592479 : Rat) / 8388608)⟩),
  (node40,⟨((1547933 : Rat) / 16777216),((2421615 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9615277 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9915755 : Rat) / 134217728)⟩),
  (node42,⟨((12383463 : Rat) / 134217728),((5462965 : Rat) / 8388608)⟩),
  (node43,⟨((9140381 : Rat) / 1073741824),((14230723 : Rat) / 33554432)⟩),
  (node44,⟨((9661853 : Rat) / 16777216),((16634399 : Rat) / 16777216)⟩),
  (node45,⟨((670321 : Rat) / 524288),((9482027 : Rat) / 4194304)⟩),
  (node46,⟨((-10575447 : Rat) / 8388608),((-9346111 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf18R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((3613229 : Rat) / 33554432),((5592479 : Rat) / 8388608)⟩),
  (node40,⟨((1547933 : Rat) / 16777216),((2421615 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9615277 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9915755 : Rat) / 134217728)⟩),
  (node42,⟨((12383463 : Rat) / 134217728),((5462965 : Rat) / 8388608)⟩),
  (node63,⟨((6191731 : Rat) / 33554432),((10925931 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12523635 : Rat) / 67108864)⟩),
  (node65,⟨((-8650753 : Rat) / 16777216),((-10515397 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-10589109 : Rat) / 16777216),((-16439379 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((-13299969 : Rat) / 4294967296),((12634071 : Rat) / 67108864)⟩),
  (node23,⟨((-6857797 : Rat) / 4294967296),((13028887 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((5059001 : Rat) / 536870912)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((11881977 : Rat) / 33554432),((250869 : Rat) / 524288)⟩),
  (node27,⟨((1485247 : Rat) / 8388608),((16557355 : Rat) / 67108864)⟩),
  (node28,⟨((8415063 : Rat) / 268435456),((2042547 : Rat) / 33554432)⟩),
  (node29,⟨((4207531 : Rat) / 134217728),((9434939 : Rat) / 134217728)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((538243 : Rat) / 16777216),((9851683 : Rat) / 134217728)⟩),
  (node34,⟨((375629 : Rat) / 2097152),((1136345 : Rat) / 4194304)⟩),
  (node35,⟨((-4785921 : Rat) / 536870912),((9092603 : Rat) / 16777216)⟩),
  (node36,⟨((10964235 : Rat) / 16777216),((5777525 : Rat) / 4194304)⟩),
  (node37,⟨((13414727 : Rat) / 134217728),((2609697 : Rat) / 8388608)⟩),
]
private noncomputable def leaf19F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-4785921 : Rat) / 536870912),((9092603 : Rat) / 16777216)⟩),
  (node40,⟨((-2072365 : Rat) / 268435456),((15748853 : Rat) / 33554432)⟩),
  (node25,⟨((13414727 : Rat) / 134217728),((2609697 : Rat) / 8388608)⟩),
  (node41,⟨((6707363 : Rat) / 134217728),((10765001 : Rat) / 67108864)⟩),
  (node42,⟨((1417795 : Rat) / 33554432),((5282839 : Rat) / 8388608)⟩),
  (node43,⟨((7668085 : Rat) / 4294967296),((13307757 : Rat) / 33554432)⟩),
  (node44,⟨((10123337 : Rat) / 16777216),((65419 : Rat) / 65536)⟩),
  (node45,⟨((5618703 : Rat) / 4194304),((9546363 : Rat) / 4194304)⟩),
  (node46,⟨((-10704119 : Rat) / 8388608),((-11395191 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf19R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-4785921 : Rat) / 536870912),((9092603 : Rat) / 16777216)⟩),
  (node40,⟨((-2072365 : Rat) / 268435456),((15748853 : Rat) / 33554432)⟩),
  (node25,⟨((13414727 : Rat) / 134217728),((2609697 : Rat) / 8388608)⟩),
  (node41,⟨((6707363 : Rat) / 134217728),((10765001 : Rat) / 67108864)⟩),
  (node42,⟨((1417795 : Rat) / 33554432),((5282839 : Rat) / 8388608)⟩),
  (node63,⟨((11342359 : Rat) / 134217728),((10565679 : Rat) / 8388608)⟩),
  (node64,⟨((9069123 : Rat) / 1073741824),((13147937 : Rat) / 33554432)⟩),
  (node65,⟨((-1063631 : Rat) / 2097152),((-14517115 : Rat) / 134217728)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-637837 : Rat) / 1048576),((-976205 : Rat) / 2097152)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((10616447 : Rat) / 536870912),((14274269 : Rat) / 67108864)⟩),
  (node23,⟨((5308223 : Rat) / 536870912),((14720341 : Rat) / 134217728)⟩),
  (node24,⟨((6717975 : Rat) / 68719476736),((6457819 : Rat) / 536870912)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((5644615 : Rat) / 16777216),((7736905 : Rat) / 16777216)⟩),
  (node27,⟨((11289229 : Rat) / 67108864),((1994671 : Rat) / 8388608)⟩),
  (node28,⟨((15192829 : Rat) / 536870912),((948599 : Rat) / 16777216)⟩),
  (node29,⟨((1861 : Rat) / 65536),((575203 : Rat) / 8388608)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((15245311 : Rat) / 536870912),((9307435 : Rat) / 134217728)⟩),
  (node34,⟨((5654355 : Rat) / 33554432),((8836087 : Rat) / 33554432)⟩),
  (node35,⟨((2519701 : Rat) / 67108864),((10919299 : Rat) / 16777216)⟩),
  (node36,⟨((2679379 : Rat) / 4194304),((11836905 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11095501 : Rat) / 67108864)⟩),
]
private noncomputable def leaf20F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2519701 : Rat) / 67108864),((10919299 : Rat) / 16777216)⟩),
  (node40,⟨((4317831 : Rat) / 134217728),((1182049 : Rat) / 2097152)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11095501 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((2860559 : Rat) / 33554432)⟩),
  (node42,⟨((8635661 : Rat) / 268435456),((10886673 : Rat) / 16777216)⟩),
  (node43,⟨((8889989 : Rat) / 8589934592),((3532161 : Rat) / 8388608)⟩),
  (node44,⟨((9712893 : Rat) / 16777216),((8379927 : Rat) / 8388608)⟩),
  (node45,⟨((10781793 : Rat) / 8388608),((9553539 : Rat) / 4194304)⟩),
  (node46,⟨((-10718471 : Rat) / 8388608),((-9572739 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf20R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((2519701 : Rat) / 67108864),((10919299 : Rat) / 16777216)⟩),
  (node40,⟨((4317831 : Rat) / 134217728),((1182049 : Rat) / 2097152)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11095501 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((2860559 : Rat) / 33554432)⟩),
  (node42,⟨((8635661 : Rat) / 268435456),((10886673 : Rat) / 16777216)⟩),
  (node63,⟨((2158915 : Rat) / 33554432),((5443337 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((14399661 : Rat) / 67108864)⟩),
  (node65,⟨((-8650753 : Rat) / 16777216),((-9577385 : Rat) / 33554432)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5631035 : Rat) / 8388608),((-8818399 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((-11598625 : Rat) / 268435456),((10239233 : Rat) / 67108864)⟩),
  (node23,⟨((-11961083 : Rat) / 536870912),((5279605 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((13291469 : Rat) / 2147483648)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((1261239 : Rat) / 4194304),((14041303 : Rat) / 33554432)⟩),
  (node27,⟨((10089911 : Rat) / 67108864),((14480095 : Rat) / 67108864)⟩),
  (node28,⟨((189629 : Rat) / 8388608),((12497495 : Rat) / 268435456)⟩),
  (node29,⟨((12136255 : Rat) / 536870912),((7079465 : Rat) / 134217728)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((3132477 : Rat) / 134217728),((14992417 : Rat) / 268435456)⟩),
  (node34,⟨((5126121 : Rat) / 33554432),((7929865 : Rat) / 33554432)⟩),
  (node35,⟨((-9786821 : Rat) / 67108864),((4319889 : Rat) / 8388608)⟩),
  (node36,⟨((5336805 : Rat) / 8388608),((11847931 : Rat) / 8388608)⟩),
  (node37,⟨((7689289 : Rat) / 67108864),((12238841 : Rat) / 33554432)⟩),
]
private noncomputable def leaf21F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9786821 : Rat) / 67108864),((4319889 : Rat) / 8388608)⟩),
  (node40,⟨((-4237819 : Rat) / 33554432),((14964537 : Rat) / 33554432)⟩),
  (node25,⟨((7689289 : Rat) / 67108864),((12238841 : Rat) / 33554432)⟩),
  (node41,⟨((15378577 : Rat) / 268435456),((6310653 : Rat) / 33554432)⟩),
  (node42,⟨((-9261989 : Rat) / 134217728),((2659399 : Rat) / 4194304)⟩),
  (node43,⟨((0 : Rat) / 1),((13489539 : Rat) / 33554432)⟩),
  (node44,⟨((10032445 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((21751 : Rat) / 16384),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10991615 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf21R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9786821 : Rat) / 67108864),((4319889 : Rat) / 8388608)⟩),
  (node40,⟨((-4237819 : Rat) / 33554432),((14964537 : Rat) / 33554432)⟩),
  (node25,⟨((7689289 : Rat) / 67108864),((12238841 : Rat) / 33554432)⟩),
  (node41,⟨((15378577 : Rat) / 268435456),((6310653 : Rat) / 33554432)⟩),
  (node42,⟨((-9261989 : Rat) / 134217728),((2659399 : Rat) / 4194304)⟩),
  (node63,⟨((-4630995 : Rat) / 33554432),((10637597 : Rat) / 8388608)⟩),
  (node64,⟨((-3378273 : Rat) / 67108864),((970005 : Rat) / 2097152)⟩),
  (node65,⟨((-9495321 : Rat) / 16777216),((-10057087 : Rat) / 268435456)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-10853967 : Rat) / 16777216),((-16756965 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((-10137953 : Rat) / 536870912),((11998899 : Rat) / 67108864)⟩),
  (node23,⟨((-10454765 : Rat) / 1073741824),((6186933 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((9126221 : Rat) / 1073741824)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((2396641 : Rat) / 8388608),((6766245 : Rat) / 16777216)⟩),
  (node27,⟨((9586563 : Rat) / 67108864),((13955381 : Rat) / 67108864)⟩),
  (node28,⟨((5477797 : Rat) / 268435456),((2902041 : Rat) / 67108864)⟩),
  (node29,⟨((10955593 : Rat) / 536870912),((1736215 : Rat) / 33554432)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((1369449 : Rat) / 67108864),((14098093 : Rat) / 268435456)⟩),
  (node34,⟨((9586561 : Rat) / 67108864),((15379427 : Rat) / 67108864)⟩),
  (node35,⟨((-9148321 : Rat) / 134217728),((1353451 : Rat) / 2097152)⟩),
  (node36,⟨((5228927 : Rat) / 8388608),((6105747 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6544359 : Rat) / 33554432)⟩),
]
private noncomputable def leaf22F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9148321 : Rat) / 134217728),((1353451 : Rat) / 2097152)⟩),
  (node40,⟨((-990335 : Rat) / 16777216),((4688493 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6544359 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((13497741 : Rat) / 134217728)⟩),
  (node42,⟨((-15845361 : Rat) / 268435456),((11064205 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((14593201 : Rat) / 33554432)⟩),
  (node44,⟨((9480615 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10523953 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-8541379 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf22R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9148321 : Rat) / 134217728),((1353451 : Rat) / 2097152)⟩),
  (node40,⟨((-990335 : Rat) / 16777216),((4688493 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6544359 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((13497741 : Rat) / 134217728)⟩),
  (node42,⟨((-15845361 : Rat) / 268435456),((11064205 : Rat) / 16777216)⟩),
  (node63,⟨((-7922681 : Rat) / 67108864),((5532103 : Rat) / 4194304)⟩),
  (node64,⟨((-12361735 : Rat) / 536870912),((8631723 : Rat) / 33554432)⟩),
  (node65,⟨((-9037057 : Rat) / 16777216),((-16290985 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-11404277 : Rat) / 16777216),((-2215285 : Rat) / 4194304)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((-13873937 : Rat) / 268435456),((10068269 : Rat) / 67108864)⟩),
  (node23,⟨((-14307499 : Rat) / 536870912),((10382903 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((1606415 : Rat) / 268435456)⟩),
  (node25,⟨((12511359 : Rat) / 33554432),((16181377 : Rat) / 33554432)⟩),
  (node26,⟨((15561169 : Rat) / 67108864),((11473373 : Rat) / 33554432)⟩),
  (node27,⟨((972573 : Rat) / 8388608),((11831917 : Rat) / 67108864)⟩),
  (node28,⟨((14433261 : Rat) / 1073741824),((16688617 : Rat) / 536870912)⟩),
  (node29,⟨((3608315 : Rat) / 268435456),((9950725 : Rat) / 268435456)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((14433259 : Rat) / 1073741824),((5079549 : Rat) / 134217728)⟩),
  (node34,⟨((7780583 : Rat) / 67108864),((13055321 : Rat) / 67108864)⟩),
  (node35,⟨((-7712791 : Rat) / 33554432),((2798573 : Rat) / 4194304)⟩),
  (node36,⟨((9998721 : Rat) / 16777216),((6378271 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16126787 : Rat) / 67108864)⟩),
]
private noncomputable def leaf23F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-7712791 : Rat) / 33554432),((2798573 : Rat) / 4194304)⟩),
  (node40,⟨((-3339737 : Rat) / 16777216),((9694543 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16126787 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8315375 : Rat) / 67108864)⟩),
  (node42,⟨((-13358949 : Rat) / 67108864),((2943347 : Rat) / 4194304)⟩),
  (node43,⟨((0 : Rat) / 1),((8261959 : Rat) / 16777216)⟩),
  (node44,⟨((1064407 : Rat) / 2097152),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((9452357 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-8509991 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf23R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-7712791 : Rat) / 33554432),((2798573 : Rat) / 4194304)⟩),
  (node40,⟨((-3339737 : Rat) / 16777216),((9694543 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16126787 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8315375 : Rat) / 67108864)⟩),
  (node42,⟨((-13358949 : Rat) / 67108864),((2943347 : Rat) / 4194304)⟩),
  (node63,⟨((-6679475 : Rat) / 16777216),((11773389 : Rat) / 8388608)⟩),
  (node64,⟨((-12841043 : Rat) / 134217728),((1414619 : Rat) / 4194304)⟩),
  (node65,⟨((-10255883 : Rat) / 16777216),((-10920527 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-11404277 : Rat) / 16777216),((-2215285 : Rat) / 4194304)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((-13873937 : Rat) / 268435456),((10068269 : Rat) / 67108864)⟩),
  (node23,⟨((-14307499 : Rat) / 536870912),((10382903 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((1606415 : Rat) / 268435456)⟩),
  (node25,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node26,⟨((-11473373 : Rat) / 33554432),((-15561169 : Rat) / 67108864)⟩),
  (node27,⟨((-11831917 : Rat) / 67108864),((-972573 : Rat) / 8388608)⟩),
  (node28,⟨((14433261 : Rat) / 1073741824),((16688617 : Rat) / 536870912)⟩),
  (node29,⟨((3608315 : Rat) / 268435456),((9950725 : Rat) / 268435456)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((14433259 : Rat) / 1073741824),((5079549 : Rat) / 134217728)⟩),
  (node34,⟨((7780583 : Rat) / 67108864),((13055321 : Rat) / 67108864)⟩),
  (node35,⟨((-7712791 : Rat) / 33554432),((2798573 : Rat) / 4194304)⟩),
  (node36,⟨((-6378271 : Rat) / 4194304),((-9998721 : Rat) / 16777216)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16126787 : Rat) / 67108864)⟩),
]
private noncomputable def leaf24F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-7712791 : Rat) / 33554432),((2798573 : Rat) / 4194304)⟩),
  (node40,⟨((-3339737 : Rat) / 16777216),((9694543 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16126787 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8315375 : Rat) / 67108864)⟩),
  (node42,⟨((-13358949 : Rat) / 67108864),((2943347 : Rat) / 4194304)⟩),
  (node43,⟨((0 : Rat) / 1),((8261959 : Rat) / 16777216)⟩),
  (node44,⟨((1064407 : Rat) / 2097152),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((9452357 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-8509991 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf24R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-7712791 : Rat) / 33554432),((2798573 : Rat) / 4194304)⟩),
  (node40,⟨((-3339737 : Rat) / 16777216),((9694543 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16126787 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8315375 : Rat) / 67108864)⟩),
  (node42,⟨((-13358949 : Rat) / 67108864),((2943347 : Rat) / 4194304)⟩),
  (node63,⟨((-6679475 : Rat) / 16777216),((11773389 : Rat) / 8388608)⟩),
  (node64,⟨((-12841043 : Rat) / 134217728),((1414619 : Rat) / 4194304)⟩),
  (node65,⟨((-10255883 : Rat) / 16777216),((-10920527 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node15,⟨((-12684121 : Rat) / 16777216),((-11363197 : Rat) / 16777216)⟩),
  (node16,⟨((7696285 : Rat) / 16777216),((9589609 : Rat) / 16777216)⟩),
  (node17,⟨((14375213 : Rat) / 33554432),((2270233 : Rat) / 4194304)⟩),
  (node18,⟨((10981257 : Rat) / 16777216),((12343127 : Rat) / 16777216)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5631035 : Rat) / 8388608),((-8818399 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((-11598625 : Rat) / 268435456),((10239233 : Rat) / 67108864)⟩),
  (node23,⟨((-11961083 : Rat) / 536870912),((5279605 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((13291469 : Rat) / 2147483648)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-14041303 : Rat) / 33554432),((-1261239 : Rat) / 4194304)⟩),
  (node27,⟨((-14480095 : Rat) / 67108864),((-10089911 : Rat) / 67108864)⟩),
  (node28,⟨((189629 : Rat) / 8388608),((12497495 : Rat) / 268435456)⟩),
  (node29,⟨((12136255 : Rat) / 536870912),((7079465 : Rat) / 134217728)⟩),
  (node31,⟨((7268791 : Rat) / 268435456),((7478925 : Rat) / 134217728)⟩),
  (node32,⟨((6298461 : Rat) / 8589934592),((6667891 : Rat) / 2147483648)⟩),
  (node33,⟨((3132477 : Rat) / 134217728),((14992417 : Rat) / 268435456)⟩),
  (node34,⟨((5126121 : Rat) / 33554432),((7929865 : Rat) / 33554432)⟩),
  (node35,⟨((-9786821 : Rat) / 67108864),((4319889 : Rat) / 8388608)⟩),
  (node36,⟨((-11847931 : Rat) / 8388608),((-5336805 : Rat) / 8388608)⟩),
  (node37,⟨((7689289 : Rat) / 67108864),((12238841 : Rat) / 33554432)⟩),
]
private noncomputable def leaf25F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9786821 : Rat) / 67108864),((4319889 : Rat) / 8388608)⟩),
  (node40,⟨((-4237819 : Rat) / 33554432),((14964537 : Rat) / 33554432)⟩),
  (node25,⟨((7689289 : Rat) / 67108864),((12238841 : Rat) / 33554432)⟩),
  (node41,⟨((15378577 : Rat) / 268435456),((6310653 : Rat) / 33554432)⟩),
  (node42,⟨((-9261989 : Rat) / 134217728),((2659399 : Rat) / 4194304)⟩),
  (node43,⟨((0 : Rat) / 1),((13489539 : Rat) / 33554432)⟩),
  (node44,⟨((10032445 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((21751 : Rat) / 16384),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10991615 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf25R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9786821 : Rat) / 67108864),((4319889 : Rat) / 8388608)⟩),
  (node40,⟨((-4237819 : Rat) / 33554432),((14964537 : Rat) / 33554432)⟩),
  (node25,⟨((7689289 : Rat) / 67108864),((12238841 : Rat) / 33554432)⟩),
  (node41,⟨((15378577 : Rat) / 268435456),((6310653 : Rat) / 33554432)⟩),
  (node42,⟨((-9261989 : Rat) / 134217728),((2659399 : Rat) / 4194304)⟩),
  (node63,⟨((-4630995 : Rat) / 33554432),((10637597 : Rat) / 8388608)⟩),
  (node64,⟨((-3378273 : Rat) / 67108864),((970005 : Rat) / 2097152)⟩),
  (node65,⟨((-9495321 : Rat) / 16777216),((-10057087 : Rat) / 268435456)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((-7478911 : Rat) / 35184372088832),((14957879 : Rat) / 536870912)⟩),
  (node15,⟨((-1642303 : Rat) / 2097152),((-11830629 : Rat) / 16777216)⟩),
  (node16,⟨((8342491 : Rat) / 16777216),((10288847 : Rat) / 16777216)⟩),
  (node17,⟨((12976737 : Rat) / 33554432),((4217363 : Rat) / 8388608)⟩),
  (node18,⟨((10433443 : Rat) / 16777216),((5947925 : Rat) / 8388608)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-10853967 : Rat) / 16777216),((-16756965 : Rat) / 33554432)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((-10137953 : Rat) / 536870912),((11998899 : Rat) / 67108864)⟩),
  (node23,⟨((-10454765 : Rat) / 1073741824),((6186933 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((9126221 : Rat) / 1073741824)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-6766245 : Rat) / 16777216),((-2396641 : Rat) / 8388608)⟩),
  (node27,⟨((-13955381 : Rat) / 67108864),((-9586563 : Rat) / 67108864)⟩),
  (node28,⟨((5477797 : Rat) / 268435456),((2902041 : Rat) / 67108864)⟩),
  (node29,⟨((10955593 : Rat) / 536870912),((1736215 : Rat) / 33554432)⟩),
  (node31,⟨((0 : Rat) / 1),((14957879 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((6667917 : Rat) / 8589934592)⟩),
  (node33,⟨((1369449 : Rat) / 67108864),((14098093 : Rat) / 268435456)⟩),
  (node34,⟨((9586561 : Rat) / 67108864),((15379427 : Rat) / 67108864)⟩),
  (node35,⟨((-9148321 : Rat) / 134217728),((1353451 : Rat) / 2097152)⟩),
  (node36,⟨((-6105747 : Rat) / 4194304),((-5228927 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6544359 : Rat) / 33554432)⟩),
]
private noncomputable def leaf26F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9148321 : Rat) / 134217728),((1353451 : Rat) / 2097152)⟩),
  (node40,⟨((-990335 : Rat) / 16777216),((4688493 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6544359 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((13497741 : Rat) / 134217728)⟩),
  (node42,⟨((-15845361 : Rat) / 268435456),((11064205 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((14593201 : Rat) / 33554432)⟩),
  (node44,⟨((9480615 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10523953 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-8541379 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf26R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((-9148321 : Rat) / 134217728),((1353451 : Rat) / 2097152)⟩),
  (node40,⟨((-990335 : Rat) / 16777216),((4688493 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6544359 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((13497741 : Rat) / 134217728)⟩),
  (node42,⟨((-15845361 : Rat) / 268435456),((11064205 : Rat) / 16777216)⟩),
  (node63,⟨((-7922681 : Rat) / 67108864),((5532103 : Rat) / 4194304)⟩),
  (node64,⟨((-12361735 : Rat) / 536870912),((8631723 : Rat) / 33554432)⟩),
  (node65,⟨((-9037057 : Rat) / 16777216),((-16290985 : Rat) / 67108864)⟩),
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
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node8,⟨((14374957 : Rat) / 33554432),((14983545 : Rat) / 33554432)⟩),
  (node9,⟨((6158333 : Rat) / 33554432),((6690819 : Rat) / 33554432)⟩),
  (node10,⟨((14546939 : Rat) / 33554432),((15611909 : Rat) / 33554432)⟩),
  (node11,⟨((11046653 : Rat) / 16777216),((357621 : Rat) / 524288)⟩),
  (node12,⟨((768629 : Rat) / 1048576),((13138419 : Rat) / 16777216)⟩),
  (node13,⟨((14537639 : Rat) / 8388608),((14957819 : Rat) / 8388608)⟩),
  (node14,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node15,⟨((-12229819 : Rat) / 16777216),((-10895765 : Rat) / 16777216)⟩),
  (node16,⟨((14152251 : Rat) / 33554432),((8914977 : Rat) / 16777216)⟩),
  (node17,⟨((15724477 : Rat) / 33554432),((9701091 : Rat) / 16777216)⟩),
  (node18,⟨((11485053 : Rat) / 16777216),((6378819 : Rat) / 8388608)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-10150471 : Rat) / 16777216),((-7881773 : Rat) / 16777216)⟩),
  (node21,⟨((2634289 : Rat) / 4194304),((11378207 : Rat) / 16777216)⟩),
  (node22,⟨((12373919 : Rat) / 536870912),((13985737 : Rat) / 67108864)⟩),
  (node23,⟨((6186959 : Rat) / 536870912),((1802849 : Rat) / 16777216)⟩),
  (node24,⟨((9126295 : Rat) / 68719476736),((1549847 : Rat) / 134217728)⟩),
  (node25,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node26,⟨((-9265191 : Rat) / 16777216),((-14169601 : Rat) / 33554432)⟩),
  (node27,⟨((-9554729 : Rat) / 33554432),((-27675 : Rat) / 131072)⟩),
  (node28,⟨((5983637 : Rat) / 134217728),((2720739 : Rat) / 33554432)⟩),
  (node29,⟨((12002923 : Rat) / 268435456),((3108201 : Rat) / 33554432)⟩),
  (node31,⟨((14537609 : Rat) / 268435456),((2804595 : Rat) / 33554432)⟩),
  (node32,⟨((1574621 : Rat) / 536870912),((7501367 : Rat) / 1073741824)⟩),
  (node33,⟨((12790233 : Rat) / 268435456),((3342619 : Rat) / 33554432)⟩),
  (node34,⟨((7324351 : Rat) / 33554432),((2647637 : Rat) / 8388608)⟩),
  (node35,⟨((4900593 : Rat) / 134217728),((4129621 : Rat) / 8388608)⟩),
  (node36,⟨((-10943071 : Rat) / 8388608),((-11223517 : Rat) / 16777216)⟩),
  (node37,⟨((11515011 : Rat) / 67108864),((12848457 : Rat) / 33554432)⟩),
]
private noncomputable def leaf27F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((4900593 : Rat) / 134217728),((4129621 : Rat) / 8388608)⟩),
  (node40,⟨((8397795 : Rat) / 268435456),((14305429 : Rat) / 33554432)⟩),
  (node25,⟨((11515011 : Rat) / 67108864),((12848457 : Rat) / 33554432)⟩),
  (node41,⟨((5757505 : Rat) / 67108864),((3312493 : Rat) / 16777216)⟩),
  (node42,⟨((15713907 : Rat) / 134217728),((10465209 : Rat) / 16777216)⟩),
  (node43,⟨((3679497 : Rat) / 268435456),((6527937 : Rat) / 16777216)⟩),
  (node44,⟨((5124639 : Rat) / 8388608),((1034203 : Rat) / 1048576)⟩),
  (node45,⟨((11377207 : Rat) / 8388608),((2358087 : Rat) / 1048576)⟩),
  (node46,⟨((-10476089 : Rat) / 8388608),((-11954395 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf27R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((1 : Rat) / 2),((33 : Rat) / 64)⟩),
  (node5,⟨((16777215 : Rat) / 67108864),((8921089 : Rat) / 33554432)⟩),
  (node6,⟨((12316671 : Rat) / 16777216),((12582913 : Rat) / 16777216)⟩),
  (node7,⟨((7187479 : Rat) / 8388608),((14529497 : Rat) / 16777216)⟩),
  (node2,⟨((4900593 : Rat) / 134217728),((4129621 : Rat) / 8388608)⟩),
  (node40,⟨((8397795 : Rat) / 268435456),((14305429 : Rat) / 33554432)⟩),
  (node25,⟨((11515011 : Rat) / 67108864),((12848457 : Rat) / 33554432)⟩),
  (node41,⟨((5757505 : Rat) / 67108864),((3312493 : Rat) / 16777216)⟩),
  (node42,⟨((15713907 : Rat) / 134217728),((10465209 : Rat) / 16777216)⟩),
  (node63,⟨((7856953 : Rat) / 33554432),((5232605 : Rat) / 4194304)⟩),
  (node64,⟨((10785209 : Rat) / 268435456),((16029097 : Rat) / 33554432)⟩),
  (node65,⟨((-7976677 : Rat) / 16777216),((-11969903 : Rat) / 536870912)⟩),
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
noncomputable def tableUpper : Rat := installedEntryQ 1 32 32
theorem certificate_accepted : checkRationalAlbedoCertificate params certificate tableUpper = true := by
  decide +kernel
theorem physical_bound (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta) :
    visibleNormalAlbedo mu alpha eta ≤ (tableUpper : ℝ) := by
  apply checkRationalAlbedoCertificate_visible_sound params certificate tableUpper certificate_accepted mu alpha eta hm ha he
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) hm.1
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) ha.1
  · exact le_trans (by norm_num [params,installedAlbedoCellParameters,installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth]) he.1
theorem installed_cell_bound : InstalledVisibleAlbedoCellBound 1 32 32 := by
  exact installedVisibleAlbedoCell_of_certificate 1 32 32 (by decide) (by decide) (by decide) certificate certificate_accepted
end Cell1_32_32
end MtlxSpec.Certified.AlbedoCertificates
