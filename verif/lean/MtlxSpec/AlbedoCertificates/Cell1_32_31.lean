import MtlxSpec.AlbedoCellOracle
namespace MtlxSpec.Certified.AlbedoCertificates
namespace Cell1_32_31
open MtlxSpec.AlbedoTableLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
noncomputable def params : RationalAlbedoParameters := installedAlbedoCellParameters 1 32 31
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-4912411 : Rat) / 16777216),((-12681225 : Rat) / 67108864)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((11750925 : Rat) / 33554432),((8478339 : Rat) / 16777216)⟩),
  (node23,⟨((2937731 : Rat) / 16777216),((1092911 : Rat) / 4194304)⟩),
  (node24,⟨((2057615 : Rat) / 67108864),((9112965 : Rat) / 134217728)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((622693 : Rat) / 1048576),((6248955 : Rat) / 8388608)⟩),
  (node27,⟨((9963087 : Rat) / 33554432),((12888471 : Rat) / 33554432)⟩),
  (node28,⟨((11833083 : Rat) / 134217728),((9901089 : Rat) / 67108864)⟩),
  (node29,⟨((1993539 : Rat) / 16777216),((14457573 : Rat) / 67108864)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((8022585 : Rat) / 67108864),((14662795 : Rat) / 67108864)⟩),
  (node34,⟨((5800789 : Rat) / 16777216),((245069 : Rat) / 524288)⟩),
  (node35,⟨((6284829 : Rat) / 16777216),((6321901 : Rat) / 8388608)⟩),
  (node36,⟨((10657255 : Rat) / 16777216),((9319107 : Rat) / 8388608)⟩),
  (node37,⟨((3856789 : Rat) / 67108864),((10733305 : Rat) / 67108864)⟩),
]
private noncomputable def leaf0F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((6284829 : Rat) / 16777216),((6321901 : Rat) / 8388608)⟩),
  (node40,⟨((10885641 : Rat) / 33554432),((11061565 : Rat) / 16777216)⟩),
  (node25,⟨((3856789 : Rat) / 67108864),((10733305 : Rat) / 67108864)⟩),
  (node41,⟨((467033 : Rat) / 16777216),((5366653 : Rat) / 67108864)⟩),
  (node42,⟨((5909853 : Rat) / 16777216),((12403229 : Rat) / 16777216)⟩),
  (node43,⟨((8327093 : Rat) / 67108864),((9169585 : Rat) / 16777216)⟩),
  (node44,⟨((15215261 : Rat) / 33554432),((3673861 : Rat) / 4194304)⟩),
  (node45,⟨((8444847 : Rat) / 8388608),((8376773 : Rat) / 4194304)⟩),
  (node46,⟨((-16729877 : Rat) / 16777216),((-14397183 : Rat) / 2147483648)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf0R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((6284829 : Rat) / 16777216),((6321901 : Rat) / 8388608)⟩),
  (node40,⟨((10885641 : Rat) / 33554432),((11061565 : Rat) / 16777216)⟩),
  (node25,⟨((3856789 : Rat) / 67108864),((10733305 : Rat) / 67108864)⟩),
  (node41,⟨((467033 : Rat) / 16777216),((5366653 : Rat) / 67108864)⟩),
  (node42,⟨((5909853 : Rat) / 16777216),((12403229 : Rat) / 16777216)⟩),
  (node63,⟨((11819705 : Rat) / 16777216),((6201615 : Rat) / 4194304)⟩),
  (node64,⟨((5434287 : Rat) / 134217728),((7935027 : Rat) / 33554432)⟩),
  (node65,⟨((-15418645 : Rat) / 33554432),((-16635801 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-9489801 : Rat) / 33554432),((-12093081 : Rat) / 67108864)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((6042973 : Rat) / 16777216),((8625375 : Rat) / 16777216)⟩),
  (node23,⟨((12085945 : Rat) / 67108864),((8894919 : Rat) / 33554432)⟩),
  (node24,⟨((8706453 : Rat) / 268435456),((4715895 : Rat) / 67108864)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((9501009 : Rat) / 16777216),((6035869 : Rat) / 8388608)⟩),
  (node27,⟨((593813 : Rat) / 2097152),((12448981 : Rat) / 33554432)⟩),
  (node28,⟨((10760921 : Rat) / 134217728),((4618679 : Rat) / 33554432)⟩),
  (node29,⟨((15114147 : Rat) / 134217728),((6976627 : Rat) / 33554432)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((7557073 : Rat) / 67108864),((875285 : Rat) / 4194304)⟩),
  (node34,⟨((11259957 : Rat) / 33554432),((15328325 : Rat) / 33554432)⟩),
  (node35,⟨((206693 : Rat) / 524288),((13253337 : Rat) / 16777216)⟩),
  (node36,⟨((10399077 : Rat) / 16777216),((9274427 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1382371 : Rat) / 16777216)⟩),
]
private noncomputable def leaf1F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((206693 : Rat) / 524288),((13253337 : Rat) / 16777216)⟩),
  (node40,⟨((11456087 : Rat) / 33554432),((11594823 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1382371 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11058969 : Rat) / 268435456)⟩),
  (node42,⟨((5728043 : Rat) / 16777216),((6143005 : Rat) / 8388608)⟩),
  (node43,⟨((15645253 : Rat) / 134217728),((4498543 : Rat) / 8388608)⟩),
  (node44,⟨((15560259 : Rat) / 33554432),((1852695 : Rat) / 2097152)⟩),
  (node45,⟨((4318165 : Rat) / 4194304),((8448663 : Rat) / 4194304)⟩),
  (node46,⟨((-8508719 : Rat) / 8388608),((-15854207 : Rat) / 536870912)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf1R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((206693 : Rat) / 524288),((13253337 : Rat) / 16777216)⟩),
  (node40,⟨((11456087 : Rat) / 33554432),((11594823 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1382371 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11058969 : Rat) / 268435456)⟩),
  (node42,⟨((5728043 : Rat) / 16777216),((6143005 : Rat) / 8388608)⟩),
  (node63,⟨((11456085 : Rat) / 16777216),((12286011 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((16197039 : Rat) / 134217728)⟩),
  (node65,⟨((-8388609 : Rat) / 16777216),((-12203667 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((10816749 : Rat) / 134217728),((7422157 : Rat) / 67108864)⟩),
  (node15,⟨((-11559283 : Rat) / 16777216),((-638247 : Rat) / 1048576)⟩),
  (node16,⟨((48561 : Rat) / 131072),((15928391 : Rat) / 33554432)⟩),
  (node17,⟨((8813019 : Rat) / 16777216),((10561409 : Rat) / 16777216)⟩),
  (node18,⟨((12159683 : Rat) / 16777216),((13311313 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-6419283 : Rat) / 16777216),((-4533951 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((8737181 : Rat) / 33554432),((14229387 : Rat) / 33554432)⟩),
  (node23,⟨((2184295 : Rat) / 16777216),((1834257 : Rat) / 8388608)⟩),
  (node24,⟨((9100235 : Rat) / 536870912),((12834545 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((10327239 : Rat) / 16777216),((12761249 : Rat) / 16777216)⟩),
  (node27,⟨((5163619 : Rat) / 16777216),((13160039 : Rat) / 33554432)⟩),
  (node28,⟨((6356945 : Rat) / 67108864),((1290341 : Rat) / 8388608)⟩),
  (node29,⟨((3747237 : Rat) / 33554432),((13531365 : Rat) / 67108864)⟩),
  (node31,⟨((10816749 : Rat) / 134217728),((7422157 : Rat) / 67108864)⟩),
  (node32,⟨((13947731 : Rat) / 2147483648),((13134103 : Rat) / 1073741824)⟩),
  (node33,⟨((1982585 : Rat) / 16777216),((14352247 : Rat) / 67108864)⟩),
  (node34,⟨((11534687 : Rat) / 33554432),((15517435 : Rat) / 33554432)⟩),
  (node35,⟨((9446505 : Rat) / 33554432),((5335859 : Rat) / 8388608)⟩),
  (node36,⟨((11165651 : Rat) / 16777216),((1196331 : Rat) / 1048576)⟩),
  (node37,⟨((11694903 : Rat) / 67108864),((5397769 : Rat) / 16777216)⟩),
]
private noncomputable def leaf2F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((9446505 : Rat) / 33554432),((5335859 : Rat) / 8388608)⟩),
  (node40,⟨((511307 : Rat) / 2097152),((4668133 : Rat) / 8388608)⟩),
  (node25,⟨((11694903 : Rat) / 67108864),((5397769 : Rat) / 16777216)⟩),
  (node41,⟨((2832359 : Rat) / 33554432),((10795539 : Rat) / 67108864)⟩),
  (node42,⟨((5506635 : Rat) / 16777216),((752197 : Rat) / 1048576)⟩),
  (node43,⟨((7229573 : Rat) / 67108864),((8633429 : Rat) / 16777216)⟩),
  (node44,⟨((16287573 : Rat) / 33554432),((467807 : Rat) / 524288)⟩),
  (node45,⟨((9040007 : Rat) / 8388608),((8533177 : Rat) / 4194304)⟩),
  (node46,⟨((-8677747 : Rat) / 8388608),((-10422383 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf2R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((9446505 : Rat) / 33554432),((5335859 : Rat) / 8388608)⟩),
  (node40,⟨((511307 : Rat) / 2097152),((4668133 : Rat) / 8388608)⟩),
  (node25,⟨((11694903 : Rat) / 67108864),((5397769 : Rat) / 16777216)⟩),
  (node41,⟨((2832359 : Rat) / 33554432),((10795539 : Rat) / 67108864)⟩),
  (node42,⟨((5506635 : Rat) / 16777216),((752197 : Rat) / 1048576)⟩),
  (node63,⟨((11013269 : Rat) / 16777216),((12035153 : Rat) / 8388608)⟩),
  (node64,⟨((7677025 : Rat) / 67108864),((15488381 : Rat) / 33554432)⟩),
  (node65,⟨((-12938705 : Rat) / 33554432),((-12232751 : Rat) / 536870912)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node15,⟨((-6004991 : Rat) / 8388608),((-2668959 : Rat) / 4194304)⟩),
  (node16,⟨((1698337 : Rat) / 4194304),((8597355 : Rat) / 16777216)⟩),
  (node17,⟨((16359721 : Rat) / 33554432),((9983869 : Rat) / 16777216)⟩),
  (node18,⟨((5857373 : Rat) / 8388608),((12942239 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-12482599 : Rat) / 33554432),((-273003 : Rat) / 1048576)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((2273287 : Rat) / 8388608),((14561193 : Rat) / 33554432)⟩),
  (node23,⟨((9093147 : Rat) / 67108864),((15016231 : Rat) / 67108864)⟩),
  (node24,⟨((4928429 : Rat) / 268435456),((13440085 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((9949353 : Rat) / 16777216),((6203713 : Rat) / 8388608)⟩),
  (node27,⟨((1243669 : Rat) / 4194304),((12795159 : Rat) / 33554432)⟩),
  (node28,⟨((368765 : Rat) / 4194304),((9758241 : Rat) / 67108864)⟩),
  (node29,⟨((14264693 : Rat) / 134217728),((13118263 : Rat) / 67108864)⟩),
  (node31,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node32,⟨((6198985 : Rat) / 2147483648),((7387937 : Rat) / 1073741824)⟩),
  (node33,⟨((14652129 : Rat) / 134217728),((6790005 : Rat) / 33554432)⟩),
  (node34,⟨((11086521 : Rat) / 33554432),((15094197 : Rat) / 33554432)⟩),
  (node35,⟨((10107041 : Rat) / 33554432),((5681011 : Rat) / 8388608)⟩),
  (node36,⟨((11058713 : Rat) / 16777216),((9681449 : Rat) / 8388608)⟩),
  (node37,⟨((8015213 : Rat) / 67108864),((8423959 : Rat) / 33554432)⟩),
]
private noncomputable def leaf3F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((10107041 : Rat) / 33554432),((5681011 : Rat) / 8388608)⟩),
  (node40,⟨((8752953 : Rat) / 33554432),((4970093 : Rat) / 8388608)⟩),
  (node25,⟨((8015213 : Rat) / 67108864),((8423959 : Rat) / 33554432)⟩),
  (node41,⟨((7764737 : Rat) / 134217728),((1052995 : Rat) / 8388608)⟩),
  (node42,⟨((1336767 : Rat) / 4194304),((12046177 : Rat) / 16777216)⟩),
  (node43,⟨((13633315 : Rat) / 134217728),((4324627 : Rat) / 8388608)⟩),
  (node44,⟨((16255923 : Rat) / 33554432),((15073053 : Rat) / 16777216)⟩),
  (node45,⟨((1127805 : Rat) / 1048576),((2148005 : Rat) / 1048576)⟩),
  (node46,⟨((-8795433 : Rat) / 8388608),((-10141311 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf3R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((10107041 : Rat) / 33554432),((5681011 : Rat) / 8388608)⟩),
  (node40,⟨((8752953 : Rat) / 33554432),((4970093 : Rat) / 8388608)⟩),
  (node25,⟨((8015213 : Rat) / 67108864),((8423959 : Rat) / 33554432)⟩),
  (node41,⟨((7764737 : Rat) / 134217728),((1052995 : Rat) / 8388608)⟩),
  (node42,⟨((1336767 : Rat) / 4194304),((12046177 : Rat) / 16777216)⟩),
  (node63,⟨((10694135 : Rat) / 16777216),((6023089 : Rat) / 4194304)⟩),
  (node64,⟨((10218115 : Rat) / 134217728),((756059 : Rat) / 2097152)⟩),
  (node65,⟨((-444459 : Rat) / 1048576),((-16623935 : Rat) / 134217728)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((10816749 : Rat) / 134217728),((7422157 : Rat) / 67108864)⟩),
  (node15,⟨((-11559283 : Rat) / 16777216),((-638247 : Rat) / 1048576)⟩),
  (node16,⟨((48561 : Rat) / 131072),((15928391 : Rat) / 33554432)⟩),
  (node17,⟨((8813019 : Rat) / 16777216),((10561409 : Rat) / 16777216)⟩),
  (node18,⟨((12159683 : Rat) / 16777216),((13311313 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-15142693 : Rat) / 33554432),((-5586343 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((12866109 : Rat) / 67108864),((12124603 : Rat) / 33554432)⟩),
  (node23,⟨((3216527 : Rat) / 33554432),((6251749 : Rat) / 33554432)⟩),
  (node24,⟨((9866757 : Rat) / 1073741824),((1164805 : Rat) / 33554432)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((9764723 : Rat) / 16777216),((6072729 : Rat) / 8388608)⟩),
  (node27,⟨((4882361 : Rat) / 16777216),((12525005 : Rat) / 33554432)⟩),
  (node28,⟨((2841645 : Rat) / 33554432),((2337631 : Rat) / 16777216)⟩),
  (node29,⟨((3149981 : Rat) / 33554432),((11680135 : Rat) / 67108864)⟩),
  (node31,⟨((10816749 : Rat) / 134217728),((7422157 : Rat) / 67108864)⟩),
  (node32,⟨((13947731 : Rat) / 2147483648),((13134103 : Rat) / 1073741824)⟩),
  (node33,⟨((1683957 : Rat) / 16777216),((12501017 : Rat) / 67108864)⟩),
  (node34,⟨((5315271 : Rat) / 16777216),((14482137 : Rat) / 33554432)⟩),
  (node35,⟨((7452541 : Rat) / 33554432),((1233321 : Rat) / 2097152)⟩),
  (node36,⟨((1414025 : Rat) / 2097152),((9883539 : Rat) / 8388608)⟩),
  (node37,⟨((3132737 : Rat) / 16777216),((2928429 : Rat) / 8388608)⟩),
]
private noncomputable def leaf4F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((7452541 : Rat) / 33554432),((1233321 : Rat) / 2097152)⟩),
  (node40,⟨((6454089 : Rat) / 33554432),((134873 : Rat) / 262144)⟩),
  (node25,⟨((3132737 : Rat) / 16777216),((2928429 : Rat) / 8388608)⟩),
  (node41,⟨((12139355 : Rat) / 134217728),((11713717 : Rat) / 67108864)⟩),
  (node42,⟨((9488927 : Rat) / 33554432),((5780151 : Rat) / 8388608)⟩),
  (node43,⟨((2683393 : Rat) / 33554432),((248925 : Rat) / 524288)⟩),
  (node44,⟨((8811615 : Rat) / 16777216),((15435521 : Rat) / 16777216)⟩),
  (node45,⟨((4890665 : Rat) / 4194304),((2199659 : Rat) / 1048576)⟩),
  (node46,⟨((-9208665 : Rat) / 8388608),((-11141775 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf4R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((7452541 : Rat) / 33554432),((1233321 : Rat) / 2097152)⟩),
  (node40,⟨((6454089 : Rat) / 33554432),((134873 : Rat) / 262144)⟩),
  (node25,⟨((3132737 : Rat) / 16777216),((2928429 : Rat) / 8388608)⟩),
  (node41,⟨((12139355 : Rat) / 134217728),((11713717 : Rat) / 67108864)⟩),
  (node42,⟨((9488927 : Rat) / 33554432),((5780151 : Rat) / 8388608)⟩),
  (node63,⟨((4744463 : Rat) / 8388608),((11560303 : Rat) / 8388608)⟩),
  (node64,⟨((885913 : Rat) / 8388608),((4035655 : Rat) / 8388608)⟩),
  (node65,⟨((-13233565 : Rat) / 33554432),((-14119423 : Rat) / 4294967296)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node15,⟨((-6004991 : Rat) / 8388608),((-2668959 : Rat) / 4194304)⟩),
  (node16,⟨((1698337 : Rat) / 4194304),((8597355 : Rat) / 16777216)⟩),
  (node17,⟨((16359721 : Rat) / 33554432),((9983869 : Rat) / 16777216)⟩),
  (node18,⟨((5857373 : Rat) / 8388608),((12942239 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-14722841 : Rat) / 33554432),((-1345483 : Rat) / 4194304)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((13705813 : Rat) / 67108864),((12533425 : Rat) / 33554432)⟩),
  (node23,⟨((3426453 : Rat) / 33554432),((1615637 : Rat) / 8388608)⟩),
  (node24,⟨((11196689 : Rat) / 1073741824),((155585 : Rat) / 4194304)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((9407421 : Rat) / 16777216),((11808709 : Rat) / 16777216)⟩),
  (node27,⟨((2351855 : Rat) / 8388608),((3044433 : Rat) / 8388608)⟩),
  (node28,⟨((659373 : Rat) / 8388608),((276225 : Rat) / 2097152)⟩),
  (node29,⟨((11949553 : Rat) / 134217728),((11328561 : Rat) / 67108864)⟩),
  (node31,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node32,⟨((6198985 : Rat) / 2147483648),((7387937 : Rat) / 1073741824)⟩),
  (node33,⟨((12336989 : Rat) / 134217728),((2947577 : Rat) / 16777216)⟩),
  (node34,⟨((10173011 : Rat) / 33554432),((3516111 : Rat) / 8388608)⟩),
  (node35,⟨((510919 : Rat) / 2097152),((2664491 : Rat) / 4194304)⟩),
  (node36,⟨((701371 : Rat) / 1048576),((2510423 : Rat) / 2097152)⟩),
  (node37,⟨((2150515 : Rat) / 16777216),((9180409 : Rat) / 33554432)⟩),
]
private noncomputable def leaf5F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((510919 : Rat) / 2097152),((2664491 : Rat) / 4194304)⟩),
  (node40,⟨((1769875 : Rat) / 8388608),((4662117 : Rat) / 8388608)⟩),
  (node25,⟨((2150515 : Rat) / 16777216),((9180409 : Rat) / 33554432)⟩),
  (node41,⟨((8333245 : Rat) / 134217728),((4590205 : Rat) / 33554432)⟩),
  (node42,⟨((4581405 : Rat) / 16777216),((11619337 : Rat) / 16777216)⟩),
  (node43,⟨((625529 : Rat) / 8388608),((16094327 : Rat) / 33554432)⟩),
  (node44,⟨((8730051 : Rat) / 16777216),((15526159 : Rat) / 16777216)⟩),
  (node45,⟨((4845395 : Rat) / 4194304),((4425151 : Rat) / 2097152)⟩),
  (node46,⟨((-9311997 : Rat) / 8388608),((-10417455 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf5R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((510919 : Rat) / 2097152),((2664491 : Rat) / 4194304)⟩),
  (node40,⟨((1769875 : Rat) / 8388608),((4662117 : Rat) / 8388608)⟩),
  (node25,⟨((2150515 : Rat) / 16777216),((9180409 : Rat) / 33554432)⟩),
  (node41,⟨((8333245 : Rat) / 134217728),((4590205 : Rat) / 33554432)⟩),
  (node42,⟨((4581405 : Rat) / 16777216),((11619337 : Rat) / 16777216)⟩),
  (node63,⟨((9162809 : Rat) / 16777216),((5809669 : Rat) / 4194304)⟩),
  (node64,⟨((1174495 : Rat) / 16777216),((12716089 : Rat) / 33554432)⟩),
  (node65,⟨((-14428227 : Rat) / 33554432),((-14147355 : Rat) / 134217728)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-6049823 : Rat) / 16777216),((-2094427 : Rat) / 8388608)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((9476101 : Rat) / 33554432),((14919581 : Rat) / 33554432)⟩),
  (node23,⟨((2369025 : Rat) / 16777216),((15385819 : Rat) / 67108864)⟩),
  (node24,⟨((10704573 : Rat) / 536870912),((14109817 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((1192649 : Rat) / 2097152),((12026779 : Rat) / 16777216)⟩),
  (node27,⟨((9541191 : Rat) / 33554432),((12402617 : Rat) / 33554432)⟩),
  (node28,⟨((1356517 : Rat) / 16777216),((1146085 : Rat) / 8388608)⟩),
  (node29,⟨((6764139 : Rat) / 67108864),((12696135 : Rat) / 67108864)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((851571 : Rat) / 8388608),((12901357 : Rat) / 67108864)⟩),
  (node34,⟨((5345463 : Rat) / 16777216),((7356101 : Rat) / 16777216)⟩),
  (node35,⟨((10806169 : Rat) / 33554432),((6036223 : Rat) / 8388608)⟩),
  (node36,⟨((2720099 : Rat) / 4194304),((2432921 : Rat) / 2097152)⟩),
  (node37,⟨((16446615 : Rat) / 268435456),((5823783 : Rat) / 33554432)⟩),
]
private noncomputable def leaf6F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((10806169 : Rat) / 33554432),((6036223 : Rat) / 8388608)⟩),
  (node40,⟨((9358415 : Rat) / 33554432),((2640427 : Rat) / 4194304)⟩),
  (node25,⟨((16446615 : Rat) / 268435456),((5823783 : Rat) / 33554432)⟩),
  (node41,⟨((15932657 : Rat) / 536870912),((11647567 : Rat) / 134217728)⟩),
  (node42,⟨((10354205 : Rat) / 33554432),((12017655 : Rat) / 16777216)⟩),
  (node43,⟨((12780375 : Rat) / 134217728),((1076043 : Rat) / 2097152)⟩),
  (node44,⟨((16337743 : Rat) / 33554432),((7589835 : Rat) / 8388608)⟩),
  (node45,⟨((9067853 : Rat) / 8388608),((8652795 : Rat) / 4194304)⟩),
  (node46,⟨((-8916983 : Rat) / 8388608),((-10867919 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf6R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((10806169 : Rat) / 33554432),((6036223 : Rat) / 8388608)⟩),
  (node40,⟨((9358415 : Rat) / 33554432),((2640427 : Rat) / 4194304)⟩),
  (node25,⟨((16446615 : Rat) / 268435456),((5823783 : Rat) / 33554432)⟩),
  (node41,⟨((15932657 : Rat) / 536870912),((11647567 : Rat) / 134217728)⟩),
  (node42,⟨((10354205 : Rat) / 33554432),((12017655 : Rat) / 16777216)⟩),
  (node63,⟨((2588551 : Rat) / 4194304),((1502207 : Rat) / 1048576)⟩),
  (node64,⟨((5075085 : Rat) / 134217728),((16686493 : Rat) / 67108864)⟩),
  (node65,⟨((-7754223 : Rat) / 16777216),((-7909681 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-5843527 : Rat) / 16777216),((-15978315 : Rat) / 67108864)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((9888693 : Rat) / 33554432),((15308131 : Rat) / 33554432)⟩),
  (node23,⟨((2472173 : Rat) / 16777216),((15786511 : Rat) / 67108864)⟩),
  (node24,⟨((5828513 : Rat) / 268435456),((14854309 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((1137335 : Rat) / 2097152),((363021 : Rat) / 524288)⟩),
  (node27,⟨((9098679 : Rat) / 33554432),((5989847 : Rat) / 16777216)⟩),
  (node28,⟨((4934427 : Rat) / 67108864),((4277023 : Rat) / 33554432)⟩),
  (node29,⟨((12783109 : Rat) / 134217728),((1533453 : Rat) / 8388608)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((3195777 : Rat) / 33554432),((6159465 : Rat) / 33554432)⟩),
  (node34,⟨((10355311 : Rat) / 33554432),((7188139 : Rat) / 16777216)⟩),
  (node35,⟨((5770085 : Rat) / 16777216),((12788305 : Rat) / 16777216)⟩),
  (node36,⟨((2654555 : Rat) / 4194304),((4852243 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6012543 : Rat) / 67108864)⟩),
]
private noncomputable def leaf7F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((5770085 : Rat) / 16777216),((12788305 : Rat) / 16777216)⟩),
  (node40,⟨((9994079 : Rat) / 33554432),((11187985 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6012543 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12025087 : Rat) / 268435456)⟩),
  (node42,⟨((4997039 : Rat) / 16777216),((5969777 : Rat) / 8388608)⟩),
  (node43,⟨((11906813 : Rat) / 134217728),((8496819 : Rat) / 16777216)⟩),
  (node44,⟨((16560793 : Rat) / 33554432),((15288865 : Rat) / 16777216)⟩),
  (node45,⟨((9191651 : Rat) / 8388608),((8715039 : Rat) / 4194304)⟩),
  (node46,⟨((-9041471 : Rat) / 8388608),((-12848687 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf7R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((5770085 : Rat) / 16777216),((12788305 : Rat) / 16777216)⟩),
  (node40,⟨((9994079 : Rat) / 33554432),((11187985 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6012543 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12025087 : Rat) / 268435456)⟩),
  (node42,⟨((4997039 : Rat) / 16777216),((5969777 : Rat) / 8388608)⟩),
  (node63,⟨((9994077 : Rat) / 16777216),((11939555 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8557689 : Rat) / 67108864)⟩),
  (node65,⟨((-8388609 : Rat) / 16777216),((-11974083 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-14271159 : Rat) / 33554432),((-645143 : Rat) / 2097152)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((14609177 : Rat) / 67108864),((12975001 : Rat) / 33554432)⟩),
  (node23,⟨((1826147 : Rat) / 16777216),((13380471 : Rat) / 67108864)⟩),
  (node24,⟨((12721301 : Rat) / 1073741824),((5335719 : Rat) / 134217728)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((9021491 : Rat) / 16777216),((5723215 : Rat) / 8388608)⟩),
  (node27,⟨((4510745 : Rat) / 16777216),((2951033 : Rat) / 8388608)⟩),
  (node28,⟨((9702119 : Rat) / 134217728),((16610329 : Rat) / 134217728)⟩),
  (node29,⟨((11292281 : Rat) / 134217728),((10973025 : Rat) / 67108864)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((11389139 : Rat) / 134217728),((11178247 : Rat) / 67108864)⟩),
  (node34,⟨((4887203 : Rat) / 16777216),((13694521 : Rat) / 33554432)⟩),
  (node35,⟨((559305 : Rat) / 2097152),((11483413 : Rat) / 16777216)⟩),
  (node36,⟨((11052263 : Rat) / 16777216),((10130565 : Rat) / 8388608)⟩),
  (node37,⟨((4417203 : Rat) / 67108864),((12739727 : Rat) / 67108864)⟩),
]
private noncomputable def leaf8F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((559305 : Rat) / 2097152),((11483413 : Rat) / 16777216)⟩),
  (node40,⟨((1937489 : Rat) / 8388608),((5023193 : Rat) / 8388608)⟩),
  (node25,⟨((4417203 : Rat) / 67108864),((12739727 : Rat) / 67108864)⟩),
  (node41,⟨((4279165 : Rat) / 134217728),((796233 : Rat) / 8388608)⟩),
  (node42,⟨((4409873 : Rat) / 16777216),((11638853 : Rat) / 16777216)⟩),
  (node43,⟨((4636521 : Rat) / 67108864),((16148437 : Rat) / 33554432)⟩),
  (node44,⟨((8702997 : Rat) / 16777216),((15618087 : Rat) / 16777216)⟩),
  (node45,⟨((4830379 : Rat) / 4194304),((8902703 : Rat) / 4194304)⟩),
  (node46,⟨((-9416799 : Rat) / 8388608),((-10177199 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf8R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((559305 : Rat) / 2097152),((11483413 : Rat) / 16777216)⟩),
  (node40,⟨((1937489 : Rat) / 8388608),((5023193 : Rat) / 8388608)⟩),
  (node25,⟨((4417203 : Rat) / 67108864),((12739727 : Rat) / 67108864)⟩),
  (node41,⟨((4279165 : Rat) / 134217728),((796233 : Rat) / 8388608)⟩),
  (node42,⟨((4409873 : Rat) / 16777216),((11638853 : Rat) / 16777216)⟩),
  (node63,⟨((8819745 : Rat) / 16777216),((5819427 : Rat) / 4194304)⟩),
  (node64,⟨((4644227 : Rat) / 134217728),((8837929 : Rat) / 33554432)⟩),
  (node65,⟨((-488005 : Rat) / 1048576),((-14829997 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-13784521 : Rat) / 33554432),((-4921775 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((15582453 : Rat) / 67108864),((13453739 : Rat) / 33554432)⟩),
  (node23,⟨((3895613 : Rat) / 33554432),((13874169 : Rat) / 67108864)⟩),
  (node24,⟨((7236385 : Rat) / 536870912),((2868363 : Rat) / 67108864)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((8603083 : Rat) / 16777216),((11056113 : Rat) / 16777216)⟩),
  (node27,⟨((4301541 : Rat) / 16777216),((5700809 : Rat) / 16777216)⟩),
  (node28,⟨((8823039 : Rat) / 134217728),((7748419 : Rat) / 67108864)⟩),
  (node29,⟨((5316067 : Rat) / 67108864),((10616783 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((10632133 : Rat) / 134217728),((10668089 : Rat) / 67108864)⟩),
  (node34,⟨((9443981 : Rat) / 33554432),((13378373 : Rat) / 33554432)⟩),
  (node35,⟨((76333 : Rat) / 262144),((12323721 : Rat) / 16777216)⟩),
  (node36,⟨((84287 : Rat) / 131072),((10127479 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13185489 : Rat) / 134217728)⟩),
]
private noncomputable def leaf9F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((76333 : Rat) / 262144),((12323721 : Rat) / 16777216)⟩),
  (node40,⟨((8461607 : Rat) / 33554432),((10781539 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13185489 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6592745 : Rat) / 134217728)⟩),
  (node42,⟨((4230803 : Rat) / 16777216),((11605633 : Rat) / 16777216)⟩),
  (node43,⟨((4267619 : Rat) / 67108864),((8028193 : Rat) / 16777216)⟩),
  (node44,⟨((4374511 : Rat) / 8388608),((1963789 : Rat) / 2097152)⟩),
  (node45,⟨((1213981 : Rat) / 1048576),((4477637 : Rat) / 2097152)⟩),
  (node46,⟨((-9521941 : Rat) / 8388608),((-10585919 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf9R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((76333 : Rat) / 262144),((12323721 : Rat) / 16777216)⟩),
  (node40,⟨((8461607 : Rat) / 33554432),((10781539 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13185489 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6592745 : Rat) / 134217728)⟩),
  (node42,⟨((4230803 : Rat) / 16777216),((11605633 : Rat) / 16777216)⟩),
  (node63,⟨((8461605 : Rat) / 16777216),((5802817 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9121059 : Rat) / 67108864)⟩),
  (node65,⟨((-8388609 : Rat) / 16777216),((-11692397 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node15,⟨((-6004991 : Rat) / 8388608),((-2668959 : Rat) / 4194304)⟩),
  (node16,⟨((1698337 : Rat) / 4194304),((8597355 : Rat) / 16777216)⟩),
  (node17,⟨((16359721 : Rat) / 33554432),((9983869 : Rat) / 16777216)⟩),
  (node18,⟨((5857373 : Rat) / 8388608),((12942239 : Rat) / 16777216)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-8417463 : Rat) / 16777216),((-12675629 : Rat) / 33554432)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((9481643 : Rat) / 67108864),((2655415 : Rat) / 8388608)⟩),
  (node23,⟨((4740821 : Rat) / 67108864),((2738397 : Rat) / 16777216)⟩),
  (node24,⟨((10717097 : Rat) / 2147483648),((7151431 : Rat) / 268435456)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((548045 : Rat) / 1048576),((2775771 : Rat) / 4194304)⟩),
  (node27,⟨((8768719 : Rat) / 33554432),((1431257 : Rat) / 4194304)⟩),
  (node28,⟨((9166053 : Rat) / 134217728),((7814395 : Rat) / 67108864)⟩),
  (node29,⟨((9835871 : Rat) / 134217728),((4801127 : Rat) / 33554432)⟩),
  (node31,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node32,⟨((6198985 : Rat) / 2147483648),((7387937 : Rat) / 1073741824)⟩),
  (node33,⟨((10223307 : Rat) / 134217728),((10064001 : Rat) / 67108864)⟩),
  (node34,⟨((1157579 : Rat) / 4194304),((12994073 : Rat) / 33554432)⟩),
  (node35,⟨((12242161 : Rat) / 67108864),((9922149 : Rat) / 16777216)⟩),
  (node36,⟨((11321675 : Rat) / 16777216),((2592967 : Rat) / 2097152)⟩),
  (node37,⟨((9310645 : Rat) / 67108864),((2521221 : Rat) / 8388608)⟩),
]
private noncomputable def leaf10F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((12242161 : Rat) / 67108864),((9922149 : Rat) / 16777216)⟩),
  (node40,⟨((10602021 : Rat) / 67108864),((4340249 : Rat) / 8388608)⟩),
  (node25,⟨((9310645 : Rat) / 67108864),((2521221 : Rat) / 8388608)⟩),
  (node41,⟨((4509843 : Rat) / 67108864),((10084885 : Rat) / 67108864)⟩),
  (node42,⟨((15111863 : Rat) / 67108864),((1400215 : Rat) / 2097152)⟩),
  (node43,⟨((13611817 : Rat) / 268435456),((116861 : Rat) / 262144)⟩),
  (node44,⟨((9298111 : Rat) / 16777216),((7963239 : Rat) / 8388608)⟩),
  (node45,⟨((10321365 : Rat) / 8388608),((4539247 : Rat) / 2097152)⟩),
  (node46,⟨((-9768381 : Rat) / 8388608),((-15462055 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf10R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((12242161 : Rat) / 67108864),((9922149 : Rat) / 16777216)⟩),
  (node40,⟨((10602021 : Rat) / 67108864),((4340249 : Rat) / 8388608)⟩),
  (node25,⟨((9310645 : Rat) / 67108864),((2521221 : Rat) / 8388608)⟩),
  (node41,⟨((4509843 : Rat) / 67108864),((10084885 : Rat) / 67108864)⟩),
  (node42,⟨((15111863 : Rat) / 67108864),((1400215 : Rat) / 2097152)⟩),
  (node63,⟨((7555931 : Rat) / 16777216),((11201721 : Rat) / 8388608)⟩),
  (node64,⟨((16772887 : Rat) / 268435456),((13466843 : Rat) / 33554432)⟩),
  (node65,⟨((-7340303 : Rat) / 16777216),((-11144339 : Rat) / 134217728)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node15,⟨((-6004991 : Rat) / 8388608),((-2668959 : Rat) / 4194304)⟩),
  (node16,⟨((1698337 : Rat) / 4194304),((8597355 : Rat) / 16777216)⟩),
  (node17,⟨((16359721 : Rat) / 33554432),((9983869 : Rat) / 16777216)⟩),
  (node18,⟨((5857373 : Rat) / 8388608),((12942239 : Rat) / 16777216)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-9399257 : Rat) / 16777216),((-14452983 : Rat) / 33554432)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((11108935 : Rat) / 134217728),((4422153 : Rat) / 16777216)⟩),
  (node23,⟨((5554467 : Rat) / 134217728),((2280173 : Rat) / 16777216)⟩),
  (node24,⟨((3677857 : Rat) / 2147483648),((9916667 : Rat) / 536870912)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((8039403 : Rat) / 16777216),((10297347 : Rat) / 16777216)⟩),
  (node27,⟨((16078805 : Rat) / 67108864),((2654785 : Rat) / 8388608)⟩),
  (node28,⟨((15409467 : Rat) / 268435456),((3360693 : Rat) / 33554432)⟩),
  (node29,⟨((7934599 : Rat) / 134217728),((3980485 : Rat) / 33554432)⟩),
  (node31,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node32,⟨((6198985 : Rat) / 2147483648),((7387937 : Rat) / 1073741824)⟩),
  (node33,⟨((8322035 : Rat) / 134217728),((8422717 : Rat) / 67108864)⟩),
  (node34,⟨((16710509 : Rat) / 67108864),((5943689 : Rat) / 16777216)⟩),
  (node35,⟨((15678559 : Rat) / 134217728),((572319 : Rat) / 1048576)⟩),
  (node36,⟨((11346385 : Rat) / 16777216),((10661533 : Rat) / 8388608)⟩),
  (node37,⟨((5088725 : Rat) / 33554432),((11177685 : Rat) / 33554432)⟩),
]
private noncomputable def leaf11F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((15678559 : Rat) / 134217728),((572319 : Rat) / 1048576)⟩),
  (node40,⟨((3394507 : Rat) / 33554432),((4005595 : Rat) / 8388608)⟩),
  (node25,⟨((5088725 : Rat) / 33554432),((11177685 : Rat) / 33554432)⟩),
  (node41,⟨((2464851 : Rat) / 33554432),((5588843 : Rat) / 33554432)⟩),
  (node42,⟨((11718715 : Rat) / 67108864),((10805613 : Rat) / 16777216)⟩),
  (node43,⟨((8185403 : Rat) / 268435456),((13919029 : Rat) / 33554432)⟩),
  (node44,⟨((9817701 : Rat) / 16777216),((16265629 : Rat) / 16777216)⟩),
  (node45,⟨((10898135 : Rat) / 8388608),((9271819 : Rat) / 4194304)⟩),
  (node46,⟨((-10155031 : Rat) / 8388608),((-10038107 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf11R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((15678559 : Rat) / 134217728),((572319 : Rat) / 1048576)⟩),
  (node40,⟨((3394507 : Rat) / 33554432),((4005595 : Rat) / 8388608)⟩),
  (node25,⟨((5088725 : Rat) / 33554432),((11177685 : Rat) / 33554432)⟩),
  (node41,⟨((2464851 : Rat) / 33554432),((5588843 : Rat) / 33554432)⟩),
  (node42,⟨((11718715 : Rat) / 67108864),((10805613 : Rat) / 16777216)⟩),
  (node63,⟨((5859357 : Rat) / 16777216),((5402807 : Rat) / 4194304)⟩),
  (node64,⟨((14217689 : Rat) / 268435456),((3599577 : Rat) / 8388608)⟩),
  (node65,⟨((-7500003 : Rat) / 16777216),((-14836959 : Rat) / 268435456)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-16318447 : Rat) / 33554432),((-12155625 : Rat) / 33554432)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((10514601 : Rat) / 67108864),((348177 : Rat) / 1048576)⟩),
  (node23,⟨((1314325 : Rat) / 16777216),((5744921 : Rat) / 33554432)⟩),
  (node24,⟨((6589699 : Rat) / 1073741824),((15737591 : Rat) / 536870912)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((8408993 : Rat) / 16777216),((10762453 : Rat) / 16777216)⟩),
  (node27,⟨((262781 : Rat) / 1048576),((11098781 : Rat) / 33554432)⟩),
  (node28,⟨((8429425 : Rat) / 134217728),((1835569 : Rat) / 16777216)⟩),
  (node29,⟨((578321 : Rat) / 8388608),((2327369 : Rat) / 16777216)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((4674997 : Rat) / 67108864),((4757349 : Rat) / 33554432)⟩),
  (node34,⟨((1107033 : Rat) / 4194304),((12634483 : Rat) / 33554432)⟩),
  (node35,⟨((13635 : Rat) / 65536),((10883121 : Rat) / 16777216)⟩),
  (node36,⟨((11166223 : Rat) / 16777216),((5256355 : Rat) / 4194304)⟩),
  (node37,⟨((9575617 : Rat) / 134217728),((14060473 : Rat) / 67108864)⟩),
]
private noncomputable def leaf12F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((13635 : Rat) / 65536),((10883121 : Rat) / 16777216)⟩),
  (node40,⟨((3022913 : Rat) / 16777216),((9521215 : Rat) / 16777216)⟩),
  (node25,⟨((9575617 : Rat) / 134217728),((14060473 : Rat) / 67108864)⟩),
  (node41,⟨((4638189 : Rat) / 134217728),((7030237 : Rat) / 67108864)⟩),
  (node42,⟨((14410745 : Rat) / 67108864),((11278775 : Rat) / 16777216)⟩),
  (node43,⟨((6189035 : Rat) / 134217728),((7582353 : Rat) / 16777216)⟩),
  (node44,⟨((4597431 : Rat) / 8388608),((4000897 : Rat) / 4194304)⟩),
  (node45,⟨((10206753 : Rat) / 8388608),((9122449 : Rat) / 4194304)⟩),
  (node46,⟨((-9856291 : Rat) / 8388608),((-14545159 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf12R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((13635 : Rat) / 65536),((10883121 : Rat) / 16777216)⟩),
  (node40,⟨((3022913 : Rat) / 16777216),((9521215 : Rat) / 16777216)⟩),
  (node25,⟨((9575617 : Rat) / 134217728),((14060473 : Rat) / 67108864)⟩),
  (node41,⟨((4638189 : Rat) / 134217728),((7030237 : Rat) / 67108864)⟩),
  (node42,⟨((14410745 : Rat) / 67108864),((11278775 : Rat) / 16777216)⟩),
  (node63,⟨((1801343 : Rat) / 4194304),((1409847 : Rat) / 1048576)⟩),
  (node64,⟨((16449899 : Rat) / 536870912),((9452399 : Rat) / 33554432)⟩),
  (node65,⟨((-7874549 : Rat) / 16777216),((-13601057 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-15761997 : Rat) / 33554432),((-11591859 : Rat) / 33554432)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((11627501 : Rat) / 67108864),((5852715 : Rat) / 16777216)⟩),
  (node23,⟨((2906875 : Rat) / 33554432),((6035613 : Rat) / 33554432)⟩),
  (node24,⟨((16116947 : Rat) / 2147483648),((4342631 : Rat) / 134217728)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((501187 : Rat) / 1048576),((10395459 : Rat) / 16777216)⟩),
  (node27,⟨((16037983 : Rat) / 67108864),((5360159 : Rat) / 16777216)⟩),
  (node28,⟨((15331321 : Rat) / 268435456),((13700155 : Rat) / 134217728)⟩),
  (node29,⟨((8672969 : Rat) / 134217728),((4510697 : Rat) / 33554432)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((1084121 : Rat) / 16777216),((2268175 : Rat) / 16777216)⟩),
  (node34,⟨((4264801 : Rat) / 16777216),((12337531 : Rat) / 33554432)⟩),
  (node35,⟨((3952919 : Rat) / 16777216),((11871691 : Rat) / 16777216)⟩),
  (node36,⟨((10904639 : Rat) / 16777216),((10543113 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14598981 : Rat) / 134217728)⟩),
]
private noncomputable def leaf13F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((3952919 : Rat) / 16777216),((11871691 : Rat) / 16777216)⟩),
  (node40,⟨((13693311 : Rat) / 67108864),((2596519 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14598981 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((7299491 : Rat) / 134217728)⟩),
  (node42,⟨((6846655 : Rat) / 33554432),((11298513 : Rat) / 16777216)⟩),
  (node43,⟨((698517 : Rat) / 16777216),((15217829 : Rat) / 33554432)⟩),
  (node44,⟨((9168301 : Rat) / 16777216),((4019675 : Rat) / 4194304)⟩),
  (node45,⟨((10177269 : Rat) / 8388608),((572829 : Rat) / 262144)⟩),
  (node46,⟨((-9941921 : Rat) / 8388608),((-14309287 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf13R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((3952919 : Rat) / 16777216),((11871691 : Rat) / 16777216)⟩),
  (node40,⟨((13693311 : Rat) / 67108864),((2596519 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14598981 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((7299491 : Rat) / 134217728)⟩),
  (node42,⟨((6846655 : Rat) / 33554432),((11298513 : Rat) / 16777216)⟩),
  (node63,⟨((13693309 : Rat) / 33554432),((5649257 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((2457899 : Rat) / 16777216)⟩),
  (node65,⟨((-8388609 : Rat) / 16777216),((-11337129 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-9110897 : Rat) / 16777216),((-13860065 : Rat) / 33554432)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((13415815 : Rat) / 134217728),((1179653 : Rat) / 4194304)⟩),
  (node23,⟨((6707907 : Rat) / 134217728),((4866069 : Rat) / 33554432)⟩),
  (node24,⟨((10727885 : Rat) / 4294967296),((5645425 : Rat) / 268435456)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((7709595 : Rat) / 16777216),((9981435 : Rat) / 16777216)⟩),
  (node27,⟨((15419189 : Rat) / 67108864),((2573339 : Rat) / 8388608)⟩),
  (node28,⟨((7085543 : Rat) / 134217728),((3157651 : Rat) / 33554432)⟩),
  (node29,⟨((7420789 : Rat) / 134217728),((15453317 : Rat) / 134217728)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((15035295 : Rat) / 268435456),((15863759 : Rat) / 134217728)⟩),
  (node34,⟨((1985299 : Rat) / 8388608),((11535809 : Rat) / 33554432)⟩),
  (node35,⟨((2438927 : Rat) / 16777216),((5140227 : Rat) / 8388608)⟩),
  (node36,⟨((5606261 : Rat) / 8388608),((2718323 : Rat) / 2097152)⟩),
  (node37,⟨((5243801 : Rat) / 67108864),((15680669 : Rat) / 67108864)⟩),
]
private noncomputable def leaf14F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((2438927 : Rat) / 16777216),((5140227 : Rat) / 8388608)⟩),
  (node40,⟨((8448689 : Rat) / 67108864),((8993965 : Rat) / 16777216)⟩),
  (node25,⟨((5243801 : Rat) / 67108864),((15680669 : Rat) / 67108864)⟩),
  (node41,⟨((10159863 : Rat) / 268435456),((7840335 : Rat) / 67108864)⟩),
  (node42,⟨((5494327 : Rat) / 33554432),((5477025 : Rat) / 8388608)⟩),
  (node43,⟨((7197291 : Rat) / 268435456),((3576017 : Rat) / 8388608)⟩),
  (node44,⟨((9625181 : Rat) / 16777216),((8163693 : Rat) / 8388608)⟩),
  (node45,⟨((10684429 : Rat) / 8388608),((4653511 : Rat) / 2097152)⟩),
  (node46,⟨((-10225437 : Rat) / 8388608),((-9183283 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf14R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((2438927 : Rat) / 16777216),((5140227 : Rat) / 8388608)⟩),
  (node40,⟨((8448689 : Rat) / 67108864),((8993965 : Rat) / 16777216)⟩),
  (node25,⟨((5243801 : Rat) / 67108864),((15680669 : Rat) / 67108864)⟩),
  (node41,⟨((10159863 : Rat) / 268435456),((7840335 : Rat) / 67108864)⟩),
  (node42,⟨((5494327 : Rat) / 33554432),((5477025 : Rat) / 8388608)⟩),
  (node63,⟨((10988653 : Rat) / 33554432),((10954051 : Rat) / 8388608)⟩),
  (node64,⟨((3434557 : Rat) / 134217728),((10238103 : Rat) / 33554432)⟩),
  (node65,⟨((-7959289 : Rat) / 16777216),((-12029649 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-8800221 : Rat) / 16777216),((-413039 : Rat) / 1048576)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((15901223 : Rat) / 134217728),((10080041 : Rat) / 33554432)⟩),
  (node23,⟨((7950611 : Rat) / 134217728),((10395043 : Rat) / 67108864)⟩),
  (node24,⟨((7535483 : Rat) / 2147483648),((6440695 : Rat) / 268435456)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((7352031 : Rat) / 16777216),((9641073 : Rat) / 16777216)⟩),
  (node27,⟨((14704061 : Rat) / 67108864),((4971179 : Rat) / 16777216)⟩),
  (node28,⟨((3221771 : Rat) / 67108864),((11783897 : Rat) / 134217728)⟩),
  (node29,⟨((6914509 : Rat) / 134217728),((15004245 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((13829017 : Rat) / 268435456),((15106857 : Rat) / 134217728)⟩),
  (node34,⟨((951997 : Rat) / 4194304),((11257243 : Rat) / 33554432)⟩),
  (node35,⟨((2962295 : Rat) / 16777216),((11449611 : Rat) / 16777216)⟩),
  (node36,⟨((5478543 : Rat) / 8388608),((10951001 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8175151 : Rat) / 67108864)⟩),
]
private noncomputable def leaf15F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((2962295 : Rat) / 16777216),((11449611 : Rat) / 16777216)⟩),
  (node40,⟨((10261689 : Rat) / 67108864),((5008407 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8175151 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16350303 : Rat) / 268435456)⟩),
  (node42,⟨((1282711 : Rat) / 8388608),((11038709 : Rat) / 16777216)⟩),
  (node43,⟨((3138251 : Rat) / 134217728),((7263011 : Rat) / 16777216)⟩),
  (node44,⟨((2378551 : Rat) / 4194304),((2048117 : Rat) / 2097152)⟩),
  (node45,⟨((10561239 : Rat) / 8388608),((9339827 : Rat) / 4194304)⟩),
  (node46,⟨((-10291047 : Rat) / 8388608),((-8690523 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf15R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((2962295 : Rat) / 16777216),((11449611 : Rat) / 16777216)⟩),
  (node40,⟨((10261689 : Rat) / 67108864),((5008407 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8175151 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((16350303 : Rat) / 268435456)⟩),
  (node42,⟨((1282711 : Rat) / 8388608),((11038709 : Rat) / 16777216)⟩),
  (node63,⟨((10261687 : Rat) / 33554432),((5519355 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((10757819 : Rat) / 67108864)⟩),
  (node65,⟨((-8388609 : Rat) / 16777216),((-10874017 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node15,⟨((-6004991 : Rat) / 8388608),((-2668959 : Rat) / 4194304)⟩),
  (node16,⟨((1698337 : Rat) / 4194304),((8597355 : Rat) / 16777216)⟩),
  (node17,⟨((16359721 : Rat) / 33554432),((9983869 : Rat) / 16777216)⟩),
  (node18,⟨((5857373 : Rat) / 8388608),((12942239 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-10297347 : Rat) / 16777216),((-8039403 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((15696863 : Rat) / 536870912),((14436965 : Rat) / 67108864)⟩),
  (node23,⟨((7848431 : Rat) / 536870912),((14888121 : Rat) / 134217728)⟩),
  (node24,⟨((14686075 : Rat) / 68719476736),((13211737 : Rat) / 1073741824)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((14452983 : Rat) / 33554432),((9399257 : Rat) / 16777216)⟩),
  (node27,⟨((7226491 : Rat) / 33554432),((9692985 : Rat) / 33554432)⟩),
  (node28,⟨((12450735 : Rat) / 268435456),((5600093 : Rat) / 67108864)⟩),
  (node29,⟨((12508101 : Rat) / 268435456),((6425827 : Rat) / 67108864)⟩),
  (node31,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node32,⟨((6198985 : Rat) / 2147483648),((7387937 : Rat) / 1073741824)⟩),
  (node33,⟨((13282973 : Rat) / 268435456),((13775147 : Rat) / 134217728)⟩),
  (node34,⟨((3732051 : Rat) / 16777216),((2687405 : Rat) / 8388608)⟩),
  (node35,⟨((3062313 : Rat) / 67108864),((4183043 : Rat) / 8388608)⟩),
  (node36,⟨((11278573 : Rat) / 16777216),((2723391 : Rat) / 2097152)⟩),
  (node37,⟨((11254649 : Rat) / 67108864),((782013 : Rat) / 2097152)⟩),
]
private noncomputable def leaf16F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((3062313 : Rat) / 67108864),((4183043 : Rat) / 8388608)⟩),
  (node40,⟨((10608161 : Rat) / 268435456),((14638319 : Rat) / 33554432)⟩),
  (node25,⟨((11254649 : Rat) / 67108864),((782013 : Rat) / 2097152)⟩),
  (node41,⟨((2725735 : Rat) / 33554432),((12512209 : Rat) / 67108864)⟩),
  (node42,⟨((16207019 : Rat) / 134217728),((10447213 : Rat) / 16777216)⟩),
  (node43,⟨((1957025 : Rat) / 134217728),((13011011 : Rat) / 33554432)⟩),
  (node44,⟨((10271709 : Rat) / 16777216),((16532589 : Rat) / 16777216)⟩),
  (node45,⟨((11402107 : Rat) / 8388608),((1177999 : Rat) / 524288)⟩),
  (node46,⟨((-10459377 : Rat) / 8388608),((-12053995 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf16R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((3062313 : Rat) / 67108864),((4183043 : Rat) / 8388608)⟩),
  (node40,⟨((10608161 : Rat) / 268435456),((14638319 : Rat) / 33554432)⟩),
  (node25,⟨((11254649 : Rat) / 67108864),((782013 : Rat) / 2097152)⟩),
  (node41,⟨((2725735 : Rat) / 33554432),((12512209 : Rat) / 67108864)⟩),
  (node42,⟨((16207019 : Rat) / 134217728),((10447213 : Rat) / 16777216)⟩),
  (node63,⟨((8103509 : Rat) / 33554432),((5223607 : Rat) / 4194304)⟩),
  (node64,⟨((5436071 : Rat) / 134217728),((15582767 : Rat) / 33554432)⟩),
  (node65,⟨((-15418199 : Rat) / 33554432),((-10722575 : Rat) / 536870912)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-9981435 : Rat) / 16777216),((-7709595 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((12903023 : Rat) / 268435456),((15756197 : Rat) / 67108864)⟩),
  (node23,⟨((6451511 : Rat) / 268435456),((16248579 : Rat) / 134217728)⟩),
  (node24,⟨((77527 : Rat) / 134217728),((1967075 : Rat) / 134217728)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((13860065 : Rat) / 33554432),((9110897 : Rat) / 16777216)⟩),
  (node27,⟨((433127 : Rat) / 2097152),((4697807 : Rat) / 16777216)⟩),
  (node28,⟨((11450133 : Rat) / 268435456),((10523507 : Rat) / 134217728)⟩),
  (node29,⟨((5802593 : Rat) / 134217728),((12490583 : Rat) / 134217728)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((11798903 : Rat) / 268435456),((12901025 : Rat) / 134217728)⟩),
  (node34,⟨((14069567 : Rat) / 67108864),((2600741 : Rat) / 8388608)⟩),
  (node35,⟨((10404571 : Rat) / 134217728),((2421947 : Rat) / 4194304)⟩),
  (node36,⟨((5588149 : Rat) / 8388608),((175059 : Rat) / 131072)⟩),
  (node37,⟨((11629663 : Rat) / 134217728),((2212635 : Rat) / 8388608)⟩),
]
private noncomputable def leaf17F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((10404571 : Rat) / 134217728),((2421947 : Rat) / 4194304)⟩),
  (node40,⟨((9010621 : Rat) / 134217728),((8475465 : Rat) / 16777216)⟩),
  (node25,⟨((11629663 : Rat) / 134217728),((2212635 : Rat) / 8388608)⟩),
  (node41,⟨((11266235 : Rat) / 268435456),((8850541 : Rat) / 67108864)⟩),
  (node42,⟨((14643737 : Rat) / 134217728),((10688101 : Rat) / 16777216)⟩),
  (node43,⟨((12781561 : Rat) / 1073741824),((6808967 : Rat) / 16777216)⟩),
  (node44,⟨((1246031 : Rat) / 2097152),((16577505 : Rat) / 16777216)⟩),
  (node45,⟨((5532625 : Rat) / 4194304),((2362399 : Rat) / 1048576)⟩),
  (node46,⟨((-10510585 : Rat) / 8388608),((-10706567 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf17R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((10404571 : Rat) / 134217728),((2421947 : Rat) / 4194304)⟩),
  (node40,⟨((9010621 : Rat) / 134217728),((8475465 : Rat) / 16777216)⟩),
  (node25,⟨((11629663 : Rat) / 134217728),((2212635 : Rat) / 8388608)⟩),
  (node41,⟨((11266235 : Rat) / 268435456),((8850541 : Rat) / 67108864)⟩),
  (node42,⟨((14643737 : Rat) / 134217728),((10688101 : Rat) / 16777216)⟩),
  (node63,⟨((1830467 : Rat) / 8388608),((5344051 : Rat) / 4194304)⟩),
  (node64,⟨((2537693 : Rat) / 134217728),((2819165 : Rat) / 8388608)⟩),
  (node65,⟨((-8071397 : Rat) / 16777216),((-9952535 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-9641073 : Rat) / 16777216),((-7352031 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((9174407 : Rat) / 134217728),((8593227 : Rat) / 33554432)⟩),
  (node23,⟨((4587203 : Rat) / 134217728),((4430883 : Rat) / 33554432)⟩),
  (node24,⟨((2508453 : Rat) / 2147483648),((9361613 : Rat) / 536870912)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((413039 : Rat) / 1048576),((8800221 : Rat) / 16777216)⟩),
  (node27,⟨((13217247 : Rat) / 67108864),((9075229 : Rat) / 33554432)⟩),
  (node28,⟨((10412669 : Rat) / 268435456),((2454513 : Rat) / 33554432)⟩),
  (node29,⟨((10726225 : Rat) / 268435456),((1519807 : Rat) / 16777216)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((670389 : Rat) / 16777216),((3065267 : Rat) / 33554432)⟩),
  (node34,⟨((6707387 : Rat) / 33554432),((5070831 : Rat) / 16777216)⟩),
  (node35,⟨((15177095 : Rat) / 134217728),((11082989 : Rat) / 16777216)⟩),
  (node36,⟨((2733139 : Rat) / 4194304),((11349957 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9282565 : Rat) / 67108864)⟩),
]
private noncomputable def leaf18F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((15177095 : Rat) / 134217728),((11082989 : Rat) / 16777216)⟩),
  (node40,⟨((3285937 : Rat) / 33554432),((9696071 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9282565 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((4641283 : Rat) / 67108864)⟩),
  (node42,⟨((13143747 : Rat) / 134217728),((10856393 : Rat) / 16777216)⟩),
  (node43,⟨((10297183 : Rat) / 1073741824),((14050159 : Rat) / 33554432)⟩),
  (node44,⟨((9752135 : Rat) / 16777216),((4154081 : Rat) / 4194304)⟩),
  (node45,⟨((5412677 : Rat) / 4194304),((2367931 : Rat) / 1048576)⟩),
  (node46,⟨((-10554841 : Rat) / 8388608),((-9746983 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf18R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((15177095 : Rat) / 134217728),((11082989 : Rat) / 16777216)⟩),
  (node40,⟨((3285937 : Rat) / 33554432),((9696071 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((9282565 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((4641283 : Rat) / 67108864)⟩),
  (node42,⟨((13143747 : Rat) / 134217728),((10856393 : Rat) / 16777216)⟩),
  (node63,⟨((6571873 : Rat) / 33554432),((5428197 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12013339 : Rat) / 67108864)⟩),
  (node65,⟨((-8388609 : Rat) / 16777216),((-10246257 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-10762453 : Rat) / 16777216),((-8408993 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((13015551 : Rat) / 8589934592),((12958605 : Rat) / 67108864)⟩),
  (node23,⟨((6507775 : Rat) / 8589934592),((6681781 : Rat) / 67108864)⟩),
  (node24,⟨((10097297 : Rat) / 17592186044416),((2661121 : Rat) / 268435456)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((12155625 : Rat) / 33554432),((16318447 : Rat) / 33554432)⟩),
  (node27,⟨((1519453 : Rat) / 8388608),((1051775 : Rat) / 4194304)⟩),
  (node28,⟨((8807133 : Rat) / 268435456),((8439871 : Rat) / 134217728)⟩),
  (node29,⟨((4403643 : Rat) / 134217728),((9770433 : Rat) / 134217728)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((9001003 : Rat) / 268435456),((10180875 : Rat) / 134217728)⟩),
  (node34,⟨((3072171 : Rat) / 16777216),((9241395 : Rat) / 33554432)⟩),
  (node35,⟨((5907243 : Rat) / 2147483648),((9122353 : Rat) / 16777216)⟩),
  (node36,⟨((11033913 : Rat) / 16777216),((11487551 : Rat) / 8388608)⟩),
  (node37,⟨((13091419 : Rat) / 134217728),((5066583 : Rat) / 16777216)⟩),
]
private noncomputable def leaf19F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((5907243 : Rat) / 2147483648),((9122353 : Rat) / 16777216)⟩),
  (node40,⟨((10231643 : Rat) / 4294967296),((15961575 : Rat) / 33554432)⟩),
  (node25,⟨((13091419 : Rat) / 134217728),((5066583 : Rat) / 16777216)⟩),
  (node41,⟨((12682311 : Rat) / 268435456),((10133167 : Rat) / 67108864)⟩),
  (node42,⟨((3330447 : Rat) / 67108864),((328565 : Rat) / 524288)⟩),
  (node43,⟨((10578037 : Rat) / 4294967296),((13178097 : Rat) / 33554432)⟩),
  (node44,⟨((10188167 : Rat) / 16777216),((16735897 : Rat) / 16777216)⟩),
  (node45,⟨((11309371 : Rat) / 8388608),((9539883 : Rat) / 4194304)⟩),
  (node46,⟨((-10691159 : Rat) / 8388608),((-11683051 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf19R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((5907243 : Rat) / 2147483648),((9122353 : Rat) / 16777216)⟩),
  (node40,⟨((10231643 : Rat) / 4294967296),((15961575 : Rat) / 33554432)⟩),
  (node25,⟨((13091419 : Rat) / 134217728),((5066583 : Rat) / 16777216)⟩),
  (node41,⟨((12682311 : Rat) / 268435456),((10133167 : Rat) / 67108864)⟩),
  (node42,⟨((3330447 : Rat) / 67108864),((328565 : Rat) / 524288)⟩),
  (node63,⟨((13321787 : Rat) / 134217728),((10514081 : Rat) / 8388608)⟩),
  (node64,⟨((5197557 : Rat) / 536870912),((12700669 : Rat) / 33554432)⟩),
  (node65,⟨((-8226185 : Rat) / 16777216),((-14209035 : Rat) / 134217728)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-10395459 : Rat) / 16777216),((-501187 : Rat) / 1048576)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((12557279 : Rat) / 536870912),((14518609 : Rat) / 67108864)⟩),
  (node23,⟨((6278639 : Rat) / 536870912),((14972317 : Rat) / 134217728)⟩),
  (node24,⟨((9398771 : Rat) / 68719476736),((13361591 : Rat) / 1073741824)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((11591859 : Rat) / 33554432),((15761997 : Rat) / 33554432)⟩),
  (node27,⟨((5795929 : Rat) / 33554432),((507955 : Rat) / 2097152)⟩),
  (node28,⟨((16018291 : Rat) / 536870912),((15748187 : Rat) / 268435456)⟩),
  (node29,⟨((8045859 : Rat) / 268435456),((9544293 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((16091717 : Rat) / 536870912),((9646905 : Rat) / 134217728)⟩),
  (node34,⟨((5809197 : Rat) / 33554432),((1124473 : Rat) / 4194304)⟩),
  (node35,⟨((11709715 : Rat) / 268435456),((10810179 : Rat) / 16777216)⟩),
  (node36,⟨((675591 : Rat) / 1048576),((11735973 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((5358895 : Rat) / 33554432)⟩),
]
private noncomputable def leaf20F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((11709715 : Rat) / 268435456),((10810179 : Rat) / 16777216)⟩),
  (node40,⟨((10140909 : Rat) / 268435456),((9457401 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((5358895 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((10717791 : Rat) / 134217728)⟩),
  (node42,⟨((2535227 : Rat) / 67108864),((5398563 : Rat) / 8388608)⟩),
  (node43,⟨((6129623 : Rat) / 4294967296),((13897173 : Rat) / 33554432)⟩),
  (node44,⟨((9828629 : Rat) / 16777216),((16753273 : Rat) / 16777216)⟩),
  (node45,⟨((5455133 : Rat) / 4194304),((2387447 : Rat) / 1048576)⟩),
  (node46,⟨((-10710969 : Rat) / 8388608),((-10086631 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf20R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((11709715 : Rat) / 268435456),((10810179 : Rat) / 16777216)⟩),
  (node40,⟨((10140909 : Rat) / 268435456),((9457401 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((5358895 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((10717791 : Rat) / 134217728)⟩),
  (node42,⟨((2535227 : Rat) / 67108864),((5398563 : Rat) / 8388608)⟩),
  (node63,⟨((10140907 : Rat) / 134217728),((10797127 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((3448765 : Rat) / 16777216)⟩),
  (node65,⟨((-8388609 : Rat) / 16777216),((-9355397 : Rat) / 33554432)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5723215 : Rat) / 8388608),((-9021491 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((-10536897 : Rat) / 268435456),((10508613 : Rat) / 67108864)⟩),
  (node23,⟨((-21223 : Rat) / 1048576),((677313 : Rat) / 8388608)⟩),
  (node24,⟨((0 : Rat) / 1),((3500007 : Rat) / 536870912)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((645143 : Rat) / 2097152),((14271159 : Rat) / 33554432)⟩),
  (node27,⟨((10322287 : Rat) / 67108864),((7358567 : Rat) / 33554432)⟩),
  (node28,⟨((6350851 : Rat) / 268435456),((12910011 : Rat) / 268435456)⟩),
  (node29,⟨((12701701 : Rat) / 536870912),((14660015 : Rat) / 268435456)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((13089135 : Rat) / 536870912),((15480899 : Rat) / 268435456)⟩),
  (node34,⟨((10478531 : Rat) / 67108864),((8058015 : Rat) / 33554432)⟩),
  (node35,⟨((-8698939 : Rat) / 67108864),((8675589 : Rat) / 16777216)⟩),
  (node36,⟨((10745773 : Rat) / 16777216),((11781831 : Rat) / 8388608)⟩),
  (node37,⟨((15013991 : Rat) / 134217728),((11883657 : Rat) / 33554432)⟩),
]
private noncomputable def leaf21F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-8698939 : Rat) / 67108864),((8675589 : Rat) / 16777216)⟩),
  (node40,⟨((-15220719 : Rat) / 134217728),((15179863 : Rat) / 33554432)⟩),
  (node25,⟨((15013991 : Rat) / 134217728),((11883657 : Rat) / 33554432)⟩),
  (node41,⟨((14544803 : Rat) / 268435456),((5941829 : Rat) / 33554432)⟩),
  (node42,⟨((-3974159 : Rat) / 67108864),((10560847 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((13295591 : Rat) / 33554432)⟩),
  (node44,⟨((10129419 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((5622079 : Rat) / 4194304),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-11422199 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf21R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-8698939 : Rat) / 67108864),((8675589 : Rat) / 16777216)⟩),
  (node40,⟨((-15220719 : Rat) / 134217728),((15179863 : Rat) / 33554432)⟩),
  (node25,⟨((15013991 : Rat) / 134217728),((11883657 : Rat) / 33554432)⟩),
  (node41,⟨((14544803 : Rat) / 268435456),((5941829 : Rat) / 33554432)⟩),
  (node42,⟨((-3974159 : Rat) / 67108864),((10560847 : Rat) / 16777216)⟩),
  (node63,⟨((-15896637 : Rat) / 134217728),((660053 : Rat) / 524288)⟩),
  (node64,⟨((-11259925 : Rat) / 268435456),((14960945 : Rat) / 33554432)⟩),
  (node65,⟨((-4546177 : Rat) / 8388608),((-10335863 : Rat) / 268435456)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-11056113 : Rat) / 16777216),((-8603083 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((-8583649 : Rat) / 536870912),((12182245 : Rat) / 67108864)⟩),
  (node23,⟨((-8851889 : Rat) / 1073741824),((12562941 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((2351813 : Rat) / 268435456)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((4921775 : Rat) / 16777216),((13784521 : Rat) / 33554432)⟩),
  (node27,⟨((9843549 : Rat) / 67108864),((1776911 : Rat) / 8388608)⟩),
  (node28,⟨((5775419 : Rat) / 268435456),((12044575 : Rat) / 268435456)⟩),
  (node29,⟨((11550837 : Rat) / 536870912),((14396389 : Rat) / 268435456)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((2887709 : Rat) / 134217728),((3650403 : Rat) / 67108864)⟩),
  (node34,⟨((9843547 : Rat) / 67108864),((15651659 : Rat) / 67108864)⟩),
  (node35,⟨((-15087049 : Rat) / 268435456),((2676515 : Rat) / 4194304)⟩),
  (node36,⟨((5275713 : Rat) / 8388608),((3028545 : Rat) / 2097152)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3162567 : Rat) / 16777216)⟩),
]
private noncomputable def leaf22F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-15087049 : Rat) / 268435456),((2676515 : Rat) / 4194304)⟩),
  (node40,⟨((-6599533 : Rat) / 134217728),((9366311 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3162567 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12650269 : Rat) / 134217728)⟩),
  (node42,⟨((-13199067 : Rat) / 268435456),((2736899 : Rat) / 4194304)⟩),
  (node43,⟨((0 : Rat) / 1),((14287217 : Rat) / 33554432)⟩),
  (node44,⟨((9633607 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((5346891 : Rat) / 4194304),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-9220695 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf22R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-15087049 : Rat) / 268435456),((2676515 : Rat) / 4194304)⟩),
  (node40,⟨((-6599533 : Rat) / 134217728),((9366311 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3162567 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12650269 : Rat) / 134217728)⟩),
  (node42,⟨((-13199067 : Rat) / 268435456),((2736899 : Rat) / 4194304)⟩),
  (node63,⟨((-3299767 : Rat) / 33554432),((10947597 : Rat) / 8388608)⟩),
  (node64,⟨((-9952293 : Rat) / 536870912),((4127325 : Rat) / 16777216)⟩),
  (node65,⟨((-4349809 : Rat) / 8388608),((-15996555 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-363021 : Rat) / 524288),((-1137335 : Rat) / 2097152)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((-13260769 : Rat) / 268435456),((10199857 : Rat) / 67108864)⟩),
  (node23,⟨((-13675169 : Rat) / 536870912),((2629651 : Rat) / 33554432)⟩),
  (node24,⟨((0 : Rat) / 1),((206085 : Rat) / 33554432)⟩),
  (node25,⟨((12511359 : Rat) / 33554432),((16181377 : Rat) / 33554432)⟩),
  (node26,⟨((15978315 : Rat) / 67108864),((5843527 : Rat) / 16777216)⟩),
  (node27,⟨((7989157 : Rat) / 67108864),((12052275 : Rat) / 67108864)⟩),
  (node28,⟨((15217453 : Rat) / 1073741824),((8658013 : Rat) / 268435456)⟩),
  (node29,⟨((3804363 : Rat) / 268435456),((5153347 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((15217451 : Rat) / 1073741824),((10511917 : Rat) / 268435456)⟩),
  (node34,⟨((15978311 : Rat) / 134217728),((1660011 : Rat) / 8388608)⟩),
  (node35,⟨((-14358921 : Rat) / 67108864),((5522265 : Rat) / 8388608)⟩),
  (node36,⟨((10092989 : Rat) / 16777216),((12654883 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15586567 : Rat) / 67108864)⟩),
]
private noncomputable def leaf23F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-14358921 : Rat) / 67108864),((5522265 : Rat) / 8388608)⟩),
  (node40,⟨((-12562055 : Rat) / 67108864),((9662425 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15586567 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1948321 : Rat) / 16777216)⟩),
  (node42,⟨((-1570257 : Rat) / 8388608),((11610747 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((16070539 : Rat) / 33554432)⟩),
  (node44,⟨((8741945 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((9703993 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10523079 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf23R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-14358921 : Rat) / 67108864),((5522265 : Rat) / 8388608)⟩),
  (node40,⟨((-12562055 : Rat) / 67108864),((9662425 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15586567 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1948321 : Rat) / 16777216)⟩),
  (node42,⟨((-1570257 : Rat) / 8388608),((11610747 : Rat) / 16777216)⟩),
  (node63,⟨((-12562057 : Rat) / 33554432),((2902687 : Rat) / 2097152)⟩),
  (node64,⟨((-11670551 : Rat) / 134217728),((10786755 : Rat) / 33554432)⟩),
  (node65,⟨((-2461857 : Rat) / 4194304),((-10932345 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-363021 : Rat) / 524288),((-1137335 : Rat) / 2097152)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((-13260769 : Rat) / 268435456),((10199857 : Rat) / 67108864)⟩),
  (node23,⟨((-13675169 : Rat) / 536870912),((2629651 : Rat) / 33554432)⟩),
  (node24,⟨((0 : Rat) / 1),((206085 : Rat) / 33554432)⟩),
  (node25,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node26,⟨((-5843527 : Rat) / 16777216),((-15978315 : Rat) / 67108864)⟩),
  (node27,⟨((-12052275 : Rat) / 67108864),((-7989157 : Rat) / 67108864)⟩),
  (node28,⟨((15217453 : Rat) / 1073741824),((8658013 : Rat) / 268435456)⟩),
  (node29,⟨((3804363 : Rat) / 268435456),((5153347 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((15217451 : Rat) / 1073741824),((10511917 : Rat) / 268435456)⟩),
  (node34,⟨((15978311 : Rat) / 134217728),((1660011 : Rat) / 8388608)⟩),
  (node35,⟨((-14358921 : Rat) / 67108864),((5522265 : Rat) / 8388608)⟩),
  (node36,⟨((-12654883 : Rat) / 8388608),((-10092989 : Rat) / 16777216)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15586567 : Rat) / 67108864)⟩),
]
private noncomputable def leaf24F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-14358921 : Rat) / 67108864),((5522265 : Rat) / 8388608)⟩),
  (node40,⟨((-12562055 : Rat) / 67108864),((9662425 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15586567 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1948321 : Rat) / 16777216)⟩),
  (node42,⟨((-1570257 : Rat) / 8388608),((11610747 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((16070539 : Rat) / 33554432)⟩),
  (node44,⟨((8741945 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((9703993 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10523079 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf24R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-14358921 : Rat) / 67108864),((5522265 : Rat) / 8388608)⟩),
  (node40,⟨((-12562055 : Rat) / 67108864),((9662425 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((15586567 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1948321 : Rat) / 16777216)⟩),
  (node42,⟨((-1570257 : Rat) / 8388608),((11610747 : Rat) / 16777216)⟩),
  (node63,⟨((-12562057 : Rat) / 33554432),((2902687 : Rat) / 2097152)⟩),
  (node64,⟨((-11670551 : Rat) / 134217728),((10786755 : Rat) / 33554432)⟩),
  (node65,⟨((-2461857 : Rat) / 4194304),((-10932345 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node15,⟨((-1557585 : Rat) / 2097152),((-11139721 : Rat) / 16777216)⟩),
  (node16,⟨((14793083 : Rat) / 33554432),((1156841 : Rat) / 2097152)⟩),
  (node17,⟨((15044975 : Rat) / 33554432),((9380675 : Rat) / 16777216)⟩),
  (node18,⟨((11234161 : Rat) / 16777216),((392037 : Rat) / 524288)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5723215 : Rat) / 8388608),((-9021491 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((-10536897 : Rat) / 268435456),((10508613 : Rat) / 67108864)⟩),
  (node23,⟨((-21223 : Rat) / 1048576),((677313 : Rat) / 8388608)⟩),
  (node24,⟨((0 : Rat) / 1),((3500007 : Rat) / 536870912)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-14271159 : Rat) / 33554432),((-645143 : Rat) / 2097152)⟩),
  (node27,⟨((-7358567 : Rat) / 33554432),((-10322287 : Rat) / 67108864)⟩),
  (node28,⟨((6350851 : Rat) / 268435456),((12910011 : Rat) / 268435456)⟩),
  (node29,⟨((12701701 : Rat) / 536870912),((14660015 : Rat) / 268435456)⟩),
  (node31,⟨((1802787 : Rat) / 67108864),((1855541 : Rat) / 33554432)⟩),
  (node32,⟨((12397921 : Rat) / 17179869184),((13134127 : Rat) / 4294967296)⟩),
  (node33,⟨((13089135 : Rat) / 536870912),((15480899 : Rat) / 268435456)⟩),
  (node34,⟨((10478531 : Rat) / 67108864),((8058015 : Rat) / 33554432)⟩),
  (node35,⟨((-8698939 : Rat) / 67108864),((8675589 : Rat) / 16777216)⟩),
  (node36,⟨((-11781831 : Rat) / 8388608),((-10745773 : Rat) / 16777216)⟩),
  (node37,⟨((15013991 : Rat) / 134217728),((11883657 : Rat) / 33554432)⟩),
]
private noncomputable def leaf25F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-8698939 : Rat) / 67108864),((8675589 : Rat) / 16777216)⟩),
  (node40,⟨((-15220719 : Rat) / 134217728),((15179863 : Rat) / 33554432)⟩),
  (node25,⟨((15013991 : Rat) / 134217728),((11883657 : Rat) / 33554432)⟩),
  (node41,⟨((14544803 : Rat) / 268435456),((5941829 : Rat) / 33554432)⟩),
  (node42,⟨((-3974159 : Rat) / 67108864),((10560847 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((13295591 : Rat) / 33554432)⟩),
  (node44,⟨((10129419 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((5622079 : Rat) / 4194304),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-11422199 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf25R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-8698939 : Rat) / 67108864),((8675589 : Rat) / 16777216)⟩),
  (node40,⟨((-15220719 : Rat) / 134217728),((15179863 : Rat) / 33554432)⟩),
  (node25,⟨((15013991 : Rat) / 134217728),((11883657 : Rat) / 33554432)⟩),
  (node41,⟨((14544803 : Rat) / 268435456),((5941829 : Rat) / 33554432)⟩),
  (node42,⟨((-3974159 : Rat) / 67108864),((10560847 : Rat) / 16777216)⟩),
  (node63,⟨((-15896637 : Rat) / 134217728),((660053 : Rat) / 524288)⟩),
  (node64,⟨((-11259925 : Rat) / 268435456),((14960945 : Rat) / 33554432)⟩),
  (node65,⟨((-4546177 : Rat) / 8388608),((-10335863 : Rat) / 268435456)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((-3711075 : Rat) / 17592186044416),((3711089 : Rat) / 134217728)⟩),
  (node15,⟨((-12911381 : Rat) / 16777216),((-11603605 : Rat) / 16777216)⟩),
  (node16,⟨((16050773 : Rat) / 33554432),((9936319 : Rat) / 16777216)⟩),
  (node17,⟨((13681793 : Rat) / 33554432),((8751831 : Rat) / 16777216)⟩),
  (node18,⟨((10713131 : Rat) / 16777216),((1514675 : Rat) / 2097152)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-11056113 : Rat) / 16777216),((-8603083 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((-8583649 : Rat) / 536870912),((12182245 : Rat) / 67108864)⟩),
  (node23,⟨((-8851889 : Rat) / 1073741824),((12562941 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((2351813 : Rat) / 268435456)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-13784521 : Rat) / 33554432),((-4921775 : Rat) / 16777216)⟩),
  (node27,⟨((-1776911 : Rat) / 8388608),((-9843549 : Rat) / 67108864)⟩),
  (node28,⟨((5775419 : Rat) / 268435456),((12044575 : Rat) / 268435456)⟩),
  (node29,⟨((11550837 : Rat) / 536870912),((14396389 : Rat) / 268435456)⟩),
  (node31,⟨((0 : Rat) / 1),((3711089 : Rat) / 134217728)⟩),
  (node32,⟨((0 : Rat) / 1),((13134177 : Rat) / 17179869184)⟩),
  (node33,⟨((2887709 : Rat) / 134217728),((3650403 : Rat) / 67108864)⟩),
  (node34,⟨((9843547 : Rat) / 67108864),((15651659 : Rat) / 67108864)⟩),
  (node35,⟨((-15087049 : Rat) / 268435456),((2676515 : Rat) / 4194304)⟩),
  (node36,⟨((-3028545 : Rat) / 2097152),((-5275713 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3162567 : Rat) / 16777216)⟩),
]
private noncomputable def leaf26F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-15087049 : Rat) / 268435456),((2676515 : Rat) / 4194304)⟩),
  (node40,⟨((-6599533 : Rat) / 134217728),((9366311 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3162567 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12650269 : Rat) / 134217728)⟩),
  (node42,⟨((-13199067 : Rat) / 268435456),((2736899 : Rat) / 4194304)⟩),
  (node43,⟨((0 : Rat) / 1),((14287217 : Rat) / 33554432)⟩),
  (node44,⟨((9633607 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((5346891 : Rat) / 4194304),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-9220695 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf26R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((-15087049 : Rat) / 268435456),((2676515 : Rat) / 4194304)⟩),
  (node40,⟨((-6599533 : Rat) / 134217728),((9366311 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((3162567 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((12650269 : Rat) / 134217728)⟩),
  (node42,⟨((-13199067 : Rat) / 268435456),((2736899 : Rat) / 4194304)⟩),
  (node63,⟨((-3299767 : Rat) / 33554432),((10947597 : Rat) / 8388608)⟩),
  (node64,⟨((-9952293 : Rat) / 536870912),((4127325 : Rat) / 16777216)⟩),
  (node65,⟨((-4349809 : Rat) / 8388608),((-15996555 : Rat) / 67108864)⟩),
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
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node8,⟨((14529493 : Rat) / 33554432),((15136405 : Rat) / 33554432)⟩),
  (node9,⟨((12582907 : Rat) / 67108864),((6828033 : Rat) / 33554432)⟩),
  (node10,⟨((3540991 : Rat) / 8388608),((15216643 : Rat) / 33554432)⟩),
  (node11,⟨((681267 : Rat) / 1048576),((5649037 : Rat) / 8388608)⟩),
  (node12,⟨((3016873 : Rat) / 4194304),((806961 : Rat) / 1048576)⟩),
  (node13,⟨((14422353 : Rat) / 8388608),((14844297 : Rat) / 8388608)⟩),
  (node14,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node15,⟨((-6004991 : Rat) / 8388608),((-2668959 : Rat) / 4194304)⟩),
  (node16,⟨((1698337 : Rat) / 4194304),((8597355 : Rat) / 16777216)⟩),
  (node17,⟨((16359721 : Rat) / 33554432),((9983869 : Rat) / 16777216)⟩),
  (node18,⟨((5857373 : Rat) / 8388608),((12942239 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-10297347 : Rat) / 16777216),((-8039403 : Rat) / 16777216)⟩),
  (node21,⟨((5393937 : Rat) / 8388608),((2912161 : Rat) / 4194304)⟩),
  (node22,⟨((15696863 : Rat) / 536870912),((14436965 : Rat) / 67108864)⟩),
  (node23,⟨((7848431 : Rat) / 536870912),((14888121 : Rat) / 134217728)⟩),
  (node24,⟨((14686075 : Rat) / 68719476736),((13211737 : Rat) / 1073741824)⟩),
  (node25,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node26,⟨((-9399257 : Rat) / 16777216),((-14452983 : Rat) / 33554432)⟩),
  (node27,⟨((-9692985 : Rat) / 33554432),((-7226491 : Rat) / 33554432)⟩),
  (node28,⟨((12450735 : Rat) / 268435456),((5600093 : Rat) / 67108864)⟩),
  (node29,⟨((12508101 : Rat) / 268435456),((6425827 : Rat) / 67108864)⟩),
  (node31,⟨((3605581 : Rat) / 67108864),((11133239 : Rat) / 134217728)⟩),
  (node32,⟨((6198985 : Rat) / 2147483648),((7387937 : Rat) / 1073741824)⟩),
  (node33,⟨((13282973 : Rat) / 268435456),((13775147 : Rat) / 134217728)⟩),
  (node34,⟨((3732051 : Rat) / 16777216),((2687405 : Rat) / 8388608)⟩),
  (node35,⟨((3062313 : Rat) / 67108864),((4183043 : Rat) / 8388608)⟩),
  (node36,⟨((-2723391 : Rat) / 2097152),((-11278573 : Rat) / 16777216)⟩),
  (node37,⟨((11254649 : Rat) / 67108864),((782013 : Rat) / 2097152)⟩),
]
private noncomputable def leaf27F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((3062313 : Rat) / 67108864),((4183043 : Rat) / 8388608)⟩),
  (node40,⟨((10608161 : Rat) / 268435456),((14638319 : Rat) / 33554432)⟩),
  (node25,⟨((11254649 : Rat) / 67108864),((782013 : Rat) / 2097152)⟩),
  (node41,⟨((2725735 : Rat) / 33554432),((12512209 : Rat) / 67108864)⟩),
  (node42,⟨((16207019 : Rat) / 134217728),((10447213 : Rat) / 16777216)⟩),
  (node43,⟨((1957025 : Rat) / 134217728),((13011011 : Rat) / 33554432)⟩),
  (node44,⟨((10271709 : Rat) / 16777216),((16532589 : Rat) / 16777216)⟩),
  (node45,⟨((11402107 : Rat) / 8388608),((1177999 : Rat) / 524288)⟩),
  (node46,⟨((-10459377 : Rat) / 8388608),((-12053995 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf27R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((31 : Rat) / 64),((1 : Rat) / 2)⟩),
  (node5,⟨((15745023 : Rat) / 67108864),((8388609 : Rat) / 33554432)⟩),
  (node6,⟨((12582911 : Rat) / 16777216),((12840961 : Rat) / 16777216)⟩),
  (node7,⟨((7264747 : Rat) / 8388608),((14677725 : Rat) / 16777216)⟩),
  (node2,⟨((3062313 : Rat) / 67108864),((4183043 : Rat) / 8388608)⟩),
  (node40,⟨((10608161 : Rat) / 268435456),((14638319 : Rat) / 33554432)⟩),
  (node25,⟨((11254649 : Rat) / 67108864),((782013 : Rat) / 2097152)⟩),
  (node41,⟨((2725735 : Rat) / 33554432),((12512209 : Rat) / 67108864)⟩),
  (node42,⟨((16207019 : Rat) / 134217728),((10447213 : Rat) / 16777216)⟩),
  (node63,⟨((8103509 : Rat) / 33554432),((5223607 : Rat) / 4194304)⟩),
  (node64,⟨((5436071 : Rat) / 134217728),((15582767 : Rat) / 33554432)⟩),
  (node65,⟨((-15418199 : Rat) / 33554432),((-10722575 : Rat) / 536870912)⟩),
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
noncomputable def tableUpper : Rat := installedEntryQ 1 32 31
theorem certificate_accepted : checkRationalAlbedoCertificate params certificate tableUpper = true := by
  decide +kernel
theorem physical_bound (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta) :
    visibleNormalAlbedo mu alpha eta ≤ (tableUpper : ℝ) := by
  apply checkRationalAlbedoCertificate_visible_sound params certificate tableUpper certificate_accepted mu alpha eta hm ha he
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) hm.1
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) ha.1
  · exact le_trans (by norm_num [params,installedAlbedoCellParameters,installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth]) he.1
theorem installed_cell_bound : InstalledVisibleAlbedoCellBound 1 32 31 := by
  exact installedVisibleAlbedoCell_of_certificate 1 32 31 (by decide) (by decide) (by decide) certificate certificate_accepted
end Cell1_32_31
end MtlxSpec.Certified.AlbedoCertificates
