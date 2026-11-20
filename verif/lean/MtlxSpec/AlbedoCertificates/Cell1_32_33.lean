import MtlxSpec.AlbedoCertificates.Cell1_32_31
import MtlxSpec.AlbedoCertificates.Cell1_32_32
import MtlxSpec.AlbedoCellOracle
namespace MtlxSpec.Certified.AlbedoCertificates
namespace Cell1_32_33
open MtlxSpec.AlbedoTableLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
noncomputable def params : RationalAlbedoParameters := installedAlbedoCellParameters 1 32 33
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-9508637 : Rat) / 33554432),((-3027631 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((1382869 : Rat) / 4194304),((16159335 : Rat) / 33554432)⟩),
  (node23,⟨((11062951 : Rat) / 67108864),((16664315 : Rat) / 67108864)⟩),
  (node24,⟨((14589891 : Rat) / 536870912),((16552175 : Rat) / 268435456)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((9514713 : Rat) / 16777216),((12095699 : Rat) / 16777216)⟩),
  (node27,⟨((1189339 : Rat) / 4194304),((12473691 : Rat) / 33554432)⟩),
  (node28,⟨((5395993 : Rat) / 67108864),((9274065 : Rat) / 67108864)⟩),
  (node29,⟨((7219729 : Rat) / 67108864),((6706055 : Rat) / 33554432)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((14539379 : Rat) / 134217728),((13623529 : Rat) / 67108864)⟩),
  (node34,⟨((5521891 : Rat) / 16777216),((3779591 : Rat) / 8388608)⟩),
  (node35,⟨((12276823 : Rat) / 33554432),((791115 : Rat) / 1048576)⟩),
  (node36,⟨((10558705 : Rat) / 16777216),((592171 : Rat) / 524288)⟩),
  (node37,⟨((8127955 : Rat) / 134217728),((11444401 : Rat) / 67108864)⟩),
]
private noncomputable def leaf0F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((12276823 : Rat) / 33554432),((791115 : Rat) / 1048576)⟩),
  (node40,⟨((2600277 : Rat) / 8388608),((10845421 : Rat) / 16777216)⟩),
  (node25,⟨((8127955 : Rat) / 134217728),((11444401 : Rat) / 67108864)⟩),
  (node41,⟨((8381953 : Rat) / 268435456),((12159677 : Rat) / 134217728)⟩),
  (node42,⟨((11448851 : Rat) / 33554432),((6182691 : Rat) / 8388608)⟩),
  (node43,⟨((7812749 : Rat) / 67108864),((4556855 : Rat) / 8388608)⟩),
  (node44,⟨((15327011 : Rat) / 33554432),((7412015 : Rat) / 8388608)⟩),
  (node45,⟨((8506871 : Rat) / 8388608),((8450071 : Rat) / 4194304)⟩),
  (node46,⟨((-8511535 : Rat) / 8388608),((-15137663 : Rat) / 1073741824)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf0R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((12276823 : Rat) / 33554432),((791115 : Rat) / 1048576)⟩),
  (node40,⟨((2600277 : Rat) / 8388608),((10845421 : Rat) / 16777216)⟩),
  (node25,⟨((8127955 : Rat) / 134217728),((11444401 : Rat) / 67108864)⟩),
  (node41,⟨((8381953 : Rat) / 268435456),((12159677 : Rat) / 134217728)⟩),
  (node42,⟨((11448851 : Rat) / 33554432),((6182691 : Rat) / 8388608)⟩),
  (node63,⟨((5724425 : Rat) / 8388608),((12365383 : Rat) / 8388608)⟩),
  (node64,⟨((11093107 : Rat) / 268435456),((8434917 : Rat) / 33554432)⟩),
  (node65,⟨((-16439155 : Rat) / 33554432),((-4433293 : Rat) / 16777216)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-13139157 : Rat) / 33554432),((-9469139 : Rat) / 33554432)⟩),
  (node20,⟨((-9142811 : Rat) / 33554432),((-5730409 : Rat) / 33554432)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((5714389 : Rat) / 16777216),((4121047 : Rat) / 8388608)⟩),
  (node23,⟨((11428777 : Rat) / 67108864),((2124915 : Rat) / 8388608)⟩),
  (node24,⟨((243293 : Rat) / 8388608),((8612183 : Rat) / 134217728)⟩),
  (node25,⟨((14878983 : Rat) / 16777216),((16713993 : Rat) / 16777216)⟩),
  (node26,⟨((9004267 : Rat) / 16777216),((11630341 : Rat) / 16777216)⟩),
  (node27,⟨((4502133 : Rat) / 16777216),((5996895 : Rat) / 16777216)⟩),
  (node28,⟨((9665107 : Rat) / 134217728),((8574189 : Rat) / 67108864)⟩),
  (node29,⟨((6778897 : Rat) / 67108864),((12880281 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((13557793 : Rat) / 134217728),((12933137 : Rat) / 67108864)⟩),
  (node34,⟨((10664473 : Rat) / 33554432),((14730311 : Rat) / 33554432)⟩),
  (node35,⟨((13016903 : Rat) / 33554432),((6685781 : Rat) / 8388608)⟩),
  (node36,⟨((10255485 : Rat) / 16777216),((9434243 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11851473 : Rat) / 134217728)⟩),
]
private noncomputable def leaf1F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((13016903 : Rat) / 33554432),((6685781 : Rat) / 8388608)⟩),
  (node40,⟨((5514057 : Rat) / 16777216),((2864237 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11851473 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12592191 : Rat) / 268435456)⟩),
  (node42,⟨((11028113 : Rat) / 33554432),((12243961 : Rat) / 16777216)⟩),
  (node43,⟨((14498147 : Rat) / 134217728),((4467803 : Rat) / 8388608)⟩),
  (node44,⟨((15683219 : Rat) / 33554432),((14964949 : Rat) / 16777216)⟩),
  (node45,⟨((8704575 : Rat) / 8388608),((4265199 : Rat) / 2097152)⟩),
  (node46,⟨((-8672189 : Rat) / 8388608),((-10110943 : Rat) / 268435456)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf1R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((13016903 : Rat) / 33554432),((6685781 : Rat) / 8388608)⟩),
  (node40,⟨((5514057 : Rat) / 16777216),((2864237 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((11851473 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12592191 : Rat) / 268435456)⟩),
  (node42,⟨((11028113 : Rat) / 33554432),((12243961 : Rat) / 16777216)⟩),
  (node63,⟨((689257 : Rat) / 1048576),((6121981 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((8649171 : Rat) / 67108864)⟩),
  (node65,⟨((-8912897 : Rat) / 16777216),((-12976917 : Rat) / 33554432)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((10986481 : Rat) / 134217728),((7533391 : Rat) / 67108864)⟩),
  (node15,⟨((-11983003 : Rat) / 16777216),((-10636763 : Rat) / 16777216)⟩),
  (node16,⟨((13487425 : Rat) / 33554432),((8558773 : Rat) / 16777216)⟩),
  (node17,⟨((16436885 : Rat) / 33554432),((10033505 : Rat) / 16777216)⟩),
  (node18,⟨((11742341 : Rat) / 16777216),((12974371 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-6256795 : Rat) / 16777216),((-8756675 : Rat) / 33554432)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((16115999 : Rat) / 67108864),((6728961 : Rat) / 16777216)⟩),
  (node23,⟨((8057999 : Rat) / 67108864),((13878483 : Rat) / 67108864)⟩),
  (node24,⟨((15480839 : Rat) / 1073741824),((2870147 : Rat) / 67108864)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((4986395 : Rat) / 8388608),((6219115 : Rat) / 8388608)⟩),
  (node27,⟨((9972789 : Rat) / 33554432),((6413463 : Rat) / 16777216)⟩),
  (node28,⟨((2964035 : Rat) / 33554432),((9806755 : Rat) / 67108864)⟩),
  (node29,⟨((3447811 : Rat) / 33554432),((12676903 : Rat) / 67108864)⟩),
  (node31,⟨((10986481 : Rat) / 134217728),((7533391 : Rat) / 67108864)⟩),
  (node32,⟨((7194445 : Rat) / 1073741824),((13530727 : Rat) / 1073741824)⟩),
  (node33,⟨((14690549 : Rat) / 134217728),((6761287 : Rat) / 33554432)⟩),
  (node34,⟨((11101047 : Rat) / 33554432),((15062243 : Rat) / 33554432)⟩),
  (node35,⟨((8975473 : Rat) / 33554432),((10487405 : Rat) / 16777216)⟩),
  (node36,⟨((11108279 : Rat) / 16777216),((4846393 : Rat) / 4194304)⟩),
  (node37,⟨((12237389 : Rat) / 67108864),((5692677 : Rat) / 16777216)⟩),
]
private noncomputable def leaf2F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((8975473 : Rat) / 33554432),((10487405 : Rat) / 16777216)⟩),
  (node40,⟨((7604155 : Rat) / 33554432),((8985761 : Rat) / 16777216)⟩),
  (node25,⟨((12237389 : Rat) / 67108864),((5692677 : Rat) / 16777216)⟩),
  (node41,⟨((6309903 : Rat) / 67108864),((3024235 : Rat) / 16777216)⟩),
  (node42,⟨((10759105 : Rat) / 33554432),((12009997 : Rat) / 16777216)⟩),
  (node43,⟨((13799469 : Rat) / 134217728),((8597377 : Rat) / 16777216)⟩),
  (node44,⟨((16359677 : Rat) / 33554432),((15052283 : Rat) / 16777216)⟩),
  (node45,⟨((4540013 : Rat) / 4194304),((8580181 : Rat) / 4194304)⟩),
  (node46,⟨((-8771755 : Rat) / 8388608),((-11062687 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf2R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((8975473 : Rat) / 33554432),((10487405 : Rat) / 16777216)⟩),
  (node40,⟨((7604155 : Rat) / 33554432),((8985761 : Rat) / 16777216)⟩),
  (node25,⟨((12237389 : Rat) / 67108864),((5692677 : Rat) / 16777216)⟩),
  (node41,⟨((6309903 : Rat) / 67108864),((3024235 : Rat) / 16777216)⟩),
  (node42,⟨((10759105 : Rat) / 33554432),((12009997 : Rat) / 16777216)⟩),
  (node63,⟨((168111 : Rat) / 262144),((6004999 : Rat) / 4194304)⟩),
  (node64,⟨((3923873 : Rat) / 33554432),((8150225 : Rat) / 16777216)⟩),
  (node65,⟨((-434435 : Rat) / 1048576),((-16016863 : Rat) / 536870912)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node15,⟨((-12440773 : Rat) / 16777216),((-694225 : Rat) / 1048576)⟩),
  (node16,⟨((14707895 : Rat) / 33554432),((9225181 : Rat) / 16777216)⟩),
  (node17,⟨((15104069 : Rat) / 33554432),((9423269 : Rat) / 16777216)⟩),
  (node18,⟨((5628101 : Rat) / 8388608),((12573633 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-3031771 : Rat) / 8388608),((-262317 : Rat) / 1048576)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((8444505 : Rat) / 33554432),((13820453 : Rat) / 33554432)⟩),
  (node23,⟨((1055563 : Rat) / 8388608),((14252343 : Rat) / 67108864)⟩),
  (node24,⟨((8500771 : Rat) / 536870912),((6053725 : Rat) / 134217728)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((9559911 : Rat) / 16777216),((3013513 : Rat) / 4194304)⟩),
  (node27,⟨((4779955 : Rat) / 16777216),((6215371 : Rat) / 16777216)⟩),
  (node28,⟨((1361845 : Rat) / 16777216),((4605155 : Rat) / 33554432)⟩),
  (node29,⟨((813747 : Rat) / 8388608),((12237173 : Rat) / 67108864)⟩),
  (node31,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node32,⟨((6395055 : Rat) / 2147483648),((7611039 : Rat) / 1073741824)⟩),
  (node33,⟨((6709821 : Rat) / 67108864),((397277 : Rat) / 2097152)⟩),
  (node34,⟨((663125 : Rat) / 2097152),((14604331 : Rat) / 33554432)⟩),
  (node35,⟨((9700905 : Rat) / 33554432),((2817091 : Rat) / 4194304)⟩),
  (node36,⟨((10982265 : Rat) / 16777216),((9828147 : Rat) / 8388608)⟩),
  (node37,⟨((8414053 : Rat) / 67108864),((8934217 : Rat) / 33554432)⟩),
]
private noncomputable def leaf3F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((9700905 : Rat) / 33554432),((2817091 : Rat) / 4194304)⟩),
  (node40,⟨((16437503 : Rat) / 67108864),((4827449 : Rat) / 8388608)⟩),
  (node25,⟨((8414053 : Rat) / 67108864),((8934217 : Rat) / 33554432)⟩),
  (node41,⟨((8676991 : Rat) / 134217728),((9492607 : Rat) / 67108864)⟩),
  (node42,⟨((5193999 : Rat) / 16777216),((12028051 : Rat) / 16777216)⟩),
  (node43,⟨((12863933 : Rat) / 134217728),((2155811 : Rat) / 4194304)⟩),
  (node44,⟨((16307943 : Rat) / 33554432),((15169225 : Rat) / 16777216)⟩),
  (node45,⟨((9051313 : Rat) / 8388608),((8646841 : Rat) / 4194304)⟩),
  (node46,⟨((-8905075 : Rat) / 8388608),((-10603279 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf3R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((9700905 : Rat) / 33554432),((2817091 : Rat) / 4194304)⟩),
  (node40,⟨((16437503 : Rat) / 67108864),((4827449 : Rat) / 8388608)⟩),
  (node25,⟨((8414053 : Rat) / 67108864),((8934217 : Rat) / 33554432)⟩),
  (node41,⟨((8676991 : Rat) / 134217728),((9492607 : Rat) / 67108864)⟩),
  (node42,⟨((5193999 : Rat) / 16777216),((12028051 : Rat) / 16777216)⟩),
  (node63,⟨((10387997 : Rat) / 16777216),((3007013 : Rat) / 2097152)⟩),
  (node64,⟨((5209753 : Rat) / 67108864),((12810377 : Rat) / 33554432)⟩),
  (node65,⟨((-15220917 : Rat) / 33554432),((-8982253 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((10986481 : Rat) / 134217728),((7533391 : Rat) / 67108864)⟩),
  (node15,⟨((-11983003 : Rat) / 16777216),((-10636763 : Rat) / 16777216)⟩),
  (node16,⟨((13487425 : Rat) / 33554432),((8558773 : Rat) / 16777216)⟩),
  (node17,⟨((16436885 : Rat) / 33554432),((10033505 : Rat) / 16777216)⟩),
  (node18,⟨((11742341 : Rat) / 16777216),((12974371 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-7379697 : Rat) / 16777216),((-2697305 : Rat) / 8388608)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((11624391 : Rat) / 67108864),((11425377 : Rat) / 33554432)⟩),
  (node23,⟨((5812195 : Rat) / 67108864),((11782421 : Rat) / 67108864)⟩),
  (node24,⟨((8054163 : Rat) / 1073741824),((4137321 : Rat) / 134217728)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((9429581 : Rat) / 16777216),((11838027 : Rat) / 16777216)⟩),
  (node27,⟨((2357395 : Rat) / 8388608),((6103983 : Rat) / 16777216)⟩),
  (node28,⟨((10599729 : Rat) / 134217728),((8883145 : Rat) / 67108864)⟩),
  (node29,⟨((5803249 : Rat) / 67108864),((10951807 : Rat) / 67108864)⟩),
  (node31,⟨((10986481 : Rat) / 134217728),((7533391 : Rat) / 67108864)⟩),
  (node32,⟨((7194445 : Rat) / 1073741824),((13530727 : Rat) / 1073741824)⟩),
  (node33,⟨((12505803 : Rat) / 134217728),((5898739 : Rat) / 33554432)⟩),
  (node34,⟨((1280297 : Rat) / 4194304),((14068719 : Rat) / 33554432)⟩),
  (node35,⟨((433197 : Rat) / 2097152),((4824961 : Rat) / 8388608)⟩),
  (node36,⟨((1405619 : Rat) / 2097152),((9998447 : Rat) / 8388608)⟩),
  (node37,⟨((6550793 : Rat) / 33554432),((6169923 : Rat) / 16777216)⟩),
]
private noncomputable def leaf4F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((433197 : Rat) / 2097152),((4824961 : Rat) / 8388608)⟩),
  (node40,⟨((11744351 : Rat) / 67108864),((8268193 : Rat) / 16777216)⟩),
  (node25,⟨((6550793 : Rat) / 33554432),((6169923 : Rat) / 16777216)⟩),
  (node41,⟨((6755505 : Rat) / 67108864),((13111087 : Rat) / 67108864)⟩),
  (node42,⟨((9249927 : Rat) / 33554432),((5772983 : Rat) / 8388608)⟩),
  (node43,⟨((10199683 : Rat) / 134217728),((62077 : Rat) / 131072)⟩),
  (node44,⟨((8831359 : Rat) / 16777216),((15502257 : Rat) / 16777216)⟩),
  (node45,⟨((9803247 : Rat) / 8388608),((8836677 : Rat) / 4194304)⟩),
  (node46,⟨((-9284747 : Rat) / 8388608),((-11317111 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf4R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((433197 : Rat) / 2097152),((4824961 : Rat) / 8388608)⟩),
  (node40,⟨((11744351 : Rat) / 67108864),((8268193 : Rat) / 16777216)⟩),
  (node25,⟨((6550793 : Rat) / 33554432),((6169923 : Rat) / 16777216)⟩),
  (node41,⟨((6755505 : Rat) / 67108864),((13111087 : Rat) / 67108864)⟩),
  (node42,⟨((9249927 : Rat) / 33554432),((5772983 : Rat) / 8388608)⟩),
  (node63,⟨((4624963 : Rat) / 8388608),((11545967 : Rat) / 8388608)⟩),
  (node64,⟨((7223409 : Rat) / 67108864),((1061525 : Rat) / 2097152)⟩),
  (node65,⟨((-14214089 : Rat) / 33554432),((-10147327 : Rat) / 1073741824)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node15,⟨((-12440773 : Rat) / 16777216),((-694225 : Rat) / 1048576)⟩),
  (node16,⟨((14707895 : Rat) / 33554432),((9225181 : Rat) / 16777216)⟩),
  (node17,⟨((15104069 : Rat) / 33554432),((9423269 : Rat) / 16777216)⟩),
  (node18,⟨((5628101 : Rat) / 8388608),((12573633 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-7151761 : Rat) / 16777216),((-2585635 : Rat) / 8388608)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((12536135 : Rat) / 67108864),((11872057 : Rat) / 33554432)⟩),
  (node23,⟨((6268067 : Rat) / 67108864),((3060765 : Rat) / 16777216)⟩),
  (node24,⟨((4683573 : Rat) / 536870912),((8934291 : Rat) / 268435456)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((9039191 : Rat) / 16777216),((11472387 : Rat) / 16777216)⟩),
  (node27,⟨((4519595 : Rat) / 16777216),((2957725 : Rat) / 8388608)⟩),
  (node28,⟨((9740227 : Rat) / 134217728),((4171437 : Rat) / 33554432)⟩),
  (node29,⟨((10911119 : Rat) / 134217728),((165257 : Rat) / 1048576)⟩),
  (node31,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node32,⟨((6395055 : Rat) / 2147483648),((7611039 : Rat) / 1073741824)⟩),
  (node33,⟨((11310809 : Rat) / 134217728),((11052139 : Rat) / 67108864)⟩),
  (node34,⟨((9740735 : Rat) / 33554432),((6808527 : Rat) / 16777216)⟩),
  (node35,⟨((241335 : Rat) / 1048576),((10543583 : Rat) / 16777216)⟩),
  (node36,⟨((11136947 : Rat) / 16777216),((2547159 : Rat) / 2097152)⟩),
  (node37,⟨((282003 : Rat) / 2097152),((2432877 : Rat) / 8388608)⟩),
]
private noncomputable def leaf5F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((241335 : Rat) / 1048576),((10543583 : Rat) / 16777216)⟩),
  (node40,⟨((13085607 : Rat) / 67108864),((9033895 : Rat) / 16777216)⟩),
  (node25,⟨((282003 : Rat) / 2097152),((2432877 : Rat) / 8388608)⟩),
  (node41,⟨((4653049 : Rat) / 67108864),((646233 : Rat) / 4194304)⟩),
  (node42,⟨((8869327 : Rat) / 33554432),((2904707 : Rat) / 4194304)⟩),
  (node43,⟨((9377593 : Rat) / 134217728),((16092917 : Rat) / 33554432)⟩),
  (node44,⟨((8730757 : Rat) / 16777216),((7802509 : Rat) / 8388608)⟩),
  (node45,⟨((9691573 : Rat) / 8388608),((4447627 : Rat) / 2097152)⟩),
  (node46,⟨((-9401901 : Rat) / 8388608),((-10423719 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf5R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((241335 : Rat) / 1048576),((10543583 : Rat) / 16777216)⟩),
  (node40,⟨((13085607 : Rat) / 67108864),((9033895 : Rat) / 16777216)⟩),
  (node25,⟨((282003 : Rat) / 2097152),((2432877 : Rat) / 8388608)⟩),
  (node41,⟨((4653049 : Rat) / 67108864),((646233 : Rat) / 4194304)⟩),
  (node42,⟨((8869327 : Rat) / 33554432),((2904707 : Rat) / 4194304)⟩),
  (node63,⟨((4434663 : Rat) / 8388608),((11618829 : Rat) / 8388608)⟩),
  (node64,⟨((4770615 : Rat) / 67108864),((3369711 : Rat) / 8388608)⟩),
  (node65,⟨((-15440485 : Rat) / 33554432),((-15290639 : Rat) / 134217728)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-2927563 : Rat) / 8388608),((-16001361 : Rat) / 67108864)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((8861337 : Rat) / 33554432),((14213917 : Rat) / 33554432)⟩),
  (node23,⟨((1107667 : Rat) / 8388608),((14658103 : Rat) / 67108864)⟩),
  (node24,⟨((9360703 : Rat) / 536870912),((6403327 : Rat) / 134217728)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((9111803 : Rat) / 16777216),((5819865 : Rat) / 8388608)⟩),
  (node27,⟨((4555901 : Rat) / 16777216),((12003473 : Rat) / 33554432)⟩),
  (node28,⟨((9897343 : Rat) / 134217728),((8588039 : Rat) / 67108864)⟩),
  (node29,⟨((6118759 : Rat) / 67108864),((11789703 : Rat) / 67108864)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((12337439 : Rat) / 134217728),((6000561 : Rat) / 33554432)⟩),
  (node34,⟨((2543299 : Rat) / 8388608),((14189625 : Rat) / 33554432)⟩),
  (node35,⟨((10477269 : Rat) / 33554432),((3021693 : Rat) / 4194304)⟩),
  (node36,⟨((10773409 : Rat) / 16777216),((4948909 : Rat) / 4194304)⟩),
  (node37,⟨((8659945 : Rat) / 134217728),((12423773 : Rat) / 67108864)⟩),
]
private noncomputable def leaf6F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((10477269 : Rat) / 33554432),((3021693 : Rat) / 4194304)⟩),
  (node40,⟨((4438249 : Rat) / 16777216),((5178061 : Rat) / 8388608)⟩),
  (node25,⟨((8659945 : Rat) / 134217728),((12423773 : Rat) / 67108864)⟩),
  (node41,⟨((8930567 : Rat) / 268435456),((3300065 : Rat) / 33554432)⟩),
  (node42,⟨((4996409 : Rat) / 16777216),((12006155 : Rat) / 16777216)⟩),
  (node43,⟨((11903811 : Rat) / 134217728),((8591877 : Rat) / 16777216)⟩),
  (node44,⟨((16370677 : Rat) / 33554432),((15289241 : Rat) / 16777216)⟩),
  (node45,⟨((2271533 : Rat) / 2097152),((8715253 : Rat) / 4194304)⟩),
  (node46,⟨((-9041899 : Rat) / 8388608),((-11160383 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf6R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((10477269 : Rat) / 33554432),((3021693 : Rat) / 4194304)⟩),
  (node40,⟨((4438249 : Rat) / 16777216),((5178061 : Rat) / 8388608)⟩),
  (node25,⟨((8659945 : Rat) / 134217728),((12423773 : Rat) / 67108864)⟩),
  (node41,⟨((8930567 : Rat) / 268435456),((3300065 : Rat) / 33554432)⟩),
  (node42,⟨((4996409 : Rat) / 16777216),((12006155 : Rat) / 16777216)⟩),
  (node63,⟨((9992817 : Rat) / 16777216),((3001539 : Rat) / 2097152)⟩),
  (node64,⟨((10316043 : Rat) / 268435456),((8890735 : Rat) / 33554432)⟩),
  (node65,⟨((-516759 : Rat) / 1048576),((-525673 : Rat) / 2097152)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node20,⟨((-11259723 : Rat) / 33554432),((-1892865 : Rat) / 8388608)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((4655933 : Rat) / 16777216),((14643137 : Rat) / 33554432)⟩),
  (node23,⟨((9311865 : Rat) / 67108864),((235949 : Rat) / 1048576)⟩),
  (node24,⟨((10336735 : Rat) / 536870912),((13591781 : Rat) / 268435456)⟩),
  (node25,⟨((14248919 : Rat) / 16777216),((16083929 : Rat) / 16777216)⟩),
  (node26,⟨((8622973 : Rat) / 16777216),((5595957 : Rat) / 8388608)⟩),
  (node27,⟨((2155743 : Rat) / 8388608),((5770831 : Rat) / 16777216)⟩),
  (node28,⟨((8863883 : Rat) / 134217728),((7939933 : Rat) / 67108864)⟩),
  (node29,⟨((5724033 : Rat) / 67108864),((11337879 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((11448065 : Rat) / 134217728),((11390735 : Rat) / 67108864)⟩),
  (node34,⟨((9799659 : Rat) / 33554432),((3456017 : Rat) / 8388608)⟩),
  (node35,⟨((11301097 : Rat) / 33554432),((6463193 : Rat) / 8388608)⟩),
  (node36,⟨((10465041 : Rat) / 16777216),((4939891 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6448679 : Rat) / 67108864)⟩),
]
private noncomputable def leaf7F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((11301097 : Rat) / 33554432),((6463193 : Rat) / 8388608)⟩),
  (node40,⟨((4787229 : Rat) / 16777216),((11075515 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6448679 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((3425861 : Rat) / 67108864)⟩),
  (node42,⟨((9574457 : Rat) / 33554432),((11931981 : Rat) / 16777216)⟩),
  (node43,⟨((5463971 : Rat) / 67108864),((2121511 : Rat) / 4194304)⟩),
  (node44,⟨((16582343 : Rat) / 33554432),((1926403 : Rat) / 2097152)⟩),
  (node45,⟨((2300903 : Rat) / 2097152),((4392393 : Rat) / 2097152)⟩),
  (node46,⟨((-9180965 : Rat) / 8388608),((-13040063 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf7R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((11301097 : Rat) / 33554432),((6463193 : Rat) / 8388608)⟩),
  (node40,⟨((4787229 : Rat) / 16777216),((11075515 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((6448679 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((3425861 : Rat) / 67108864)⟩),
  (node42,⟨((9574457 : Rat) / 33554432),((11931981 : Rat) / 16777216)⟩),
  (node63,⟨((1196807 : Rat) / 2097152),((5965991 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((4586311 : Rat) / 33554432)⟩),
  (node65,⟨((-8912897 : Rat) / 16777216),((-1589399 : Rat) / 4194304)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-6905941 : Rat) / 16777216),((-2464437 : Rat) / 8388608)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((13519415 : Rat) / 67108864),((12356849 : Rat) / 33554432)⟩),
  (node23,⟨((6759707 : Rat) / 67108864),((6371501 : Rat) / 33554432)⟩),
  (node24,⟨((10894211 : Rat) / 1073741824),((2363 : Rat) / 65536)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((8615491 : Rat) / 16777216),((5539029 : Rat) / 8388608)⟩),
  (node27,⟨((4307745 : Rat) / 16777216),((1428031 : Rat) / 4194304)⟩),
  (node28,⟨((8848507 : Rat) / 134217728),((972401 : Rat) / 8388608)⟩),
  (node29,⟨((5105141 : Rat) / 67108864),((10198921 : Rat) / 67108864)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((10310203 : Rat) / 134217728),((2602585 : Rat) / 16777216)⟩),
  (node34,⟨((9299905 : Rat) / 33554432),((13215769 : Rat) / 33554432)⟩),
  (node35,⟨((4290671 : Rat) / 16777216),((5747159 : Rat) / 8388608)⟩),
  (node36,⟨((5468615 : Rat) / 8388608),((10304789 : Rat) / 8388608)⟩),
  (node37,⟨((1162261 : Rat) / 16777216),((13590405 : Rat) / 67108864)⟩),
]
private noncomputable def leaf8F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((4290671 : Rat) / 16777216),((5747159 : Rat) / 8388608)⟩),
  (node40,⟨((7270241 : Rat) / 33554432),((9848499 : Rat) / 16777216)⟩),
  (node25,⟨((1162261 : Rat) / 16777216),((13590405 : Rat) / 67108864)⟩),
  (node41,⟨((2397163 : Rat) / 67108864),((7219903 : Rat) / 67108864)⟩),
  (node42,⟨((8468821 : Rat) / 33554432),((2913369 : Rat) / 4194304)⟩),
  (node43,⟨((1068725 : Rat) / 16777216),((1011815 : Rat) / 2097152)⟩),
  (node44,⟨((8682695 : Rat) / 16777216),((3927123 : Rat) / 4194304)⟩),
  (node45,⟨((4819111 : Rat) / 4194304),((2238559 : Rat) / 1048576)⟩),
  (node46,⟨((-9519865 : Rat) / 8388608),((-9996911 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf8R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((4290671 : Rat) / 16777216),((5747159 : Rat) / 8388608)⟩),
  (node40,⟨((7270241 : Rat) / 33554432),((9848499 : Rat) / 16777216)⟩),
  (node25,⟨((1162261 : Rat) / 16777216),((13590405 : Rat) / 67108864)⟩),
  (node41,⟨((2397163 : Rat) / 67108864),((7219903 : Rat) / 67108864)⟩),
  (node42,⟨((8468821 : Rat) / 33554432),((2913369 : Rat) / 4194304)⟩),
  (node63,⟨((2117205 : Rat) / 4194304),((11653477 : Rat) / 8388608)⟩),
  (node64,⟨((9386995 : Rat) / 268435456),((9439915 : Rat) / 33554432)⟩),
  (node65,⟨((-16652419 : Rat) / 33554432),((-15723177 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node20,⟨((-830031 : Rat) / 2097152),((-9328899 : Rat) / 33554432)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((14582187 : Rat) / 67108864),((6442849 : Rat) / 16777216)⟩),
  (node23,⟨((7291093 : Rat) / 67108864),((13288377 : Rat) / 67108864)⟩),
  (node24,⟨((3168585 : Rat) / 268435456),((10525047 : Rat) / 268435456)⟩),
  (node25,⟨((13472793 : Rat) / 16777216),((15307803 : Rat) / 16777216)⟩),
  (node26,⟨((1019161 : Rat) / 2097152),((10651851 : Rat) / 16777216)⟩),
  (node27,⟨((16306575 : Rat) / 67108864),((5492361 : Rat) / 16777216)⟩),
  (node28,⟨((990571 : Rat) / 16777216),((14384285 : Rat) / 134217728)⟩),
  (node29,⟨((9508859 : Rat) / 134217728),((9823405 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((4754429 : Rat) / 67108864),((9876261 : Rat) / 67108864)⟩),
  (node34,⟨((8931185 : Rat) / 33554432),((12872303 : Rat) / 33554432)⟩),
  (node35,⟨((2375725 : Rat) / 8388608),((12481099 : Rat) / 16777216)⟩),
  (node36,⟨((1328331 : Rat) / 2097152),((10317393 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14151505 : Rat) / 134217728)⟩),
]
private noncomputable def leaf9F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((2375725 : Rat) / 8388608),((12481099 : Rat) / 16777216)⟩),
  (node40,⟨((8050999 : Rat) / 33554432),((10693987 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14151505 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15035975 : Rat) / 268435456)⟩),
  (node42,⟨((16101997 : Rat) / 67108864),((1454217 : Rat) / 2097152)⟩),
  (node43,⟨((60367 : Rat) / 1048576),((16134241 : Rat) / 33554432)⟩),
  (node44,⟨((8710095 : Rat) / 16777216),((15811345 : Rat) / 16777216)⟩),
  (node45,⟨((4834319 : Rat) / 4194304),((9012865 : Rat) / 4194304)⟩),
  (node46,⟨((-9637123 : Rat) / 8388608),((-10240239 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf9R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((2375725 : Rat) / 8388608),((12481099 : Rat) / 16777216)⟩),
  (node40,⟨((8050999 : Rat) / 33554432),((10693987 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((14151505 : Rat) / 134217728)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15035975 : Rat) / 268435456)⟩),
  (node42,⟨((16101997 : Rat) / 67108864),((1454217 : Rat) / 2097152)⟩),
  (node63,⟨((4025499 : Rat) / 8388608),((11633737 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9813005 : Rat) / 67108864)⟩),
  (node65,⟨((-8912897 : Rat) / 16777216),((-12395001 : Rat) / 33554432)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node15,⟨((-12440773 : Rat) / 16777216),((-694225 : Rat) / 1048576)⟩),
  (node16,⟨((14707895 : Rat) / 33554432),((9225181 : Rat) / 16777216)⟩),
  (node17,⟨((15104069 : Rat) / 33554432),((9423269 : Rat) / 16777216)⟩),
  (node18,⟨((5628101 : Rat) / 8388608),((12573633 : Rat) / 16777216)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-16355453 : Rat) / 33554432),((-6089737 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((8432273 : Rat) / 67108864),((10035123 : Rat) / 33554432)⟩),
  (node23,⟨((527017 : Rat) / 8388608),((5174361 : Rat) / 33554432)⟩),
  (node24,⟨((4238081 : Rat) / 1073741824),((12766845 : Rat) / 536870912)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((8425491 : Rat) / 16777216),((10786859 : Rat) / 16777216)⟩),
  (node27,⟨((4212745 : Rat) / 16777216),((11123949 : Rat) / 33554432)⟩),
  (node28,⟨((8462533 : Rat) / 134217728),((7375613 : Rat) / 67108864)⟩),
  (node29,⟨((2248073 : Rat) / 33554432),((4485735 : Rat) / 33554432)⟩),
  (node31,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node32,⟨((6395055 : Rat) / 2147483648),((7611039 : Rat) / 1073741824)⟩),
  (node33,⟨((4695991 : Rat) / 67108864),((9447161 : Rat) / 67108864)⟩),
  (node34,⟨((8876127 : Rat) / 33554432),((12589563 : Rat) / 33554432)⟩),
  (node35,⟨((351159 : Rat) / 2097152),((9780323 : Rat) / 16777216)⟩),
  (node36,⟨((5614025 : Rat) / 8388608),((10512971 : Rat) / 8388608)⟩),
  (node37,⟨((4880297 : Rat) / 33554432),((10679437 : Rat) / 33554432)⟩),
]
private noncomputable def leaf10F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((351159 : Rat) / 2097152),((9780323 : Rat) / 16777216)⟩),
  (node40,⟨((2380057 : Rat) / 16777216),((16759845 : Rat) / 33554432)⟩),
  (node25,⟨((4880297 : Rat) / 33554432),((10679437 : Rat) / 33554432)⟩),
  (node41,⟨((2516403 : Rat) / 33554432),((11346903 : Rat) / 67108864)⟩),
  (node42,⟨((14553033 : Rat) / 67108864),((11216649 : Rat) / 16777216)⟩),
  (node43,⟨((12623713 : Rat) / 268435456),((14998105 : Rat) / 33554432)⟩),
  (node44,⟨((9278163 : Rat) / 16777216),((15988235 : Rat) / 16777216)⟩),
  (node45,⟨((10299221 : Rat) / 8388608),((9113697 : Rat) / 4194304)⟩),
  (node46,⟨((-9838787 : Rat) / 8388608),((-15284903 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf10R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((351159 : Rat) / 2097152),((9780323 : Rat) / 16777216)⟩),
  (node40,⟨((2380057 : Rat) / 16777216),((16759845 : Rat) / 33554432)⟩),
  (node25,⟨((4880297 : Rat) / 33554432),((10679437 : Rat) / 33554432)⟩),
  (node41,⟨((2516403 : Rat) / 33554432),((11346903 : Rat) / 67108864)⟩),
  (node42,⟨((14553033 : Rat) / 67108864),((11216649 : Rat) / 16777216)⟩),
  (node63,⟨((1819129 : Rat) / 4194304),((5608325 : Rat) / 4194304)⟩),
  (node64,⟨((4233307 : Rat) / 67108864),((14279785 : Rat) / 33554432)⟩),
  (node65,⟨((-15709139 : Rat) / 33554432),((-12086875 : Rat) / 134217728)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node15,⟨((-12440773 : Rat) / 16777216),((-694225 : Rat) / 1048576)⟩),
  (node16,⟨((14707895 : Rat) / 33554432),((9225181 : Rat) / 16777216)⟩),
  (node17,⟨((15104069 : Rat) / 33554432),((9423269 : Rat) / 16777216)⟩),
  (node18,⟨((5628101 : Rat) / 8388608),((12573633 : Rat) / 16777216)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-4565779 : Rat) / 8388608),((-6943629 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((9233895 : Rat) / 134217728),((16654677 : Rat) / 67108864)⟩),
  (node23,⟨((4616947 : Rat) / 134217728),((8587569 : Rat) / 67108864)⟩),
  (node24,⟨((10164355 : Rat) / 8589934592),((4395625 : Rat) / 268435456)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((7724721 : Rat) / 16777216),((5002035 : Rat) / 8388608)⟩),
  (node27,⟨((15449441 : Rat) / 67108864),((5158349 : Rat) / 16777216)⟩),
  (node28,⟨((14226747 : Rat) / 268435456),((12687953 : Rat) / 134217728)⟩),
  (node29,⟨((7272191 : Rat) / 134217728),((14885767 : Rat) / 134217728)⟩),
  (node31,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node32,⟨((6395055 : Rat) / 2147483648),((7611039 : Rat) / 1073741824)⟩),
  (node33,⟨((15343763 : Rat) / 268435456),((3959287 : Rat) / 33554432)⟩),
  (node34,⟨((2005561 : Rat) / 8388608),((11526129 : Rat) / 33554432)⟩),
  (node35,⟨((1680085 : Rat) / 16777216),((1122469 : Rat) / 2097152)⟩),
  (node36,⟨((2810989 : Rat) / 4194304),((1348481 : Rat) / 1048576)⟩),
  (node37,⟨((10661135 : Rat) / 67108864),((5908075 : Rat) / 16777216)⟩),
]
private noncomputable def leaf11F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((1680085 : Rat) / 16777216),((1122469 : Rat) / 2097152)⟩),
  (node40,⟨((11387145 : Rat) / 134217728),((15387963 : Rat) / 33554432)⟩),
  (node25,⟨((10661135 : Rat) / 67108864),((5908075 : Rat) / 16777216)⟩),
  (node41,⟨((5497147 : Rat) / 67108864),((3138665 : Rat) / 16777216)⟩),
  (node42,⟨((11190719 : Rat) / 67108864),((10832647 : Rat) / 16777216)⟩),
  (node43,⟨((1866105 : Rat) / 67108864),((13988763 : Rat) / 33554432)⟩),
  (node44,⟨((9782833 : Rat) / 16777216),((16310691 : Rat) / 16777216)⟩),
  (node45,⟨((5429715 : Rat) / 4194304),((9297505 : Rat) / 4194304)⟩),
  (node46,⟨((-10206403 : Rat) / 8388608),((-9883287 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf11R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((1680085 : Rat) / 16777216),((1122469 : Rat) / 2097152)⟩),
  (node40,⟨((11387145 : Rat) / 134217728),((15387963 : Rat) / 33554432)⟩),
  (node25,⟨((10661135 : Rat) / 67108864),((5908075 : Rat) / 16777216)⟩),
  (node41,⟨((5497147 : Rat) / 67108864),((3138665 : Rat) / 16777216)⟩),
  (node42,⟨((11190719 : Rat) / 67108864),((10832647 : Rat) / 16777216)⟩),
  (node63,⟨((5595359 : Rat) / 16777216),((1354081 : Rat) / 1048576)⟩),
  (node64,⟨((14222353 : Rat) / 268435456),((15258813 : Rat) / 33554432)⟩),
  (node65,⟨((-16047999 : Rat) / 33554432),((-16341527 : Rat) / 268435456)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-15793283 : Rat) / 33554432),((-5804289 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((9556613 : Rat) / 67108864),((10606019 : Rat) / 33554432)⟩),
  (node23,⟨((2389153 : Rat) / 33554432),((5468729 : Rat) / 33554432)⟩),
  (node24,⟨((2721811 : Rat) / 536870912),((445649 : Rat) / 16777216)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((4015279 : Rat) / 8388608),((10416093 : Rat) / 16777216)⟩),
  (node27,⟨((16061115 : Rat) / 67108864),((10741597 : Rat) / 33554432)⟩),
  (node28,⟨((7687789 : Rat) / 134217728),((3438649 : Rat) / 33554432)⟩),
  (node29,⟨((16736483 : Rat) / 268435456),((8659895 : Rat) / 67108864)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((8468163 : Rat) / 134217728),((4435657 : Rat) / 33554432)⟩),
  (node34,⟨((8428291 : Rat) / 33554432),((12199835 : Rat) / 33554432)⟩),
  (node35,⟨((13142253 : Rat) / 67108864),((10885963 : Rat) / 16777216)⟩),
  (node36,⟨((11043623 : Rat) / 16777216),((668189 : Rat) / 524288)⟩),
  (node37,⟨((10072381 : Rat) / 134217728),((3748965 : Rat) / 16777216)⟩),
]
private noncomputable def leaf12F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((13142253 : Rat) / 67108864),((10885963 : Rat) / 16777216)⟩),
  (node40,⟨((11134313 : Rat) / 67108864),((9327251 : Rat) / 16777216)⟩),
  (node25,⟨((10072381 : Rat) / 134217728),((3748965 : Rat) / 16777216)⟩),
  (node41,⟨((5193571 : Rat) / 134217728),((7966551 : Rat) / 67108864)⟩),
  (node42,⟨((13731097 : Rat) / 67108864),((5659445 : Rat) / 8388608)⟩),
  (node43,⟨((11238039 : Rat) / 268435456),((7636385 : Rat) / 16777216)⟩),
  (node44,⟨((4570415 : Rat) / 8388608),((2009355 : Rat) / 2097152)⟩),
  (node45,⟨((10146775 : Rat) / 8388608),((1145383 : Rat) / 524288)⟩),
  (node46,⟨((-9937521 : Rat) / 8388608),((-14065335 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf12R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((13142253 : Rat) / 67108864),((10885963 : Rat) / 16777216)⟩),
  (node40,⟨((11134313 : Rat) / 67108864),((9327251 : Rat) / 16777216)⟩),
  (node25,⟨((10072381 : Rat) / 134217728),((3748965 : Rat) / 16777216)⟩),
  (node41,⟨((5193571 : Rat) / 134217728),((7966551 : Rat) / 67108864)⟩),
  (node42,⟨((13731097 : Rat) / 67108864),((5659445 : Rat) / 8388608)⟩),
  (node63,⟨((1716387 : Rat) / 4194304),((11318891 : Rat) / 8388608)⟩),
  (node64,⟨((4121805 : Rat) / 134217728),((10117085 : Rat) / 33554432)⟩),
  (node65,⟨((-8397671 : Rat) / 16777216),((-14368837 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-10911681 : Rat) / 16777216),((-9076671 : Rat) / 16777216)⟩),
  (node20,⟨((-15185667 : Rat) / 33554432),((-10985801 : Rat) / 33554432)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((10771845 : Rat) / 67108864),((2807199 : Rat) / 8388608)⟩),
  (node23,⟨((2692961 : Rat) / 33554432),((11579697 : Rat) / 67108864)⟩),
  (node24,⟨((6916083 : Rat) / 1073741824),((15984701 : Rat) / 536870912)⟩),
  (node25,⟨((12558081 : Rat) / 16777216),((14393091 : Rat) / 16777216)⟩),
  (node26,⟨((15199469 : Rat) / 33554432),((5007677 : Rat) / 8388608)⟩),
  (node27,⟨((3799867 : Rat) / 16777216),((10328335 : Rat) / 33554432)⟩),
  (node28,⟨((3442523 : Rat) / 67108864),((12716593 : Rat) / 134217728)⟩),
  (node29,⟨((1937389 : Rat) / 33554432),((16712769 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((15499111 : Rat) / 268435456),((1051155 : Rat) / 8388608)⟩),
  (node34,⟨((16125505 : Rat) / 67108864),((1484733 : Rat) / 4194304)⟩),
  (node35,⟨((15214985 : Rat) / 67108864),((3011923 : Rat) / 4194304)⟩),
  (node36,⟨((10734451 : Rat) / 16777216),((2686439 : Rat) / 2097152)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1959469 : Rat) / 16777216)⟩),
]
private noncomputable def leaf13F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((15214985 : Rat) / 67108864),((3011923 : Rat) / 4194304)⟩),
  (node40,⟨((6445181 : Rat) / 33554432),((5161319 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1959469 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((16655487 : Rat) / 268435456)⟩),
  (node42,⟨((12890361 : Rat) / 67108864),((11363607 : Rat) / 16777216)⟩),
  (node43,⟨((9903991 : Rat) / 268435456),((15393683 : Rat) / 33554432)⟩),
  (node44,⟨((9080373 : Rat) / 16777216),((8079109 : Rat) / 8388608)⟩),
  (node45,⟨((10079665 : Rat) / 8388608),((287831 : Rat) / 131072)⟩),
  (node46,⟨((-10032577 : Rat) / 8388608),((-13528455 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf13R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((15214985 : Rat) / 67108864),((3011923 : Rat) / 4194304)⟩),
  (node40,⟨((6445181 : Rat) / 33554432),((5161319 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((1959469 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((16655487 : Rat) / 268435456)⟩),
  (node42,⟨((12890361 : Rat) / 67108864),((11363607 : Rat) / 16777216)⟩),
  (node63,⟨((1611295 : Rat) / 4194304),((1420451 : Rat) / 1048576)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((10617561 : Rat) / 67108864)⟩),
  (node65,⟨((-8912897 : Rat) / 16777216),((-11992723 : Rat) / 33554432)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-1102211 : Rat) / 2097152),((-13236311 : Rat) / 33554432)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((11744855 : Rat) / 134217728),((4489143 : Rat) / 16777216)⟩),
  (node23,⟨((5872427 : Rat) / 134217728),((4629429 : Rat) / 33554432)⟩),
  (node24,⟨((16443919 : Rat) / 8589934592),((5109695 : Rat) / 268435456)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((7362635 : Rat) / 16777216),((4830105 : Rat) / 8388608)⟩),
  (node27,⟨((14725269 : Rat) / 67108864),((9962093 : Rat) / 33554432)⟩),
  (node28,⟨((6462143 : Rat) / 134217728),((2957681 : Rat) / 33554432)⟩),
  (node29,⟨((13438157 : Rat) / 268435456),((14385573 : Rat) / 134217728)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((13638001 : Rat) / 268435456),((7404205 : Rat) / 67108864)⟩),
  (node34,⟨((15126389 : Rat) / 67108864),((11145491 : Rat) / 33554432)⟩),
  (node35,⟨((8839715 : Rat) / 67108864),((5134665 : Rat) / 8388608)⟩),
  (node36,⟨((346341 : Rat) / 524288),((11049313 : Rat) / 8388608)⟩),
  (node37,⟨((11025211 : Rat) / 134217728),((8355561 : Rat) / 33554432)⟩),
]
private noncomputable def leaf14F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((8839715 : Rat) / 67108864),((5134665 : Rat) / 8388608)⟩),
  (node40,⟨((14978277 : Rat) / 134217728),((8798911 : Rat) / 16777216)⟩),
  (node25,⟨((11025211 : Rat) / 134217728),((8355561 : Rat) / 33554432)⟩),
  (node41,⟨((2842437 : Rat) / 67108864),((8877785 : Rat) / 67108864)⟩),
  (node42,⟨((10331575 : Rat) / 67108864),((5509179 : Rat) / 8388608)⟩),
  (node43,⟨((6362285 : Rat) / 268435456),((14472511 : Rat) / 33554432)⟩),
  (node44,⟨((9540959 : Rat) / 16777216),((8189787 : Rat) / 8388608)⟩),
  (node45,⟨((5295469 : Rat) / 4194304),((4668385 : Rat) / 2097152)⟩),
  (node46,⟨((-10284933 : Rat) / 8388608),((-8809319 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf14R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((8839715 : Rat) / 67108864),((5134665 : Rat) / 8388608)⟩),
  (node40,⟨((14978277 : Rat) / 134217728),((8798911 : Rat) / 16777216)⟩),
  (node25,⟨((11025211 : Rat) / 134217728),((8355561 : Rat) / 33554432)⟩),
  (node41,⟨((2842437 : Rat) / 67108864),((8877785 : Rat) / 67108864)⟩),
  (node42,⟨((10331575 : Rat) / 67108864),((5509179 : Rat) / 8388608)⟩),
  (node63,⟨((5165787 : Rat) / 16777216),((11018359 : Rat) / 8388608)⟩),
  (node64,⟨((13578865 : Rat) / 536870912),((10974953 : Rat) / 33554432)⟩),
  (node65,⟨((-8488557 : Rat) / 16777216),((-12653101 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node20,⟨((-8478445 : Rat) / 16777216),((-6263105 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((14458799 : Rat) / 134217728),((9688387 : Rat) / 33554432)⟩),
  (node23,⟨((7229399 : Rat) / 134217728),((4995575 : Rat) / 33554432)⟩),
  (node24,⟨((6230379 : Rat) / 2147483648),((11899839 : Rat) / 536870912)⟩),
  (node25,⟨((1439199 : Rat) / 2097152),((6674301 : Rat) / 8388608)⟩),
  (node26,⟨((13935289 : Rat) / 33554432),((1161069 : Rat) / 2097152)⟩),
  (node27,⟨((1741911 : Rat) / 8388608),((2394705 : Rat) / 8388608)⟩),
  (node28,⟨((11574759 : Rat) / 268435456),((10937905 : Rat) / 134217728)⟩),
  (node29,⟨((12353555 : Rat) / 268435456),((6956433 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((6176777 : Rat) / 134217728),((876161 : Rat) / 8388608)⟩),
  (node34,⟨((14396465 : Rat) / 67108864),((5422093 : Rat) / 16777216)⟩),
  (node35,⟨((5592359 : Rat) / 33554432),((5821697 : Rat) / 8388608)⟩),
  (node36,⟨((10779753 : Rat) / 16777216),((11162877 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8779219 : Rat) / 67108864)⟩),
]
private noncomputable def leaf15F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((5592359 : Rat) / 33554432),((5821697 : Rat) / 8388608)⟩),
  (node40,⟨((2368965 : Rat) / 16777216),((9976229 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8779219 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9327921 : Rat) / 134217728)⟩),
  (node42,⟨((9475859 : Rat) / 67108864),((2785555 : Rat) / 4194304)⟩),
  (node43,⟨((2676007 : Rat) / 134217728),((14799723 : Rat) / 33554432)⟩),
  (node44,⟨((9377353 : Rat) / 16777216),((4110679 : Rat) / 4194304)⟩),
  (node45,⟨((10409327 : Rat) / 8388608),((9372763 : Rat) / 4194304)⟩),
  (node46,⟨((-10356919 : Rat) / 8388608),((-16165751 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf15R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((5592359 : Rat) / 33554432),((5821697 : Rat) / 8388608)⟩),
  (node40,⟨((2368965 : Rat) / 16777216),((9976229 : Rat) / 16777216)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8779219 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((9327921 : Rat) / 134217728)⟩),
  (node42,⟨((9475859 : Rat) / 67108864),((2785555 : Rat) / 4194304)⟩),
  (node63,⟨((4737929 : Rat) / 16777216),((11142221 : Rat) / 8388608)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((5830527 : Rat) / 33554432)⟩),
  (node65,⟨((-8912897 : Rat) / 16777216),((-89617 : Rat) / 262144)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node15,⟨((-12440773 : Rat) / 16777216),((-694225 : Rat) / 1048576)⟩),
  (node16,⟨((14707895 : Rat) / 33554432),((9225181 : Rat) / 16777216)⟩),
  (node17,⟨((15104069 : Rat) / 33554432),((9423269 : Rat) / 16777216)⟩),
  (node18,⟨((5628101 : Rat) / 8388608),((12573633 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-5002035 : Rat) / 8388608),((-7724721 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((9015199 : Rat) / 536870912),((13530309 : Rat) / 67108864)⟩),
  (node23,⟨((4507599 : Rat) / 536870912),((3488283 : Rat) / 33554432)⟩),
  (node24,⟨((4844295 : Rat) / 68719476736),((11604423 : Rat) / 1073741824)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((6943629 : Rat) / 16777216),((4565779 : Rat) / 8388608)⟩),
  (node27,⟨((13887257 : Rat) / 67108864),((1177115 : Rat) / 4194304)⟩),
  (node28,⟨((11495107 : Rat) / 268435456),((1321411 : Rat) / 16777216)⟩),
  (node29,⟨((11514029 : Rat) / 268435456),((6010921 : Rat) / 67108864)⟩),
  (node31,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node32,⟨((6395055 : Rat) / 2147483648),((7611039 : Rat) / 1073741824)⟩),
  (node33,⟨((6156705 : Rat) / 134217728),((12973223 : Rat) / 134217728)⟩),
  (node34,⟨((14373055 : Rat) / 67108864),((10432033 : Rat) / 33554432)⟩),
  (node35,⟨((14498603 : Rat) / 536870912),((1017941 : Rat) / 2097152)⟩),
  (node36,⟨((5583511 : Rat) / 8388608),((10992077 : Rat) / 8388608)⟩),
  (node37,⟨((2944815 : Rat) / 16777216),((13190243 : Rat) / 33554432)⟩),
]
private noncomputable def leaf16F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((14498603 : Rat) / 536870912),((1017941 : Rat) / 2097152)⟩),
  (node40,⟨((12283433 : Rat) / 536870912),((6977493 : Rat) / 16777216)⟩),
  (node25,⟨((2944815 : Rat) / 16777216),((13190243 : Rat) / 33554432)⟩),
  (node41,⟨((12147361 : Rat) / 134217728),((7007317 : Rat) / 33554432)⟩),
  (node42,⟨((7609109 : Rat) / 67108864),((10481153 : Rat) / 16777216)⟩),
  (node43,⟨((13804087 : Rat) / 1073741824),((6547843 : Rat) / 16777216)⟩),
  (node44,⟨((2557343 : Rat) / 4194304),((2070191 : Rat) / 2097152)⟩),
  (node45,⟨((11355111 : Rat) / 8388608),((1180061 : Rat) / 524288)⟩),
  (node46,⟨((-10492369 : Rat) / 8388608),((-11866011 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf16R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((14498603 : Rat) / 536870912),((1017941 : Rat) / 2097152)⟩),
  (node40,⟨((12283433 : Rat) / 536870912),((6977493 : Rat) / 16777216)⟩),
  (node25,⟨((2944815 : Rat) / 16777216),((13190243 : Rat) / 33554432)⟩),
  (node41,⟨((12147361 : Rat) / 134217728),((7007317 : Rat) / 33554432)⟩),
  (node42,⟨((7609109 : Rat) / 67108864),((10481153 : Rat) / 16777216)⟩),
  (node63,⟨((15218217 : Rat) / 67108864),((5240577 : Rat) / 4194304)⟩),
  (node64,⟨((667793 : Rat) / 16777216),((8240281 : Rat) / 16777216)⟩),
  (node65,⟨((-16490207 : Rat) / 33554432),((-13135071 : Rat) / 536870912)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-4830105 : Rat) / 8388608),((-7362635 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((10009359 : Rat) / 268435456),((14978653 : Rat) / 67108864)⟩),
  (node23,⟨((5004679 : Rat) / 268435456),((15446737 : Rat) / 134217728)⟩),
  (node24,⟨((5971625 : Rat) / 17179869184),((7110885 : Rat) / 536870912)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((13236311 : Rat) / 33554432),((1102211 : Rat) / 2097152)⟩),
  (node27,⟨((6618155 : Rat) / 33554432),((4546621 : Rat) / 16777216)⟩),
  (node28,⟨((10442727 : Rat) / 268435456),((9857065 : Rat) / 134217728)⟩),
  (node29,⟨((10536033 : Rat) / 268435456),((11634787 : Rat) / 134217728)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((10735877 : Rat) / 268435456),((1507203 : Rat) / 16777216)⟩),
  (node34,⟨((1677601 : Rat) / 8388608),((2514293 : Rat) / 8388608)⟩),
  (node35,⟨((16697451 : Rat) / 268435456),((9654907 : Rat) / 16777216)⟩),
  (node36,⟨((2760075 : Rat) / 4194304),((2841843 : Rat) / 2097152)⟩),
  (node37,⟨((3054571 : Rat) / 33554432),((9417427 : Rat) / 33554432)⟩),
]
private noncomputable def leaf17F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((16697451 : Rat) / 268435456),((9654907 : Rat) / 16777216)⟩),
  (node40,⟨((7073165 : Rat) / 134217728),((16544929 : Rat) / 33554432)⟩),
  (node25,⟨((3054571 : Rat) / 33554432),((9417427 : Rat) / 33554432)⟩),
  (node41,⟨((1575013 : Rat) / 33554432),((10006017 : Rat) / 67108864)⟩),
  (node42,⟨((417913 : Rat) / 4194304),((5386985 : Rat) / 8388608)⟩),
  (node43,⟨((10659867 : Rat) / 1073741824),((3459407 : Rat) / 8388608)⟩),
  (node44,⟨((9858401 : Rat) / 16777216),((16610657 : Rat) / 16777216)⟩),
  (node45,⟨((5471657 : Rat) / 4194304),((9468493 : Rat) / 4194304)⟩),
  (node46,⟨((-10548379 : Rat) / 8388608),((-10218823 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf17R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((16697451 : Rat) / 268435456),((9654907 : Rat) / 16777216)⟩),
  (node40,⟨((7073165 : Rat) / 134217728),((16544929 : Rat) / 33554432)⟩),
  (node25,⟨((3054571 : Rat) / 33554432),((9417427 : Rat) / 33554432)⟩),
  (node41,⟨((1575013 : Rat) / 33554432),((10006017 : Rat) / 67108864)⟩),
  (node42,⟨((417913 : Rat) / 4194304),((5386985 : Rat) / 8388608)⟩),
  (node63,⟨((13373215 : Rat) / 67108864),((10773971 : Rat) / 8388608)⟩),
  (node64,⟨((9739263 : Rat) / 536870912),((12095343 : Rat) / 33554432)⟩),
  (node65,⟨((-8608545 : Rat) / 16777216),((-10412321 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-1161069 : Rat) / 2097152),((-13935289 : Rat) / 33554432)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((15955887 : Rat) / 268435456),((16558615 : Rat) / 67108864)⟩),
  (node23,⟨((7977943 : Rat) / 268435456),((8538037 : Rat) / 67108864)⟩),
  (node24,⟨((15174763 : Rat) / 17179869184),((8690129 : Rat) / 536870912)⟩),
  (node25,⟨((10349385 : Rat) / 16777216),((12184395 : Rat) / 16777216)⟩),
  (node26,⟨((6263105 : Rat) / 16777216),((8478445 : Rat) / 16777216)⟩),
  (node27,⟨((12526209 : Rat) / 67108864),((8743397 : Rat) / 33554432)⟩),
  (node28,⟨((73065 : Rat) / 2097152),((1139149 : Rat) / 16777216)⟩),
  (node29,⟨((9589425 : Rat) / 268435456),((11285725 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((599339 : Rat) / 16777216),((11391435 : Rat) / 134217728)⟩),
  (node34,⟨((6341999 : Rat) / 33554432),((9775393 : Rat) / 33554432)⟩),
  (node35,⟨((855769 : Rat) / 8388608),((5646663 : Rat) / 8388608)⟩),
  (node36,⟨((5374589 : Rat) / 8388608),((11564957 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((4982251 : Rat) / 33554432)⟩),
]
private noncomputable def leaf18F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((855769 : Rat) / 8388608),((5646663 : Rat) / 8388608)⟩),
  (node40,⟨((2900081 : Rat) / 33554432),((4838143 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((4982251 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((2646821 : Rat) / 33554432)⟩),
  (node42,⟨((11600323 : Rat) / 134217728),((10999697 : Rat) / 16777216)⟩),
  (node43,⟨((8020847 : Rat) / 1073741824),((7211765 : Rat) / 16777216)⟩),
  (node44,⟨((4782725 : Rat) / 8388608),((16651891 : Rat) / 16777216)⟩),
  (node45,⟨((2654531 : Rat) / 2097152),((4745999 : Rat) / 2097152)⟩),
  (node46,⟨((-10595389 : Rat) / 8388608),((-8918063 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf18R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((855769 : Rat) / 8388608),((5646663 : Rat) / 8388608)⟩),
  (node40,⟨((2900081 : Rat) / 33554432),((4838143 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((4982251 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((2646821 : Rat) / 33554432)⟩),
  (node42,⟨((11600323 : Rat) / 134217728),((10999697 : Rat) / 16777216)⟩),
  (node63,⟨((5800161 : Rat) / 33554432),((5499849 : Rat) / 4194304)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((3266529 : Rat) / 16777216)⟩),
  (node65,⟨((-8912897 : Rat) / 16777216),((-10768445 : Rat) / 33554432)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-10416093 : Rat) / 16777216),((-4015279 : Rat) / 8388608)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((-16678145 : Rat) / 2147483648),((12306961 : Rat) / 67108864)⟩),
  (node23,⟨((-4299835 : Rat) / 1073741824),((12691555 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((9600853 : Rat) / 1073741824)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((5804289 : Rat) / 16777216),((15793283 : Rat) / 33554432)⟩),
  (node27,⟨((11608577 : Rat) / 67108864),((2035853 : Rat) / 8388608)⟩),
  (node28,⟨((16064531 : Rat) / 536870912),((15810767 : Rat) / 268435456)⟩),
  (node29,⟨((8032265 : Rat) / 268435456),((9105491 : Rat) / 134217728)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((8232109 : Rat) / 268435456),((1191041 : Rat) / 16777216)⟩),
  (node34,⟨((2938025 : Rat) / 16777216),((4470163 : Rat) / 16777216)⟩),
  (node35,⟨((-12276831 : Rat) / 536870912),((9059189 : Rat) / 16777216)⟩),
  (node36,⟨((2723049 : Rat) / 4194304),((1453185 : Rat) / 1048576)⟩),
  (node37,⟨((3436155 : Rat) / 33554432),((10754629 : Rat) / 33554432)⟩),
]
private noncomputable def leaf19F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-12276831 : Rat) / 536870912),((9059189 : Rat) / 16777216)⟩),
  (node40,⟨((-10518967 : Rat) / 536870912),((15524089 : Rat) / 33554432)⟩),
  (node25,⟨((3436155 : Rat) / 33554432),((10754629 : Rat) / 33554432)⟩),
  (node41,⟨((7087069 : Rat) / 134217728),((5713397 : Rat) / 33554432)⟩),
  (node42,⟨((8914653 : Rat) / 268435456),((1327343 : Rat) / 2097152)⟩),
  (node43,⟨((9473685 : Rat) / 8589934592),((13441769 : Rat) / 33554432)⟩),
  (node44,⟨((10056331 : Rat) / 16777216),((8379357 : Rat) / 8388608)⟩),
  (node45,⟨((5581513 : Rat) / 4194304),((9552889 : Rat) / 4194304)⟩),
  (node46,⟨((-10717171 : Rat) / 8388608),((-11097671 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf19R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-12276831 : Rat) / 536870912),((9059189 : Rat) / 16777216)⟩),
  (node40,⟨((-10518967 : Rat) / 536870912),((15524089 : Rat) / 33554432)⟩),
  (node25,⟨((3436155 : Rat) / 33554432),((10754629 : Rat) / 33554432)⟩),
  (node41,⟨((7087069 : Rat) / 134217728),((5713397 : Rat) / 33554432)⟩),
  (node42,⟨((8914653 : Rat) / 268435456),((1327343 : Rat) / 2097152)⟩),
  (node63,⟨((2228663 : Rat) / 33554432),((10618745 : Rat) / 8388608)⟩),
  (node64,⟨((14606535 : Rat) / 2147483648),((13613781 : Rat) / 33554432)⟩),
  (node65,⟨((-8798783 : Rat) / 16777216),((-14750891 : Rat) / 134217728)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-14393091 : Rat) / 16777216),((-12558081 : Rat) / 16777216)⟩),
  (node20,⟨((-5007677 : Rat) / 8388608),((-15199469 : Rat) / 33554432)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((8654111 : Rat) / 536870912),((14030255 : Rat) / 67108864)⟩),
  (node23,⟨((4327055 : Rat) / 536870912),((14468701 : Rat) / 134217728)⟩),
  (node24,⟨((4464007 : Rat) / 68719476736),((12477835 : Rat) / 1073741824)⟩),
  (node25,⟨((9076671 : Rat) / 16777216),((10911681 : Rat) / 16777216)⟩),
  (node26,⟨((10985801 : Rat) / 33554432),((15185667 : Rat) / 33554432)⟩),
  (node27,⟨((1373225 : Rat) / 8388608),((3915055 : Rat) / 16777216)⟩),
  (node28,⟨((7193553 : Rat) / 268435456),((14617593 : Rat) / 268435456)⟩),
  (node29,⟨((3605495 : Rat) / 134217728),((8868527 : Rat) / 134217728)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((14421979 : Rat) / 536870912),((8974237 : Rat) / 134217728)⟩),
  (node34,⟨((10999105 : Rat) / 67108864),((2169121 : Rat) / 8388608)⟩),
  (node35,⟨((16733951 : Rat) / 536870912),((11034741 : Rat) / 16777216)⟩),
  (node36,⟨((5310651 : Rat) / 8388608),((11943469 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((2872727 : Rat) / 16777216)⟩),
]
private noncomputable def leaf20F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((16733951 : Rat) / 536870912),((11034741 : Rat) / 16777216)⟩),
  (node40,⟨((14177253 : Rat) / 536870912),((4727363 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((2872727 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12209091 : Rat) / 134217728)⟩),
  (node42,⟨((3544313 : Rat) / 134217728),((10980863 : Rat) / 16777216)⟩),
  (node43,⟨((11980203 : Rat) / 17179869184),((3593545 : Rat) / 8388608)⟩),
  (node44,⟨((9590125 : Rat) / 16777216),((8382759 : Rat) / 8388608)⟩),
  (node45,⟨((10645515 : Rat) / 8388608),((298649 : Rat) / 131072)⟩),
  (node46,⟨((-10724929 : Rat) / 8388608),((-9027627 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf20R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((16733951 : Rat) / 536870912),((11034741 : Rat) / 16777216)⟩),
  (node40,⟨((14177253 : Rat) / 536870912),((4727363 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((2872727 : Rat) / 16777216)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((12209091 : Rat) / 134217728)⟩),
  (node42,⟨((3544313 : Rat) / 134217728),((10980863 : Rat) / 16777216)⟩),
  (node63,⟨((14177251 : Rat) / 268435456),((21447 : Rat) / 16384)⟩),
  (node64,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((15041841 : Rat) / 67108864)⟩),
  (node65,⟨((-8912897 : Rat) / 16777216),((-9780583 : Rat) / 33554432)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5539029 : Rat) / 8388608),((-8615491 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((-12676209 : Rat) / 268435456),((9967229 : Rat) / 67108864)⟩),
  (node23,⟨((-6536171 : Rat) / 268435456),((5139353 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((12594677 : Rat) / 2147483648)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((2464437 : Rat) / 8388608),((6905941 : Rat) / 16777216)⟩),
  (node27,⟨((9857747 : Rat) / 67108864),((890219 : Rat) / 4194304)⟩),
  (node28,⟨((11584183 : Rat) / 536870912),((12092437 : Rat) / 268435456)⟩),
  (node29,⟨((5792091 : Rat) / 268435456),((13666773 : Rat) / 268435456)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((5991935 : Rat) / 268435456),((7256223 : Rat) / 134217728)⟩),
  (node34,⟨((2506591 : Rat) / 16777216),((15603797 : Rat) / 67108864)⟩),
  (node35,⟨((-5468521 : Rat) / 33554432),((8599733 : Rat) / 16777216)⟩),
  (node36,⟨((662441 : Rat) / 1048576),((11916901 : Rat) / 8388608)⟩),
  (node37,⟨((15750191 : Rat) / 134217728),((12605713 : Rat) / 33554432)⟩),
]
private noncomputable def leaf21F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-5468521 : Rat) / 33554432),((8599733 : Rat) / 16777216)⟩),
  (node40,⟨((-9371017 : Rat) / 67108864),((921047 : Rat) / 2097152)⟩),
  (node25,⟨((15750191 : Rat) / 134217728),((12605713 : Rat) / 33554432)⟩),
  (node41,⟨((16242383 : Rat) / 268435456),((13393571 : Rat) / 67108864)⟩),
  (node42,⟨((-10620843 : Rat) / 134217728),((5358385 : Rat) / 8388608)⟩),
  (node43,⟨((0 : Rat) / 1),((855693 : Rat) / 2097152)⟩),
  (node44,⟨((9931671 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((1378081 : Rat) / 1048576),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10544159 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf21R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-5468521 : Rat) / 33554432),((8599733 : Rat) / 16777216)⟩),
  (node40,⟨((-9371017 : Rat) / 67108864),((921047 : Rat) / 2097152)⟩),
  (node25,⟨((15750191 : Rat) / 134217728),((12605713 : Rat) / 33554432)⟩),
  (node41,⟨((16242383 : Rat) / 268435456),((13393571 : Rat) / 67108864)⟩),
  (node42,⟨((-10620843 : Rat) / 134217728),((5358385 : Rat) / 8388608)⟩),
  (node63,⟨((-2655211 : Rat) / 16777216),((10716771 : Rat) / 8388608)⟩),
  (node64,⟨((-15960135 : Rat) / 268435456),((16104287 : Rat) / 33554432)⟩),
  (node65,⟨((-9910405 : Rat) / 16777216),((-9577735 : Rat) / 268435456)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-10651851 : Rat) / 16777216),((-1019161 : Rat) / 2097152)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((-11713793 : Rat) / 536870912),((11816041 : Rat) / 67108864)⟩),
  (node23,⟨((-6039925 : Rat) / 536870912),((12185293 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((2212545 : Rat) / 268435456)⟩),
  (node25,⟨((15415417 : Rat) / 33554432),((4771359 : Rat) / 8388608)⟩),
  (node26,⟨((9328899 : Rat) / 33554432),((830031 : Rat) / 2097152)⟩),
  (node27,⟨((4664449 : Rat) / 33554432),((13695513 : Rat) / 67108864)⟩),
  (node28,⟨((10374585 : Rat) / 536870912),((5589935 : Rat) / 134217728)⟩),
  (node29,⟨((1296823 : Rat) / 67108864),((418513 : Rat) / 8388608)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((10374583 : Rat) / 536870912),((3400959 : Rat) / 67108864)⟩),
  (node34,⟨((36441 : Rat) / 262144),((15107433 : Rat) / 67108864)⟩),
  (node35,⟨((-10862287 : Rat) / 134217728),((5478551 : Rat) / 8388608)⟩),
  (node36,⟨((5179997 : Rat) / 8388608),((6157551 : Rat) / 4194304)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13548195 : Rat) / 67108864)⟩),
]
private noncomputable def leaf22F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-10862287 : Rat) / 134217728),((5478551 : Rat) / 8388608)⟩),
  (node40,⟨((-9306965 : Rat) / 134217728),((2347051 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13548195 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((7197479 : Rat) / 67108864)⟩),
  (node42,⟨((-4653483 : Rat) / 67108864),((11187575 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((7460227 : Rat) / 16777216)⟩),
  (node44,⟨((2329247 : Rat) / 4194304),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10342319 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-15629687 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf22R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-10862287 : Rat) / 134217728),((5478551 : Rat) / 8388608)⟩),
  (node40,⟨((-9306965 : Rat) / 134217728),((2347051 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13548195 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((7197479 : Rat) / 67108864)⟩),
  (node42,⟨((-4653483 : Rat) / 67108864),((11187575 : Rat) / 16777216)⟩),
  (node63,⟨((-9306967 : Rat) / 67108864),((1398447 : Rat) / 1048576)⟩),
  (node64,⟨((-15031411 : Rat) / 536870912),((2258591 : Rat) / 8388608)⟩),
  (node65,⟨((-9382629 : Rat) / 16777216),((-16534279 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-5595957 : Rat) / 8388608),((-8622973 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((-14497905 : Rat) / 268435456),((9937301 : Rat) / 67108864)⟩),
  (node23,⟨((-7475483 : Rat) / 268435456),((10247843 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((3129789 : Rat) / 536870912)⟩),
  (node25,⟨((12511359 : Rat) / 33554432),((16181377 : Rat) / 33554432)⟩),
  (node26,⟨((1892865 : Rat) / 8388608),((11259723 : Rat) / 33554432)⟩),
  (node27,⟨((15142919 : Rat) / 134217728),((5805795 : Rat) / 33554432)⟩),
  (node28,⟨((13667821 : Rat) / 1073741824),((16072873 : Rat) / 536870912)⟩),
  (node29,⟨((3416955 : Rat) / 268435456),((2400333 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((13667819 : Rat) / 1073741824),((613297 : Rat) / 16777216)⟩),
  (node34,⟨((15142917 : Rat) / 134217728),((12830849 : Rat) / 67108864)⟩),
  (node35,⟨((-16564551 : Rat) / 67108864),((11353843 : Rat) / 16777216)⟩),
  (node36,⟨((9900201 : Rat) / 16777216),((12864773 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8346457 : Rat) / 33554432)⟩),
]
private noncomputable def leaf23F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-16564551 : Rat) / 67108864),((11353843 : Rat) / 16777216)⟩),
  (node40,⟨((-3548187 : Rat) / 16777216),((4864069 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8346457 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((554257 : Rat) / 4194304)⟩),
  (node42,⟨((-14192749 : Rat) / 67108864),((11945167 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((4252405 : Rat) / 8388608)⟩),
  (node44,⟨((16544811 : Rat) / 33554432),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((2295695 : Rat) / 2097152),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-12706751 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf23R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-16564551 : Rat) / 67108864),((11353843 : Rat) / 16777216)⟩),
  (node40,⟨((-3548187 : Rat) / 16777216),((4864069 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8346457 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((554257 : Rat) / 4194304)⟩),
  (node42,⟨((-14192749 : Rat) / 67108864),((11945167 : Rat) / 16777216)⟩),
  (node63,⟨((-7096375 : Rat) / 16777216),((746573 : Rat) / 524288)⟩),
  (node64,⟨((-14121435 : Rat) / 134217728),((11885147 : Rat) / 33554432)⟩),
  (node65,⟨((-2669519 : Rat) / 4194304),((-10832713 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-16083929 : Rat) / 16777216),((-14248919 : Rat) / 16777216)⟩),
  (node20,⟨((-5595957 : Rat) / 8388608),((-8622973 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((-14497905 : Rat) / 268435456),((9937301 : Rat) / 67108864)⟩),
  (node23,⟨((-7475483 : Rat) / 268435456),((10247843 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((3129789 : Rat) / 536870912)⟩),
  (node25,⟨((-16181377 : Rat) / 33554432),((-12511359 : Rat) / 33554432)⟩),
  (node26,⟨((-11259723 : Rat) / 33554432),((-1892865 : Rat) / 8388608)⟩),
  (node27,⟨((-5805795 : Rat) / 33554432),((-15142919 : Rat) / 134217728)⟩),
  (node28,⟨((13667821 : Rat) / 1073741824),((16072873 : Rat) / 536870912)⟩),
  (node29,⟨((3416955 : Rat) / 268435456),((2400333 : Rat) / 67108864)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((13667819 : Rat) / 1073741824),((613297 : Rat) / 16777216)⟩),
  (node34,⟨((15142917 : Rat) / 134217728),((12830849 : Rat) / 67108864)⟩),
  (node35,⟨((-16564551 : Rat) / 67108864),((11353843 : Rat) / 16777216)⟩),
  (node36,⟨((-12864773 : Rat) / 8388608),((-9900201 : Rat) / 16777216)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8346457 : Rat) / 33554432)⟩),
]
private noncomputable def leaf24F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-16564551 : Rat) / 67108864),((11353843 : Rat) / 16777216)⟩),
  (node40,⟨((-3548187 : Rat) / 16777216),((4864069 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8346457 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((554257 : Rat) / 4194304)⟩),
  (node42,⟨((-14192749 : Rat) / 67108864),((11945167 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((4252405 : Rat) / 8388608)⟩),
  (node44,⟨((16544811 : Rat) / 33554432),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((2295695 : Rat) / 2097152),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-12706751 : Rat) / 134217728)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf24R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-16564551 : Rat) / 67108864),((11353843 : Rat) / 16777216)⟩),
  (node40,⟨((-3548187 : Rat) / 16777216),((4864069 : Rat) / 8388608)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((8346457 : Rat) / 33554432)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((554257 : Rat) / 4194304)⟩),
  (node42,⟨((-14192749 : Rat) / 67108864),((11945167 : Rat) / 16777216)⟩),
  (node63,⟨((-7096375 : Rat) / 16777216),((746573 : Rat) / 524288)⟩),
  (node64,⟨((-14121435 : Rat) / 134217728),((11885147 : Rat) / 33554432)⟩),
  (node65,⟨((-2669519 : Rat) / 4194304),((-10832713 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node15,⟨((-806159 : Rat) / 1048576),((-2894609 : Rat) / 4194304)⟩),
  (node16,⟨((7990609 : Rat) / 16777216),((9916571 : Rat) / 16777216)⟩),
  (node17,⟨((13721289 : Rat) / 33554432),((549163 : Rat) / 1048576)⟩),
  (node18,⟨((10728583 : Rat) / 16777216),((3035363 : Rat) / 4194304)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-5539029 : Rat) / 8388608),((-8615491 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((-12676209 : Rat) / 268435456),((9967229 : Rat) / 67108864)⟩),
  (node23,⟨((-6536171 : Rat) / 268435456),((5139353 : Rat) / 67108864)⟩),
  (node24,⟨((0 : Rat) / 1),((12594677 : Rat) / 2147483648)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-6905941 : Rat) / 16777216),((-2464437 : Rat) / 8388608)⟩),
  (node27,⟨((-890219 : Rat) / 4194304),((-9857747 : Rat) / 67108864)⟩),
  (node28,⟨((11584183 : Rat) / 536870912),((12092437 : Rat) / 268435456)⟩),
  (node29,⟨((5792091 : Rat) / 268435456),((13666773 : Rat) / 268435456)⟩),
  (node31,⟨((14648605 : Rat) / 536870912),((15066797 : Rat) / 268435456)⟩),
  (node32,⟨((12790061 : Rat) / 17179869184),((6765377 : Rat) / 2147483648)⟩),
  (node33,⟨((5991935 : Rat) / 268435456),((7256223 : Rat) / 134217728)⟩),
  (node34,⟨((2506591 : Rat) / 16777216),((15603797 : Rat) / 67108864)⟩),
  (node35,⟨((-5468521 : Rat) / 33554432),((8599733 : Rat) / 16777216)⟩),
  (node36,⟨((-11916901 : Rat) / 8388608),((-662441 : Rat) / 1048576)⟩),
  (node37,⟨((15750191 : Rat) / 134217728),((12605713 : Rat) / 33554432)⟩),
]
private noncomputable def leaf25F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-5468521 : Rat) / 33554432),((8599733 : Rat) / 16777216)⟩),
  (node40,⟨((-9371017 : Rat) / 67108864),((921047 : Rat) / 2097152)⟩),
  (node25,⟨((15750191 : Rat) / 134217728),((12605713 : Rat) / 33554432)⟩),
  (node41,⟨((16242383 : Rat) / 268435456),((13393571 : Rat) / 67108864)⟩),
  (node42,⟨((-10620843 : Rat) / 134217728),((5358385 : Rat) / 8388608)⟩),
  (node43,⟨((0 : Rat) / 1),((855693 : Rat) / 2097152)⟩),
  (node44,⟨((9931671 : Rat) / 16777216),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((1378081 : Rat) / 1048576),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-10544159 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf25R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-5468521 : Rat) / 33554432),((8599733 : Rat) / 16777216)⟩),
  (node40,⟨((-9371017 : Rat) / 67108864),((921047 : Rat) / 2097152)⟩),
  (node25,⟨((15750191 : Rat) / 134217728),((12605713 : Rat) / 33554432)⟩),
  (node41,⟨((16242383 : Rat) / 268435456),((13393571 : Rat) / 67108864)⟩),
  (node42,⟨((-10620843 : Rat) / 134217728),((5358385 : Rat) / 8388608)⟩),
  (node63,⟨((-2655211 : Rat) / 16777216),((10716771 : Rat) / 8388608)⟩),
  (node64,⟨((-15960135 : Rat) / 268435456),((16104287 : Rat) / 33554432)⟩),
  (node65,⟨((-9910405 : Rat) / 16777216),((-9577735 : Rat) / 268435456)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((-941673 : Rat) / 4398046511104),((15066825 : Rat) / 536870912)⟩),
  (node15,⟨((-13356317 : Rat) / 16777216),((-12049273 : Rat) / 16777216)⟩),
  (node16,⟨((4326849 : Rat) / 8388608),((10632945 : Rat) / 16777216)⟩),
  (node17,⟨((12288541 : Rat) / 33554432),((16247037 : Rat) / 33554432)⟩),
  (node18,⟨((1269127 : Rat) / 2097152),((11674333 : Rat) / 16777216)⟩),
  (node19,⟨((-15307803 : Rat) / 16777216),((-13472793 : Rat) / 16777216)⟩),
  (node20,⟨((-10651851 : Rat) / 16777216),((-1019161 : Rat) / 2097152)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((-11713793 : Rat) / 536870912),((11816041 : Rat) / 67108864)⟩),
  (node23,⟨((-6039925 : Rat) / 536870912),((12185293 : Rat) / 134217728)⟩),
  (node24,⟨((0 : Rat) / 1),((2212545 : Rat) / 268435456)⟩),
  (node25,⟨((-4771359 : Rat) / 8388608),((-15415417 : Rat) / 33554432)⟩),
  (node26,⟨((-830031 : Rat) / 2097152),((-9328899 : Rat) / 33554432)⟩),
  (node27,⟨((-13695513 : Rat) / 67108864),((-4664449 : Rat) / 33554432)⟩),
  (node28,⟨((10374585 : Rat) / 536870912),((5589935 : Rat) / 134217728)⟩),
  (node29,⟨((1296823 : Rat) / 67108864),((418513 : Rat) / 8388608)⟩),
  (node31,⟨((0 : Rat) / 1),((15066825 : Rat) / 536870912)⟩),
  (node32,⟨((0 : Rat) / 1),((13530805 : Rat) / 17179869184)⟩),
  (node33,⟨((10374583 : Rat) / 536870912),((3400959 : Rat) / 67108864)⟩),
  (node34,⟨((36441 : Rat) / 262144),((15107433 : Rat) / 67108864)⟩),
  (node35,⟨((-10862287 : Rat) / 134217728),((5478551 : Rat) / 8388608)⟩),
  (node36,⟨((-6157551 : Rat) / 4194304),((-5179997 : Rat) / 8388608)⟩),
  (node37,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13548195 : Rat) / 67108864)⟩),
]
private noncomputable def leaf26F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-10862287 : Rat) / 134217728),((5478551 : Rat) / 8388608)⟩),
  (node40,⟨((-9306965 : Rat) / 134217728),((2347051 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13548195 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((7197479 : Rat) / 67108864)⟩),
  (node42,⟨((-4653483 : Rat) / 67108864),((11187575 : Rat) / 16777216)⟩),
  (node43,⟨((0 : Rat) / 1),((7460227 : Rat) / 16777216)⟩),
  (node44,⟨((2329247 : Rat) / 4194304),((8388609 : Rat) / 8388608)⟩),
  (node45,⟨((10342319 : Rat) / 8388608),((9563437 : Rat) / 4194304)⟩),
  (node46,⟨((-10738267 : Rat) / 8388608),((-15629687 : Rat) / 67108864)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf26R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((-10862287 : Rat) / 134217728),((5478551 : Rat) / 8388608)⟩),
  (node40,⟨((-9306965 : Rat) / 134217728),((2347051 : Rat) / 4194304)⟩),
  (node25,⟨((-1 : Rat) / 713623846352979940529142984724747568191373312),((13548195 : Rat) / 67108864)⟩),
  (node41,⟨((-1 : Rat) / 356811923176489970264571492362373784095686656),((7197479 : Rat) / 67108864)⟩),
  (node42,⟨((-4653483 : Rat) / 67108864),((11187575 : Rat) / 16777216)⟩),
  (node63,⟨((-9306967 : Rat) / 67108864),((1398447 : Rat) / 1048576)⟩),
  (node64,⟨((-15031411 : Rat) / 536870912),((2258591 : Rat) / 8388608)⟩),
  (node65,⟨((-9382629 : Rat) / 16777216),((-16534279 : Rat) / 67108864)⟩),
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
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node8,⟨((3553477 : Rat) / 8388608),((3706045 : Rat) / 8388608)⟩),
  (node9,⟨((6021117 : Rat) / 33554432),((6549249 : Rat) / 33554432)⟩),
  (node10,⟨((14942203 : Rat) / 33554432),((16019203 : Rat) / 33554432)⟩),
  (node11,⟨((11195725 : Rat) / 16777216),((11592189 : Rat) / 16777216)⟩),
  (node12,⟨((782507 : Rat) / 1048576),((1669539 : Rat) / 2097152)⟩),
  (node13,⟨((14648663 : Rat) / 8388608),((15066765 : Rat) / 8388608)⟩),
  (node14,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node15,⟨((-12440773 : Rat) / 16777216),((-694225 : Rat) / 1048576)⟩),
  (node16,⟨((14707895 : Rat) / 33554432),((9225181 : Rat) / 16777216)⟩),
  (node17,⟨((15104069 : Rat) / 33554432),((9423269 : Rat) / 16777216)⟩),
  (node18,⟨((5628101 : Rat) / 8388608),((12573633 : Rat) / 16777216)⟩),
  (node19,⟨((-6674301 : Rat) / 8388608),((-1439199 : Rat) / 2097152)⟩),
  (node20,⟨((-5002035 : Rat) / 8388608),((-7724721 : Rat) / 16777216)⟩),
  (node21,⟨((10285795 : Rat) / 16777216),((5553649 : Rat) / 8388608)⟩),
  (node22,⟨((9015199 : Rat) / 536870912),((13530309 : Rat) / 67108864)⟩),
  (node23,⟨((4507599 : Rat) / 536870912),((3488283 : Rat) / 33554432)⟩),
  (node24,⟨((4844295 : Rat) / 68719476736),((11604423 : Rat) / 1073741824)⟩),
  (node25,⟨((-12184395 : Rat) / 16777216),((-10349385 : Rat) / 16777216)⟩),
  (node26,⟨((-4565779 : Rat) / 8388608),((-6943629 : Rat) / 16777216)⟩),
  (node27,⟨((-1177115 : Rat) / 4194304),((-13887257 : Rat) / 67108864)⟩),
  (node28,⟨((11495107 : Rat) / 268435456),((1321411 : Rat) / 16777216)⟩),
  (node29,⟨((11514029 : Rat) / 268435456),((6010921 : Rat) / 67108864)⟩),
  (node31,⟨((14648633 : Rat) / 268435456),((5650045 : Rat) / 67108864)⟩),
  (node32,⟨((6395055 : Rat) / 2147483648),((7611039 : Rat) / 1073741824)⟩),
  (node33,⟨((6156705 : Rat) / 134217728),((12973223 : Rat) / 134217728)⟩),
  (node34,⟨((14373055 : Rat) / 67108864),((10432033 : Rat) / 33554432)⟩),
  (node35,⟨((14498603 : Rat) / 536870912),((1017941 : Rat) / 2097152)⟩),
  (node36,⟨((-10992077 : Rat) / 8388608),((-5583511 : Rat) / 8388608)⟩),
  (node37,⟨((2944815 : Rat) / 16777216),((13190243 : Rat) / 33554432)⟩),
]
private noncomputable def leaf27F : RationalExpressionWitness := [
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node38,⟨((12499025 : Rat) / 8388608),((12666799 : Rat) / 8388608)⟩),
  (node39,⟨((2327943 : Rat) / 1048576),((9563435 : Rat) / 4194304)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((14498603 : Rat) / 536870912),((1017941 : Rat) / 2097152)⟩),
  (node40,⟨((12283433 : Rat) / 536870912),((6977493 : Rat) / 16777216)⟩),
  (node25,⟨((2944815 : Rat) / 16777216),((13190243 : Rat) / 33554432)⟩),
  (node41,⟨((12147361 : Rat) / 134217728),((7007317 : Rat) / 33554432)⟩),
  (node42,⟨((7609109 : Rat) / 67108864),((10481153 : Rat) / 16777216)⟩),
  (node43,⟨((13804087 : Rat) / 1073741824),((6547843 : Rat) / 16777216)⟩),
  (node44,⟨((2557343 : Rat) / 4194304),((2070191 : Rat) / 2097152)⟩),
  (node45,⟨((11355111 : Rat) / 8388608),((1180061 : Rat) / 524288)⟩),
  (node46,⟨((-10492369 : Rat) / 8388608),((-11866011 : Rat) / 33554432)⟩),
  (node61,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
]
private noncomputable def leaf27R : RationalExpressionWitness := [
  (node62,⟨((2 : Rat) / 1),((2 : Rat) / 1)⟩),
  (node1,⟨((1 : Rat) / 1),((1 : Rat) / 1)⟩),
  (node4,⟨((33 : Rat) / 64),((17 : Rat) / 32)⟩),
  (node5,⟨((8921087 : Rat) / 33554432),((9469953 : Rat) / 33554432)⟩),
  (node6,⟨((12042239 : Rat) / 16777216),((12316673 : Rat) / 16777216)⟩),
  (node7,⟨((14213909 : Rat) / 16777216),((14374961 : Rat) / 16777216)⟩),
  (node2,⟨((14498603 : Rat) / 536870912),((1017941 : Rat) / 2097152)⟩),
  (node40,⟨((12283433 : Rat) / 536870912),((6977493 : Rat) / 16777216)⟩),
  (node25,⟨((2944815 : Rat) / 16777216),((13190243 : Rat) / 33554432)⟩),
  (node41,⟨((12147361 : Rat) / 134217728),((7007317 : Rat) / 33554432)⟩),
  (node42,⟨((7609109 : Rat) / 67108864),((10481153 : Rat) / 16777216)⟩),
  (node63,⟨((15218217 : Rat) / 67108864),((5240577 : Rat) / 4194304)⟩),
  (node64,⟨((667793 : Rat) / 16777216),((8240281 : Rat) / 16777216)⟩),
  (node65,⟨((-16490207 : Rat) / 33554432),((-13135071 : Rat) / 536870912)⟩),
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
noncomputable def tableUpper : Rat := installedEntryQ 1 32 33
theorem certificate_accepted : checkRationalAlbedoCertificate params certificate tableUpper = true := by
  decide +kernel
theorem physical_bound (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta) :
    visibleNormalAlbedo mu alpha eta ≤ (tableUpper : ℝ) := by
  apply checkRationalAlbedoCertificate_visible_sound params certificate tableUpper certificate_accepted mu alpha eta hm ha he
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) hm.1
  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) ha.1
  · exact le_trans (by norm_num [params,installedAlbedoCellParameters,installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth]) he.1
theorem installed_cell_bound : InstalledVisibleAlbedoCellBound 1 32 33 := by
  exact installedVisibleAlbedoCell_of_certificate 1 32 33 (by decide) (by decide) (by decide) certificate certificate_accepted
end Cell1_32_33
end MtlxSpec.Certified.AlbedoCertificates
