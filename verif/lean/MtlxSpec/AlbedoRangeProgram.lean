import MtlxSpec.IsotropicMaskLoss
import MtlxSpec.IndexedRangeWitness
namespace MtlxSpec.Certified
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def node0 : Expr := .var 1
private def node1 : Expr := .lit 1065353216
private def node2 : Expr := .var 3
private def node3 : Expr := .sub node1 node2
private def node4 : Expr := .var 0
private def node5 : Expr := .mul node4 node4
private def node6 : Expr := .sub node1 node5
private def node7 : Expr := .sqrt node6
private def node8 : Expr := .mul node0 node7
private def node9 : Expr := .mul node8 node8
private def node10 : Expr := .add node9 node5
private def node11 : Expr := .sqrt node10
private def node12 : Expr := .divide node4 node11
private def node13 : Expr := .add node1 node12
private def node14 : Expr := .mul node3 node13
private def node15 : Expr := .sub node14 node12
private def node16 : Expr := .mul node15 node15
private def node17 : Expr := .sub node1 node16
private def node18 : Expr := .sqrt node17
private def node19 : Expr := .var 4
private def node20 : Expr := .mul node18 node19
private def node21 : Expr := .divide node8 node11
private def node22 : Expr := .add node20 node21
private def node23 : Expr := .mul node0 node22
private def node24 : Expr := .mul node23 node23
private def node25 : Expr := .var 5
private def node26 : Expr := .mul node18 node25
private def node27 : Expr := .mul node0 node26
private def node28 : Expr := .mul node27 node27
private def node29 : Expr := .add node24 node28
private def node30 : Expr := .lit 0
private def node31 : Expr := .ifLE0 node14 node30 node14
private def node32 : Expr := .mul node31 node31
private def node33 : Expr := .add node29 node32
private def node34 : Expr := .sqrt node33
private def node35 : Expr := .divide node23 node34
private def node36 : Expr := .divide node27 node34
private def node37 : Expr := .divide node31 node34
private def node38 : Expr := .var 2
private def node39 : Expr := .mul node38 node38
private def node40 : Expr := .mul node7 node2
private def node41 : Expr := .mul node4 node25
private def node42 : Expr := .add node40 node41
private def node43 : Expr := .mul node42 node42
private def node44 : Expr := .sub node1 node43
private def node45 : Expr := .mul node39 node44
private def node46 : Expr := .sub node1 node45
private def node47 : Expr := .lit 1056964608
private def node48 : Expr := .mul node38 node42
private def node49 : Expr := .sqrt node46
private def node50 : Expr := .sub node48 node49
private def node51 : Expr := .add node48 node49
private def node52 : Expr := .divide node50 node51
private def node53 : Expr := .mul node52 node52
private def node54 : Expr := .mul node38 node49
private def node55 : Expr := .sub node42 node54
private def node56 : Expr := .add node42 node54
private def node57 : Expr := .divide node55 node56
private def node58 : Expr := .mul node57 node57
private def node59 : Expr := .add node53 node58
private def node60 : Expr := .mul node47 node59
private def node61 : Expr := .ifLE0 node46 node1 node60
private def node62 : Expr := .lit 1073741824
private def node63 : Expr := .mul node62 node42
private def node64 : Expr := .mul node63 node25
private def node65 : Expr := .sub node64 node4
private def node66 : Expr := .mul node0 node30
private def node67 : Expr := .mul node66 node66
private def node68 : Expr := .add node9 node67
private def node69 : Expr := .add node68 node5
private def node70 : Expr := .sqrt node69
private def node71 : Expr := .add node4 node70
private def node72 : Expr := .mul node65 node71
private def node73 : Expr := .mul node63 node2
private def node74 : Expr := .sub node73 node7
private def node75 : Expr := .mul node0 node74
private def node76 : Expr := .mul node75 node75
private def node77 : Expr := .mul node63 node19
private def node78 : Expr := .sub node77 node30
private def node79 : Expr := .mul node0 node78
private def node80 : Expr := .mul node79 node79
private def node81 : Expr := .add node76 node80
private def node82 : Expr := .mul node65 node65
private def node83 : Expr := .add node81 node82
private def node84 : Expr := .sqrt node83
private def node85 : Expr := .mul node4 node84
private def node86 : Expr := .mul node65 node70
private def node87 : Expr := .add node85 node86
private def node88 : Expr := .divide node72 node87
private def node89 : Expr := .ifLE0 node65 node30 node88
private def node90 : Expr := .ifLE0 node46 node30 node46
private def node91 : Expr := .sqrt node90
private def node92 : Expr := .sub node48 node91
private def node93 : Expr := .mul node92 node25
private def node94 : Expr := .mul node38 node4
private def node95 : Expr := .sub node93 node94
private def node96 : Expr := .neg node95
private def node97 : Expr := .mul node96 node71
private def node98 : Expr := .mul node92 node2
private def node99 : Expr := .mul node38 node7
private def node100 : Expr := .sub node98 node99
private def node101 : Expr := .mul node0 node100
private def node102 : Expr := .mul node101 node101
private def node103 : Expr := .mul node92 node19
private def node104 : Expr := .mul node38 node30
private def node105 : Expr := .sub node103 node104
private def node106 : Expr := .mul node0 node105
private def node107 : Expr := .mul node106 node106
private def node108 : Expr := .add node102 node107
private def node109 : Expr := .mul node96 node96
private def node110 : Expr := .add node108 node109
private def node111 : Expr := .sqrt node110
private def node112 : Expr := .mul node4 node111
private def node113 : Expr := .mul node96 node70
private def node114 : Expr := .add node112 node113
private def node115 : Expr := .divide node97 node114
private def node116 : Expr := .ifLE0 node96 node30 node115
private def node117 : Expr := .mul node0 node0
private def node118 : Expr := .sub node1 node117
private def node119 : Expr := .mul node118 node5
private def node120 : Expr := .add node117 node119
private def node121 : Expr := .sqrt node120
private def node122 : Expr := .add node4 node121
private def node123 : Expr := .mul node65 node122
private def node124 : Expr := .mul node118 node82
private def node125 : Expr := .add node117 node124
private def node126 : Expr := .sqrt node125
private def node127 : Expr := .mul node4 node126
private def node128 : Expr := .mul node65 node121
private def node129 : Expr := .add node127 node128
private def node130 : Expr := .divide node123 node129
private def node131 : Expr := .ifLE0 node65 node30 node130
private def node132 : Expr := .sub node4 node1
private def node133 : Expr := .sub node65 node1
private def node134 : Expr := .inv node82
private def node135 : Expr := .sub node134 node1
private def node136 : Expr := .mul node117 node135
private def node137 : Expr := .add node1 node136
private def node138 : Expr := .sqrt node137
private def node139 : Expr := .sub node138 node1
private def node140 : Expr := .inv node5
private def node141 : Expr := .sub node140 node1
private def node142 : Expr := .mul node117 node141
private def node143 : Expr := .add node1 node142
private def node144 : Expr := .sqrt node143
private def node145 : Expr := .add node144 node138
private def node146 : Expr := .divide node139 node145
private def node147 : Expr := .sub node1 node146
private def node148 : Expr := .ifLE0 node133 node147 node131
private def node149 : Expr := .ifLE0 node65 node30 node148
private def node150 : Expr := .ifLE0 node132 node149 node131
private def node151 : Expr := .ifLE0 node4 node131 node150
private def node152 : Expr := .mul node96 node122
private def node153 : Expr := .mul node118 node109
private def node154 : Expr := .add node117 node153
private def node155 : Expr := .sqrt node154
private def node156 : Expr := .mul node4 node155
private def node157 : Expr := .mul node96 node121
private def node158 : Expr := .add node156 node157
private def node159 : Expr := .divide node152 node158
private def node160 : Expr := .ifLE0 node96 node30 node159
private def node161 : Expr := .sub node96 node1
private def node162 : Expr := .inv node109
private def node163 : Expr := .sub node162 node1
private def node164 : Expr := .mul node117 node163
private def node165 : Expr := .add node1 node164
private def node166 : Expr := .sqrt node165
private def node167 : Expr := .sub node166 node1
private def node168 : Expr := .add node144 node166
private def node169 : Expr := .divide node167 node168
private def node170 : Expr := .sub node1 node169
private def node171 : Expr := .ifLE0 node161 node170 node160
private def node172 : Expr := .ifLE0 node96 node30 node171
private def node173 : Expr := .ifLE0 node132 node172 node160
private def node174 : Expr := .ifLE0 node4 node160 node173
private def node175 : Expr := .ifLE0 node46 node30 node174
private def node176 : Expr := .mul node61 node89
private def node177 : Expr := .sub node1 node61
private def node178 : Expr := .mul node177 node116
private def node179 : Expr := .add node176 node178
private def programExpressions : Nat → Expr
  | 0 => node0
  | 1 => node1
  | 2 => node2
  | 3 => node3
  | 4 => node4
  | 5 => node5
  | 6 => node6
  | 7 => node7
  | 8 => node8
  | 9 => node9
  | 10 => node10
  | 11 => node11
  | 12 => node12
  | 13 => node13
  | 14 => node14
  | 15 => node15
  | 16 => node16
  | 17 => node17
  | 18 => node18
  | 19 => node19
  | 20 => node20
  | 21 => node21
  | 22 => node22
  | 23 => node23
  | 24 => node24
  | 25 => node25
  | 26 => node26
  | 27 => node27
  | 28 => node28
  | 29 => node29
  | 30 => node30
  | 31 => node31
  | 32 => node32
  | 33 => node33
  | 34 => node34
  | 35 => node35
  | 36 => node36
  | 37 => node37
  | 38 => node38
  | 39 => node39
  | 40 => node40
  | 41 => node41
  | 42 => node42
  | 43 => node43
  | 44 => node44
  | 45 => node45
  | 46 => node46
  | 47 => node47
  | 48 => node48
  | 49 => node49
  | 50 => node50
  | 51 => node51
  | 52 => node52
  | 53 => node53
  | 54 => node54
  | 55 => node55
  | 56 => node56
  | 57 => node57
  | 58 => node58
  | 59 => node59
  | 60 => node60
  | 61 => node61
  | 62 => node62
  | 63 => node63
  | 64 => node64
  | 65 => node65
  | 66 => node66
  | 67 => node67
  | 68 => node68
  | 69 => node69
  | 70 => node70
  | 71 => node71
  | 72 => node72
  | 73 => node73
  | 74 => node74
  | 75 => node75
  | 76 => node76
  | 77 => node77
  | 78 => node78
  | 79 => node79
  | 80 => node80
  | 81 => node81
  | 82 => node82
  | 83 => node83
  | 84 => node84
  | 85 => node85
  | 86 => node86
  | 87 => node87
  | 88 => node88
  | 89 => node89
  | 90 => node90
  | 91 => node91
  | 92 => node92
  | 93 => node93
  | 94 => node94
  | 95 => node95
  | 96 => node96
  | 97 => node97
  | 98 => node98
  | 99 => node99
  | 100 => node100
  | 101 => node101
  | 102 => node102
  | 103 => node103
  | 104 => node104
  | 105 => node105
  | 106 => node106
  | 107 => node107
  | 108 => node108
  | 109 => node109
  | 110 => node110
  | 111 => node111
  | 112 => node112
  | 113 => node113
  | 114 => node114
  | 115 => node115
  | 116 => node116
  | 117 => node117
  | 118 => node118
  | 119 => node119
  | 120 => node120
  | 121 => node121
  | 122 => node122
  | 123 => node123
  | 124 => node124
  | 125 => node125
  | 126 => node126
  | 127 => node127
  | 128 => node128
  | 129 => node129
  | 130 => node130
  | 131 => node131
  | 132 => node132
  | 133 => node133
  | 134 => node134
  | 135 => node135
  | 136 => node136
  | 137 => node137
  | 138 => node138
  | 139 => node139
  | 140 => node140
  | 141 => node141
  | 142 => node142
  | 143 => node143
  | 144 => node144
  | 145 => node145
  | 146 => node146
  | 147 => node147
  | 148 => node148
  | 149 => node149
  | 150 => node150
  | 151 => node151
  | 152 => node152
  | 153 => node153
  | 154 => node154
  | 155 => node155
  | 156 => node156
  | 157 => node157
  | 158 => node158
  | 159 => node159
  | 160 => node160
  | 161 => node161
  | 162 => node162
  | 163 => node163
  | 164 => node164
  | 165 => node165
  | 166 => node166
  | 167 => node167
  | 168 => node168
  | 169 => node169
  | 170 => node170
  | 171 => node171
  | 172 => node172
  | 173 => node173
  | 174 => node174
  | 175 => node175
  | 176 => node176
  | 177 => node177
  | 178 => node178
  | 179 => node179
  | _ => exprZero
private def programNode0 : RangeProgramNode programExpressions 0 := {
  op := .var 1
  agrees := by intro input; rfl
}
private def programNode1 : RangeProgramNode programExpressions 1 := {
  op := .lit 1065353216
  agrees := by intro input; rfl
}
private def programNode2 : RangeProgramNode programExpressions 2 := {
  op := .var 3
  agrees := by intro input; rfl
}
private def programNode3 : RangeProgramNode programExpressions 3 := {
  op := .sub 1 2
  agrees := by intro input; rfl
}
private def programNode4 : RangeProgramNode programExpressions 4 := {
  op := .var 0
  agrees := by intro input; rfl
}
private def programNode5 : RangeProgramNode programExpressions 5 := {
  op := .square 4
  agrees := by intro input; rfl
}
private def programNode6 : RangeProgramNode programExpressions 6 := {
  op := .sub 1 5
  agrees := by intro input; rfl
}
private def programNode7 : RangeProgramNode programExpressions 7 := {
  op := .sqrt 6
  agrees := by intro input; rfl
}
private def programNode8 : RangeProgramNode programExpressions 8 := {
  op := .mul 0 7
  agrees := by intro input; rfl
}
private def programNode9 : RangeProgramNode programExpressions 9 := {
  op := .square 8
  agrees := by intro input; rfl
}
private def programNode10 : RangeProgramNode programExpressions 10 := {
  op := .add 9 5
  agrees := by intro input; rfl
}
private def programNode11 : RangeProgramNode programExpressions 11 := {
  op := .sqrt 10
  agrees := by intro input; rfl
}
private def programNode12 : RangeProgramNode programExpressions 12 := {
  op := .divide 4 11
  agrees := by intro input; rfl
}
private def programNode13 : RangeProgramNode programExpressions 13 := {
  op := .add 1 12
  agrees := by intro input; rfl
}
private def programNode14 : RangeProgramNode programExpressions 14 := {
  op := .mul 3 13
  agrees := by intro input; rfl
}
private def programNode15 : RangeProgramNode programExpressions 15 := {
  op := .sub 14 12
  agrees := by intro input; rfl
}
private def programNode16 : RangeProgramNode programExpressions 16 := {
  op := .square 15
  agrees := by intro input; rfl
}
private def programNode17 : RangeProgramNode programExpressions 17 := {
  op := .sub 1 16
  agrees := by intro input; rfl
}
private def programNode18 : RangeProgramNode programExpressions 18 := {
  op := .sqrt 17
  agrees := by intro input; rfl
}
private def programNode19 : RangeProgramNode programExpressions 19 := {
  op := .var 4
  agrees := by intro input; rfl
}
private def programNode20 : RangeProgramNode programExpressions 20 := {
  op := .mul 18 19
  agrees := by intro input; rfl
}
private def programNode21 : RangeProgramNode programExpressions 21 := {
  op := .divide 8 11
  agrees := by intro input; rfl
}
private def programNode22 : RangeProgramNode programExpressions 22 := {
  op := .add 20 21
  agrees := by intro input; rfl
}
private def programNode23 : RangeProgramNode programExpressions 23 := {
  op := .mul 0 22
  agrees := by intro input; rfl
}
private def programNode24 : RangeProgramNode programExpressions 24 := {
  op := .square 23
  agrees := by intro input; rfl
}
private def programNode25 : RangeProgramNode programExpressions 25 := {
  op := .var 5
  agrees := by intro input; rfl
}
private def programNode26 : RangeProgramNode programExpressions 26 := {
  op := .mul 18 25
  agrees := by intro input; rfl
}
private def programNode27 : RangeProgramNode programExpressions 27 := {
  op := .mul 0 26
  agrees := by intro input; rfl
}
private def programNode28 : RangeProgramNode programExpressions 28 := {
  op := .square 27
  agrees := by intro input; rfl
}
private def programNode29 : RangeProgramNode programExpressions 29 := {
  op := .add 24 28
  agrees := by intro input; rfl
}
private def programNode30 : RangeProgramNode programExpressions 30 := {
  op := .lit 0
  agrees := by intro input; rfl
}
private def programNode31 : RangeProgramNode programExpressions 31 := {
  op := .nonneg 14
  agrees := by
    intro input
    change (Expr.ifLE0 node14 exprZero node14).real input = max 0 (node14.real input)
    exact Expr.nonneg_real node14 input
}
private def programNode32 : RangeProgramNode programExpressions 32 := {
  op := .square 31
  agrees := by intro input; rfl
}
private def programNode33 : RangeProgramNode programExpressions 33 := {
  op := .add 29 32
  agrees := by intro input; rfl
}
private def programNode34 : RangeProgramNode programExpressions 34 := {
  op := .sqrt 33
  agrees := by intro input; rfl
}
private def programNode35 : RangeProgramNode programExpressions 35 := {
  op := .divide 23 34
  agrees := by intro input; rfl
}
private def programNode36 : RangeProgramNode programExpressions 36 := {
  op := .divide 27 34
  agrees := by intro input; rfl
}
private def programNode37 : RangeProgramNode programExpressions 37 := {
  op := .divide 31 34
  agrees := by intro input; rfl
}
private def programNode38 : RangeProgramNode programExpressions 38 := {
  op := .var 2
  agrees := by intro input; rfl
}
private def programNode39 : RangeProgramNode programExpressions 39 := {
  op := .square 38
  agrees := by intro input; rfl
}
private def programNode40 : RangeProgramNode programExpressions 40 := {
  op := .mul 7 2
  agrees := by intro input; rfl
}
private def programNode41 : RangeProgramNode programExpressions 41 := {
  op := .mul 4 25
  agrees := by intro input; rfl
}
private def programNode42 : RangeProgramNode programExpressions 42 := {
  op := .add 40 41
  agrees := by intro input; rfl
}
private def programNode43 : RangeProgramNode programExpressions 43 := {
  op := .square 42
  agrees := by intro input; rfl
}
private def programNode44 : RangeProgramNode programExpressions 44 := {
  op := .sub 1 43
  agrees := by intro input; rfl
}
private def programNode45 : RangeProgramNode programExpressions 45 := {
  op := .mul 39 44
  agrees := by intro input; rfl
}
private def programNode46 : RangeProgramNode programExpressions 46 := {
  op := .sub 1 45
  agrees := by intro input; rfl
}
private def programNode47 : RangeProgramNode programExpressions 47 := {
  op := .lit 1056964608
  agrees := by intro input; rfl
}
private def programNode48 : RangeProgramNode programExpressions 48 := {
  op := .mul 38 42
  agrees := by intro input; rfl
}
private def programNode49 : RangeProgramNode programExpressions 49 := {
  op := .sqrt 46
  agrees := by intro input; rfl
}
private def programNode50 : RangeProgramNode programExpressions 50 := {
  op := .sub 48 49
  agrees := by intro input; rfl
}
private def programNode51 : RangeProgramNode programExpressions 51 := {
  op := .add 48 49
  agrees := by intro input; rfl
}
private def programNode52 : RangeProgramNode programExpressions 52 := {
  op := .divide 50 51
  agrees := by intro input; rfl
}
private def programNode53 : RangeProgramNode programExpressions 53 := {
  op := .square 52
  agrees := by intro input; rfl
}
private def programNode54 : RangeProgramNode programExpressions 54 := {
  op := .mul 38 49
  agrees := by intro input; rfl
}
private def programNode55 : RangeProgramNode programExpressions 55 := {
  op := .sub 42 54
  agrees := by intro input; rfl
}
private def programNode56 : RangeProgramNode programExpressions 56 := {
  op := .add 42 54
  agrees := by intro input; rfl
}
private def programNode57 : RangeProgramNode programExpressions 57 := {
  op := .divide 55 56
  agrees := by intro input; rfl
}
private def programNode58 : RangeProgramNode programExpressions 58 := {
  op := .square 57
  agrees := by intro input; rfl
}
private def programNode59 : RangeProgramNode programExpressions 59 := {
  op := .add 53 58
  agrees := by intro input; rfl
}
private def programNode60 : RangeProgramNode programExpressions 60 := {
  op := .mul 47 59
  agrees := by intro input; rfl
}
private def programNode61 : RangeProgramNode programExpressions 61 := {
  op := .ifLE0 46 1 60
  agrees := by intro input; rfl
}
private def programNode62 : RangeProgramNode programExpressions 62 := {
  op := .lit 1073741824
  agrees := by intro input; rfl
}
private def programNode63 : RangeProgramNode programExpressions 63 := {
  op := .mul 62 42
  agrees := by intro input; rfl
}
private def programNode64 : RangeProgramNode programExpressions 64 := {
  op := .mul 63 25
  agrees := by intro input; rfl
}
private def programNode65 : RangeProgramNode programExpressions 65 := {
  op := .sub 64 4
  agrees := by intro input; rfl
}
private def programNode66 : RangeProgramNode programExpressions 66 := {
  op := .mul 0 30
  agrees := by intro input; rfl
}
private def programNode67 : RangeProgramNode programExpressions 67 := {
  op := .square 66
  agrees := by intro input; rfl
}
private def programNode68 : RangeProgramNode programExpressions 68 := {
  op := .add 9 67
  agrees := by intro input; rfl
}
private def programNode69 : RangeProgramNode programExpressions 69 := {
  op := .add 68 5
  agrees := by intro input; rfl
}
private def programNode70 : RangeProgramNode programExpressions 70 := {
  op := .sqrt 69
  agrees := by intro input; rfl
}
private def programNode71 : RangeProgramNode programExpressions 71 := {
  op := .add 4 70
  agrees := by intro input; rfl
}
private def programNode72 : RangeProgramNode programExpressions 72 := {
  op := .mul 65 71
  agrees := by intro input; rfl
}
private def programNode73 : RangeProgramNode programExpressions 73 := {
  op := .mul 63 2
  agrees := by intro input; rfl
}
private def programNode74 : RangeProgramNode programExpressions 74 := {
  op := .sub 73 7
  agrees := by intro input; rfl
}
private def programNode75 : RangeProgramNode programExpressions 75 := {
  op := .mul 0 74
  agrees := by intro input; rfl
}
private def programNode76 : RangeProgramNode programExpressions 76 := {
  op := .square 75
  agrees := by intro input; rfl
}
private def programNode77 : RangeProgramNode programExpressions 77 := {
  op := .mul 63 19
  agrees := by intro input; rfl
}
private def programNode78 : RangeProgramNode programExpressions 78 := {
  op := .sub 77 30
  agrees := by intro input; rfl
}
private def programNode79 : RangeProgramNode programExpressions 79 := {
  op := .mul 0 78
  agrees := by intro input; rfl
}
private def programNode80 : RangeProgramNode programExpressions 80 := {
  op := .square 79
  agrees := by intro input; rfl
}
private def programNode81 : RangeProgramNode programExpressions 81 := {
  op := .add 76 80
  agrees := by intro input; rfl
}
private def programNode82 : RangeProgramNode programExpressions 82 := {
  op := .square 65
  agrees := by intro input; rfl
}
private def programNode83 : RangeProgramNode programExpressions 83 := {
  op := .add 81 82
  agrees := by intro input; rfl
}
private def programNode84 : RangeProgramNode programExpressions 84 := {
  op := .sqrt 83
  agrees := by intro input; rfl
}
private def programNode85 : RangeProgramNode programExpressions 85 := {
  op := .mul 4 84
  agrees := by intro input; rfl
}
private def programNode86 : RangeProgramNode programExpressions 86 := {
  op := .mul 65 70
  agrees := by intro input; rfl
}
private def programNode87 : RangeProgramNode programExpressions 87 := {
  op := .add 85 86
  agrees := by intro input; rfl
}
private def programNode88 : RangeProgramNode programExpressions 88 := {
  op := .divide 72 87
  agrees := by intro input; rfl
}
private def programNode89 : RangeProgramNode programExpressions 89 := {
  op := .ifLE0 65 30 88
  agrees := by intro input; rfl
}
private def programNode90 : RangeProgramNode programExpressions 90 := {
  op := .nonneg 46
  agrees := by
    intro input
    change (Expr.ifLE0 node46 exprZero node46).real input = max 0 (node46.real input)
    exact Expr.nonneg_real node46 input
}
private def programNode91 : RangeProgramNode programExpressions 91 := {
  op := .sqrt 90
  agrees := by intro input; rfl
}
private def programNode92 : RangeProgramNode programExpressions 92 := {
  op := .sub 48 91
  agrees := by intro input; rfl
}
private def programNode93 : RangeProgramNode programExpressions 93 := {
  op := .mul 92 25
  agrees := by intro input; rfl
}
private def programNode94 : RangeProgramNode programExpressions 94 := {
  op := .mul 38 4
  agrees := by intro input; rfl
}
private def programNode95 : RangeProgramNode programExpressions 95 := {
  op := .sub 93 94
  agrees := by intro input; rfl
}
private def programNode96 : RangeProgramNode programExpressions 96 := {
  op := .neg 95
  agrees := by intro input; rfl
}
private def programNode97 : RangeProgramNode programExpressions 97 := {
  op := .mul 96 71
  agrees := by intro input; rfl
}
private def programNode98 : RangeProgramNode programExpressions 98 := {
  op := .mul 92 2
  agrees := by intro input; rfl
}
private def programNode99 : RangeProgramNode programExpressions 99 := {
  op := .mul 38 7
  agrees := by intro input; rfl
}
private def programNode100 : RangeProgramNode programExpressions 100 := {
  op := .sub 98 99
  agrees := by intro input; rfl
}
private def programNode101 : RangeProgramNode programExpressions 101 := {
  op := .mul 0 100
  agrees := by intro input; rfl
}
private def programNode102 : RangeProgramNode programExpressions 102 := {
  op := .square 101
  agrees := by intro input; rfl
}
private def programNode103 : RangeProgramNode programExpressions 103 := {
  op := .mul 92 19
  agrees := by intro input; rfl
}
private def programNode104 : RangeProgramNode programExpressions 104 := {
  op := .mul 38 30
  agrees := by intro input; rfl
}
private def programNode105 : RangeProgramNode programExpressions 105 := {
  op := .sub 103 104
  agrees := by intro input; rfl
}
private def programNode106 : RangeProgramNode programExpressions 106 := {
  op := .mul 0 105
  agrees := by intro input; rfl
}
private def programNode107 : RangeProgramNode programExpressions 107 := {
  op := .square 106
  agrees := by intro input; rfl
}
private def programNode108 : RangeProgramNode programExpressions 108 := {
  op := .add 102 107
  agrees := by intro input; rfl
}
private def programNode109 : RangeProgramNode programExpressions 109 := {
  op := .square 96
  agrees := by intro input; rfl
}
private def programNode110 : RangeProgramNode programExpressions 110 := {
  op := .add 108 109
  agrees := by intro input; rfl
}
private def programNode111 : RangeProgramNode programExpressions 111 := {
  op := .sqrt 110
  agrees := by intro input; rfl
}
private def programNode112 : RangeProgramNode programExpressions 112 := {
  op := .mul 4 111
  agrees := by intro input; rfl
}
private def programNode113 : RangeProgramNode programExpressions 113 := {
  op := .mul 96 70
  agrees := by intro input; rfl
}
private def programNode114 : RangeProgramNode programExpressions 114 := {
  op := .add 112 113
  agrees := by intro input; rfl
}
private def programNode115 : RangeProgramNode programExpressions 115 := {
  op := .divide 97 114
  agrees := by intro input; rfl
}
private def programNode116 : RangeProgramNode programExpressions 116 := {
  op := .ifLE0 96 30 115
  agrees := by intro input; rfl
}
private def programNode117 : RangeProgramNode programExpressions 117 := {
  op := .square 0
  agrees := by intro input; rfl
}
private def programNode118 : RangeProgramNode programExpressions 118 := {
  op := .sub 1 117
  agrees := by intro input; rfl
}
private def programNode119 : RangeProgramNode programExpressions 119 := {
  op := .mul 118 5
  agrees := by intro input; rfl
}
private def programNode120 : RangeProgramNode programExpressions 120 := {
  op := .add 117 119
  agrees := by intro input; rfl
}
private def programNode121 : RangeProgramNode programExpressions 121 := {
  op := .sqrt 120
  agrees := by intro input; rfl
}
private def programNode122 : RangeProgramNode programExpressions 122 := {
  op := .add 4 121
  agrees := by intro input; rfl
}
private def programNode123 : RangeProgramNode programExpressions 123 := {
  op := .mul 65 122
  agrees := by intro input; rfl
}
private def programNode124 : RangeProgramNode programExpressions 124 := {
  op := .mul 118 82
  agrees := by intro input; rfl
}
private def programNode125 : RangeProgramNode programExpressions 125 := {
  op := .add 117 124
  agrees := by intro input; rfl
}
private def programNode126 : RangeProgramNode programExpressions 126 := {
  op := .sqrt 125
  agrees := by intro input; rfl
}
private def programNode127 : RangeProgramNode programExpressions 127 := {
  op := .mul 4 126
  agrees := by intro input; rfl
}
private def programNode128 : RangeProgramNode programExpressions 128 := {
  op := .mul 65 121
  agrees := by intro input; rfl
}
private def programNode129 : RangeProgramNode programExpressions 129 := {
  op := .add 127 128
  agrees := by intro input; rfl
}
private def programNode130 : RangeProgramNode programExpressions 130 := {
  op := .divide 123 129
  agrees := by intro input; rfl
}
private def programNode131 : RangeProgramNode programExpressions 131 := {
  op := .ifLE0 65 30 130
  agrees := by intro input; rfl
}
private def programNode132 : RangeProgramNode programExpressions 132 := {
  op := .sub 4 1
  agrees := by intro input; rfl
}
private def programNode133 : RangeProgramNode programExpressions 133 := {
  op := .sub 65 1
  agrees := by intro input; rfl
}
private def programNode134 : RangeProgramNode programExpressions 134 := {
  op := .inv 82
  agrees := by intro input; rfl
}
private def programNode135 : RangeProgramNode programExpressions 135 := {
  op := .sub 134 1
  agrees := by intro input; rfl
}
private def programNode136 : RangeProgramNode programExpressions 136 := {
  op := .mul 117 135
  agrees := by intro input; rfl
}
private def programNode137 : RangeProgramNode programExpressions 137 := {
  op := .add 1 136
  agrees := by intro input; rfl
}
private def programNode138 : RangeProgramNode programExpressions 138 := {
  op := .sqrt 137
  agrees := by intro input; rfl
}
private def programNode139 : RangeProgramNode programExpressions 139 := {
  op := .sub 138 1
  agrees := by intro input; rfl
}
private def programNode140 : RangeProgramNode programExpressions 140 := {
  op := .inv 5
  agrees := by intro input; rfl
}
private def programNode141 : RangeProgramNode programExpressions 141 := {
  op := .sub 140 1
  agrees := by intro input; rfl
}
private def programNode142 : RangeProgramNode programExpressions 142 := {
  op := .mul 117 141
  agrees := by intro input; rfl
}
private def programNode143 : RangeProgramNode programExpressions 143 := {
  op := .add 1 142
  agrees := by intro input; rfl
}
private def programNode144 : RangeProgramNode programExpressions 144 := {
  op := .sqrt 143
  agrees := by intro input; rfl
}
private def programNode145 : RangeProgramNode programExpressions 145 := {
  op := .add 144 138
  agrees := by intro input; rfl
}
private def programNode146 : RangeProgramNode programExpressions 146 := {
  op := .divide 139 145
  agrees := by intro input; rfl
}
private def programNode147 : RangeProgramNode programExpressions 147 := {
  op := .sub 1 146
  agrees := by intro input; rfl
}
private def programNode148 : RangeProgramNode programExpressions 148 := {
  op := .ifLE0 133 147 131
  agrees := by intro input; rfl
}
private def programNode149 : RangeProgramNode programExpressions 149 := {
  op := .ifLE0 65 30 148
  agrees := by intro input; rfl
}
private def programNode150 : RangeProgramNode programExpressions 150 := {
  op := .ifLE0 132 149 131
  agrees := by intro input; rfl
}
private def programNode151 : RangeProgramNode programExpressions 151 := {
  op := .ifLE0 4 131 150
  agrees := by intro input; rfl
}
private def programNode152 : RangeProgramNode programExpressions 152 := {
  op := .mul 96 122
  agrees := by intro input; rfl
}
private def programNode153 : RangeProgramNode programExpressions 153 := {
  op := .mul 118 109
  agrees := by intro input; rfl
}
private def programNode154 : RangeProgramNode programExpressions 154 := {
  op := .add 117 153
  agrees := by intro input; rfl
}
private def programNode155 : RangeProgramNode programExpressions 155 := {
  op := .sqrt 154
  agrees := by intro input; rfl
}
private def programNode156 : RangeProgramNode programExpressions 156 := {
  op := .mul 4 155
  agrees := by intro input; rfl
}
private def programNode157 : RangeProgramNode programExpressions 157 := {
  op := .mul 96 121
  agrees := by intro input; rfl
}
private def programNode158 : RangeProgramNode programExpressions 158 := {
  op := .add 156 157
  agrees := by intro input; rfl
}
private def programNode159 : RangeProgramNode programExpressions 159 := {
  op := .divide 152 158
  agrees := by intro input; rfl
}
private def programNode160 : RangeProgramNode programExpressions 160 := {
  op := .ifLE0 96 30 159
  agrees := by intro input; rfl
}
private def programNode161 : RangeProgramNode programExpressions 161 := {
  op := .sub 96 1
  agrees := by intro input; rfl
}
private def programNode162 : RangeProgramNode programExpressions 162 := {
  op := .inv 109
  agrees := by intro input; rfl
}
private def programNode163 : RangeProgramNode programExpressions 163 := {
  op := .sub 162 1
  agrees := by intro input; rfl
}
private def programNode164 : RangeProgramNode programExpressions 164 := {
  op := .mul 117 163
  agrees := by intro input; rfl
}
private def programNode165 : RangeProgramNode programExpressions 165 := {
  op := .add 1 164
  agrees := by intro input; rfl
}
private def programNode166 : RangeProgramNode programExpressions 166 := {
  op := .sqrt 165
  agrees := by intro input; rfl
}
private def programNode167 : RangeProgramNode programExpressions 167 := {
  op := .sub 166 1
  agrees := by intro input; rfl
}
private def programNode168 : RangeProgramNode programExpressions 168 := {
  op := .add 144 166
  agrees := by intro input; rfl
}
private def programNode169 : RangeProgramNode programExpressions 169 := {
  op := .divide 167 168
  agrees := by intro input; rfl
}
private def programNode170 : RangeProgramNode programExpressions 170 := {
  op := .sub 1 169
  agrees := by intro input; rfl
}
private def programNode171 : RangeProgramNode programExpressions 171 := {
  op := .ifLE0 161 170 160
  agrees := by intro input; rfl
}
private def programNode172 : RangeProgramNode programExpressions 172 := {
  op := .ifLE0 96 30 171
  agrees := by intro input; rfl
}
private def programNode173 : RangeProgramNode programExpressions 173 := {
  op := .ifLE0 132 172 160
  agrees := by intro input; rfl
}
private def programNode174 : RangeProgramNode programExpressions 174 := {
  op := .ifLE0 4 160 173
  agrees := by intro input; rfl
}
private def programNode175 : RangeProgramNode programExpressions 175 := {
  op := .ifLE0 46 30 174
  agrees := by intro input; rfl
}
private def programNode176 : RangeProgramNode programExpressions 176 := {
  op := .mul 61 89
  agrees := by intro input; rfl
}
private def programNode177 : RangeProgramNode programExpressions 177 := {
  op := .sub 1 61
  agrees := by intro input; rfl
}
private def programNode178 : RangeProgramNode programExpressions 178 := {
  op := .mul 177 116
  agrees := by intro input; rfl
}
private def programNode179 : RangeProgramNode programExpressions 179 := {
  op := .add 176 178
  agrees := by intro input; rfl
}
private def programNodes : (i : Nat) → Option (RangeProgramNode programExpressions i)
  | 0 => some programNode0
  | 1 => some programNode1
  | 2 => some programNode2
  | 3 => some programNode3
  | 4 => some programNode4
  | 5 => some programNode5
  | 6 => some programNode6
  | 7 => some programNode7
  | 8 => some programNode8
  | 9 => some programNode9
  | 10 => some programNode10
  | 11 => some programNode11
  | 12 => some programNode12
  | 13 => some programNode13
  | 14 => some programNode14
  | 15 => some programNode15
  | 16 => some programNode16
  | 17 => some programNode17
  | 18 => some programNode18
  | 19 => some programNode19
  | 20 => some programNode20
  | 21 => some programNode21
  | 22 => some programNode22
  | 23 => some programNode23
  | 24 => some programNode24
  | 25 => some programNode25
  | 26 => some programNode26
  | 27 => some programNode27
  | 28 => some programNode28
  | 29 => some programNode29
  | 30 => some programNode30
  | 31 => some programNode31
  | 32 => some programNode32
  | 33 => some programNode33
  | 34 => some programNode34
  | 35 => some programNode35
  | 36 => some programNode36
  | 37 => some programNode37
  | 38 => some programNode38
  | 39 => some programNode39
  | 40 => some programNode40
  | 41 => some programNode41
  | 42 => some programNode42
  | 43 => some programNode43
  | 44 => some programNode44
  | 45 => some programNode45
  | 46 => some programNode46
  | 47 => some programNode47
  | 48 => some programNode48
  | 49 => some programNode49
  | 50 => some programNode50
  | 51 => some programNode51
  | 52 => some programNode52
  | 53 => some programNode53
  | 54 => some programNode54
  | 55 => some programNode55
  | 56 => some programNode56
  | 57 => some programNode57
  | 58 => some programNode58
  | 59 => some programNode59
  | 60 => some programNode60
  | 61 => some programNode61
  | 62 => some programNode62
  | 63 => some programNode63
  | 64 => some programNode64
  | 65 => some programNode65
  | 66 => some programNode66
  | 67 => some programNode67
  | 68 => some programNode68
  | 69 => some programNode69
  | 70 => some programNode70
  | 71 => some programNode71
  | 72 => some programNode72
  | 73 => some programNode73
  | 74 => some programNode74
  | 75 => some programNode75
  | 76 => some programNode76
  | 77 => some programNode77
  | 78 => some programNode78
  | 79 => some programNode79
  | 80 => some programNode80
  | 81 => some programNode81
  | 82 => some programNode82
  | 83 => some programNode83
  | 84 => some programNode84
  | 85 => some programNode85
  | 86 => some programNode86
  | 87 => some programNode87
  | 88 => some programNode88
  | 89 => some programNode89
  | 90 => some programNode90
  | 91 => some programNode91
  | 92 => some programNode92
  | 93 => some programNode93
  | 94 => some programNode94
  | 95 => some programNode95
  | 96 => some programNode96
  | 97 => some programNode97
  | 98 => some programNode98
  | 99 => some programNode99
  | 100 => some programNode100
  | 101 => some programNode101
  | 102 => some programNode102
  | 103 => some programNode103
  | 104 => some programNode104
  | 105 => some programNode105
  | 106 => some programNode106
  | 107 => some programNode107
  | 108 => some programNode108
  | 109 => some programNode109
  | 110 => some programNode110
  | 111 => some programNode111
  | 112 => some programNode112
  | 113 => some programNode113
  | 114 => some programNode114
  | 115 => some programNode115
  | 116 => some programNode116
  | 117 => some programNode117
  | 118 => some programNode118
  | 119 => some programNode119
  | 120 => some programNode120
  | 121 => some programNode121
  | 122 => some programNode122
  | 123 => some programNode123
  | 124 => some programNode124
  | 125 => some programNode125
  | 126 => some programNode126
  | 127 => some programNode127
  | 128 => some programNode128
  | 129 => some programNode129
  | 130 => some programNode130
  | 131 => some programNode131
  | 132 => some programNode132
  | 133 => some programNode133
  | 134 => some programNode134
  | 135 => some programNode135
  | 136 => some programNode136
  | 137 => some programNode137
  | 138 => some programNode138
  | 139 => some programNode139
  | 140 => some programNode140
  | 141 => some programNode141
  | 142 => some programNode142
  | 143 => some programNode143
  | 144 => some programNode144
  | 145 => some programNode145
  | 146 => some programNode146
  | 147 => some programNode147
  | 148 => some programNode148
  | 149 => some programNode149
  | 150 => some programNode150
  | 151 => some programNode151
  | 152 => some programNode152
  | 153 => some programNode153
  | 154 => some programNode154
  | 155 => some programNode155
  | 156 => some programNode156
  | 157 => some programNode157
  | 158 => some programNode158
  | 159 => some programNode159
  | 160 => some programNode160
  | 161 => some programNode161
  | 162 => some programNode162
  | 163 => some programNode163
  | 164 => some programNode164
  | 165 => some programNode165
  | 166 => some programNode166
  | 167 => some programNode167
  | 168 => some programNode168
  | 169 => some programNode169
  | 170 => some programNode170
  | 171 => some programNode171
  | 172 => some programNode172
  | 173 => some programNode173
  | 174 => some programNode174
  | 175 => some programNode175
  | 176 => some programNode176
  | 177 => some programNode177
  | 178 => some programNode178
  | 179 => some programNode179
  | _ => none
def albedoRangeProgram : RangeProgram := ⟨programExpressions,programNodes⟩
def albedoRangeProgramSize : Nat := 180
def albedoHalfProgramIndex (k : Fin 3) : Nat := ![35,36,37] k
theorem albedoHalfProgram_target (k : Fin 3) :
    albedoRangeProgram.expressions (albedoHalfProgramIndex k) = albedoHalfExpr k := by
  fin_cases k <;> rfl
def albedoFresnelProgramIndex : Nat := 61
theorem albedoFresnelProgram_target : albedoRangeProgram.expressions albedoFresnelProgramIndex =
    anisotropicFresnelExpr.substitute albedoPreparedScalarExpr := by rfl
def albedoReflectionProgramIndex (isotropic : Bool) : Nat := if isotropic then 151 else 89
theorem albedoReflectionProgram_target (isotropic : Bool) :
    albedoRangeProgram.expressions (albedoReflectionProgramIndex isotropic) =
      (if isotropic then (isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr else (anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr) := by
  cases isotropic <;> rfl
def albedoTransmissionProgramIndex (isotropic : Bool) : Nat := if isotropic then 175 else 116
theorem albedoTransmissionProgram_target (isotropic : Bool) :
    albedoRangeProgram.expressions (albedoTransmissionProgramIndex isotropic) =
      (if isotropic then isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr else (anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr) := by
  cases isotropic <;> rfl
def albedoJointProgramIndex : Nat := 179
theorem albedoJointProgram_target : albedoRangeProgram.expressions albedoJointProgramIndex = albedoPreparedJointExpr := by rfl
end MtlxSpec.Certified
