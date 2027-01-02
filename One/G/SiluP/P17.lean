import One.G.SiluP.P16   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 34816 .. 36863 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1088 : chkP 34816 32 = true := by decide +kernel
theorem p1089 : chkP 34848 32 = true := by decide +kernel
theorem p1090 : chkP 34880 32 = true := by decide +kernel
theorem p1091 : chkP 34912 32 = true := by decide +kernel
theorem p1092 : chkP 34944 32 = true := by decide +kernel
theorem p1093 : chkP 34976 32 = true := by decide +kernel
theorem p1094 : chkP 35008 32 = true := by decide +kernel
theorem p1095 : chkP 35040 32 = true := by decide +kernel
theorem p1096 : chkP 35072 32 = true := by decide +kernel
theorem p1097 : chkP 35104 32 = true := by decide +kernel
theorem p1098 : chkP 35136 32 = true := by decide +kernel
theorem p1099 : chkP 35168 32 = true := by decide +kernel
theorem p1100 : chkP 35200 32 = true := by decide +kernel
theorem p1101 : chkP 35232 32 = true := by decide +kernel
theorem p1102 : chkP 35264 32 = true := by decide +kernel
theorem p1103 : chkP 35296 32 = true := by decide +kernel
theorem p1104 : chkP 35328 32 = true := by decide +kernel
theorem p1105 : chkP 35360 32 = true := by decide +kernel
theorem p1106 : chkP 35392 32 = true := by decide +kernel
theorem p1107 : chkP 35424 32 = true := by decide +kernel
theorem p1108 : chkP 35456 32 = true := by decide +kernel
theorem p1109 : chkP 35488 32 = true := by decide +kernel
theorem p1110 : chkP 35520 32 = true := by decide +kernel
theorem p1111 : chkP 35552 32 = true := by decide +kernel
theorem p1112 : chkP 35584 32 = true := by decide +kernel
theorem p1113 : chkP 35616 32 = true := by decide +kernel
theorem p1114 : chkP 35648 32 = true := by decide +kernel
theorem p1115 : chkP 35680 32 = true := by decide +kernel
theorem p1116 : chkP 35712 32 = true := by decide +kernel
theorem p1117 : chkP 35744 32 = true := by decide +kernel
theorem p1118 : chkP 35776 32 = true := by decide +kernel
theorem p1119 : chkP 35808 32 = true := by decide +kernel
theorem p1120 : chkP 35840 32 = true := by decide +kernel
theorem p1121 : chkP 35872 32 = true := by decide +kernel
theorem p1122 : chkP 35904 32 = true := by decide +kernel
theorem p1123 : chkP 35936 32 = true := by decide +kernel
theorem p1124 : chkP 35968 32 = true := by decide +kernel
theorem p1125 : chkP 36000 32 = true := by decide +kernel
theorem p1126 : chkP 36032 32 = true := by decide +kernel
theorem p1127 : chkP 36064 32 = true := by decide +kernel
theorem p1128 : chkP 36096 32 = true := by decide +kernel
theorem p1129 : chkP 36128 32 = true := by decide +kernel
theorem p1130 : chkP 36160 32 = true := by decide +kernel
theorem p1131 : chkP 36192 32 = true := by decide +kernel
theorem p1132 : chkP 36224 32 = true := by decide +kernel
theorem p1133 : chkP 36256 32 = true := by decide +kernel
theorem p1134 : chkP 36288 32 = true := by decide +kernel
theorem p1135 : chkP 36320 32 = true := by decide +kernel
theorem p1136 : chkP 36352 32 = true := by decide +kernel
theorem p1137 : chkP 36384 32 = true := by decide +kernel
theorem p1138 : chkP 36416 32 = true := by decide +kernel
theorem p1139 : chkP 36448 32 = true := by decide +kernel
theorem p1140 : chkP 36480 32 = true := by decide +kernel
theorem p1141 : chkP 36512 32 = true := by decide +kernel
theorem p1142 : chkP 36544 32 = true := by decide +kernel
theorem p1143 : chkP 36576 32 = true := by decide +kernel
theorem p1144 : chkP 36608 32 = true := by decide +kernel
theorem p1145 : chkP 36640 32 = true := by decide +kernel
theorem p1146 : chkP 36672 32 = true := by decide +kernel
theorem p1147 : chkP 36704 32 = true := by decide +kernel
theorem p1148 : chkP 36736 32 = true := by decide +kernel
theorem p1149 : chkP 36768 32 = true := by decide +kernel
theorem p1150 : chkP 36800 32 = true := by decide +kernel
theorem p1151 : chkP 36832 32 = true := by decide +kernel

end One.G.SLP
