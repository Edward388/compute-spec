import One.G.SiluP.P17   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 36864 .. 38911 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1152 : chkP 36864 32 = true := by decide +kernel
theorem p1153 : chkP 36896 32 = true := by decide +kernel
theorem p1154 : chkP 36928 32 = true := by decide +kernel
theorem p1155 : chkP 36960 32 = true := by decide +kernel
theorem p1156 : chkP 36992 32 = true := by decide +kernel
theorem p1157 : chkP 37024 32 = true := by decide +kernel
theorem p1158 : chkP 37056 32 = true := by decide +kernel
theorem p1159 : chkP 37088 32 = true := by decide +kernel
theorem p1160 : chkP 37120 32 = true := by decide +kernel
theorem p1161 : chkP 37152 32 = true := by decide +kernel
theorem p1162 : chkP 37184 32 = true := by decide +kernel
theorem p1163 : chkP 37216 32 = true := by decide +kernel
theorem p1164 : chkP 37248 32 = true := by decide +kernel
theorem p1165 : chkP 37280 32 = true := by decide +kernel
theorem p1166 : chkP 37312 32 = true := by decide +kernel
theorem p1167 : chkP 37344 32 = true := by decide +kernel
theorem p1168 : chkP 37376 32 = true := by decide +kernel
theorem p1169 : chkP 37408 32 = true := by decide +kernel
theorem p1170 : chkP 37440 32 = true := by decide +kernel
theorem p1171 : chkP 37472 32 = true := by decide +kernel
theorem p1172 : chkP 37504 32 = true := by decide +kernel
theorem p1173 : chkP 37536 32 = true := by decide +kernel
theorem p1174 : chkP 37568 32 = true := by decide +kernel
theorem p1175 : chkP 37600 32 = true := by decide +kernel
theorem p1176 : chkP 37632 32 = true := by decide +kernel
theorem p1177 : chkP 37664 32 = true := by decide +kernel
theorem p1178 : chkP 37696 32 = true := by decide +kernel
theorem p1179 : chkP 37728 32 = true := by decide +kernel
theorem p1180 : chkP 37760 32 = true := by decide +kernel
theorem p1181 : chkP 37792 32 = true := by decide +kernel
theorem p1182 : chkP 37824 32 = true := by decide +kernel
theorem p1183 : chkP 37856 32 = true := by decide +kernel
theorem p1184 : chkP 37888 32 = true := by decide +kernel
theorem p1185 : chkP 37920 32 = true := by decide +kernel
theorem p1186 : chkP 37952 32 = true := by decide +kernel
theorem p1187 : chkP 37984 32 = true := by decide +kernel
theorem p1188 : chkP 38016 32 = true := by decide +kernel
theorem p1189 : chkP 38048 32 = true := by decide +kernel
theorem p1190 : chkP 38080 32 = true := by decide +kernel
theorem p1191 : chkP 38112 32 = true := by decide +kernel
theorem p1192 : chkP 38144 32 = true := by decide +kernel
theorem p1193 : chkP 38176 32 = true := by decide +kernel
theorem p1194 : chkP 38208 32 = true := by decide +kernel
theorem p1195 : chkP 38240 32 = true := by decide +kernel
theorem p1196 : chkP 38272 32 = true := by decide +kernel
theorem p1197 : chkP 38304 32 = true := by decide +kernel
theorem p1198 : chkP 38336 32 = true := by decide +kernel
theorem p1199 : chkP 38368 32 = true := by decide +kernel
theorem p1200 : chkP 38400 32 = true := by decide +kernel
theorem p1201 : chkP 38432 32 = true := by decide +kernel
theorem p1202 : chkP 38464 32 = true := by decide +kernel
theorem p1203 : chkP 38496 32 = true := by decide +kernel
theorem p1204 : chkP 38528 32 = true := by decide +kernel
theorem p1205 : chkP 38560 32 = true := by decide +kernel
theorem p1206 : chkP 38592 32 = true := by decide +kernel
theorem p1207 : chkP 38624 32 = true := by decide +kernel
theorem p1208 : chkP 38656 32 = true := by decide +kernel
theorem p1209 : chkP 38688 32 = true := by decide +kernel
theorem p1210 : chkP 38720 32 = true := by decide +kernel
theorem p1211 : chkP 38752 32 = true := by decide +kernel
theorem p1212 : chkP 38784 32 = true := by decide +kernel
theorem p1213 : chkP 38816 32 = true := by decide +kernel
theorem p1214 : chkP 38848 32 = true := by decide +kernel
theorem p1215 : chkP 38880 32 = true := by decide +kernel

end One.G.SLP
