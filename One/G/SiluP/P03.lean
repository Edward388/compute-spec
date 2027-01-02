import One.G.SiluP.P02   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 6144 .. 8191 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p192 : chkP 6144 32 = true := by decide +kernel
theorem p193 : chkP 6176 32 = true := by decide +kernel
theorem p194 : chkP 6208 32 = true := by decide +kernel
theorem p195 : chkP 6240 32 = true := by decide +kernel
theorem p196 : chkP 6272 32 = true := by decide +kernel
theorem p197 : chkP 6304 32 = true := by decide +kernel
theorem p198 : chkP 6336 32 = true := by decide +kernel
theorem p199 : chkP 6368 32 = true := by decide +kernel
theorem p200 : chkP 6400 32 = true := by decide +kernel
theorem p201 : chkP 6432 32 = true := by decide +kernel
theorem p202 : chkP 6464 32 = true := by decide +kernel
theorem p203 : chkP 6496 32 = true := by decide +kernel
theorem p204 : chkP 6528 32 = true := by decide +kernel
theorem p205 : chkP 6560 32 = true := by decide +kernel
theorem p206 : chkP 6592 32 = true := by decide +kernel
theorem p207 : chkP 6624 32 = true := by decide +kernel
theorem p208 : chkP 6656 32 = true := by decide +kernel
theorem p209 : chkP 6688 32 = true := by decide +kernel
theorem p210 : chkP 6720 32 = true := by decide +kernel
theorem p211 : chkP 6752 32 = true := by decide +kernel
theorem p212 : chkP 6784 32 = true := by decide +kernel
theorem p213 : chkP 6816 32 = true := by decide +kernel
theorem p214 : chkP 6848 32 = true := by decide +kernel
theorem p215 : chkP 6880 32 = true := by decide +kernel
theorem p216 : chkP 6912 32 = true := by decide +kernel
theorem p217 : chkP 6944 32 = true := by decide +kernel
theorem p218 : chkP 6976 32 = true := by decide +kernel
theorem p219 : chkP 7008 32 = true := by decide +kernel
theorem p220 : chkP 7040 32 = true := by decide +kernel
theorem p221 : chkP 7072 32 = true := by decide +kernel
theorem p222 : chkP 7104 32 = true := by decide +kernel
theorem p223 : chkP 7136 32 = true := by decide +kernel
theorem p224 : chkP 7168 32 = true := by decide +kernel
theorem p225 : chkP 7200 32 = true := by decide +kernel
theorem p226 : chkP 7232 32 = true := by decide +kernel
theorem p227 : chkP 7264 32 = true := by decide +kernel
theorem p228 : chkP 7296 32 = true := by decide +kernel
theorem p229 : chkP 7328 32 = true := by decide +kernel
theorem p230 : chkP 7360 32 = true := by decide +kernel
theorem p231 : chkP 7392 32 = true := by decide +kernel
theorem p232 : chkP 7424 32 = true := by decide +kernel
theorem p233 : chkP 7456 32 = true := by decide +kernel
theorem p234 : chkP 7488 32 = true := by decide +kernel
theorem p235 : chkP 7520 32 = true := by decide +kernel
theorem p236 : chkP 7552 32 = true := by decide +kernel
theorem p237 : chkP 7584 32 = true := by decide +kernel
theorem p238 : chkP 7616 32 = true := by decide +kernel
theorem p239 : chkP 7648 32 = true := by decide +kernel
theorem p240 : chkP 7680 32 = true := by decide +kernel
theorem p241 : chkP 7712 32 = true := by decide +kernel
theorem p242 : chkP 7744 32 = true := by decide +kernel
theorem p243 : chkP 7776 32 = true := by decide +kernel
theorem p244 : chkP 7808 32 = true := by decide +kernel
theorem p245 : chkP 7840 32 = true := by decide +kernel
theorem p246 : chkP 7872 32 = true := by decide +kernel
theorem p247 : chkP 7904 32 = true := by decide +kernel
theorem p248 : chkP 7936 32 = true := by decide +kernel
theorem p249 : chkP 7968 32 = true := by decide +kernel
theorem p250 : chkP 8000 32 = true := by decide +kernel
theorem p251 : chkP 8032 32 = true := by decide +kernel
theorem p252 : chkP 8064 32 = true := by decide +kernel
theorem p253 : chkP 8096 32 = true := by decide +kernel
theorem p254 : chkP 8128 32 = true := by decide +kernel
theorem p255 : chkP 8160 32 = true := by decide +kernel

end One.G.SLP
