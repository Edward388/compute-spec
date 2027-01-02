import One.G.SiluP.P01   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 4096 .. 6143 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p128 : chkP 4096 32 = true := by decide +kernel
theorem p129 : chkP 4128 32 = true := by decide +kernel
theorem p130 : chkP 4160 32 = true := by decide +kernel
theorem p131 : chkP 4192 32 = true := by decide +kernel
theorem p132 : chkP 4224 32 = true := by decide +kernel
theorem p133 : chkP 4256 32 = true := by decide +kernel
theorem p134 : chkP 4288 32 = true := by decide +kernel
theorem p135 : chkP 4320 32 = true := by decide +kernel
theorem p136 : chkP 4352 32 = true := by decide +kernel
theorem p137 : chkP 4384 32 = true := by decide +kernel
theorem p138 : chkP 4416 32 = true := by decide +kernel
theorem p139 : chkP 4448 32 = true := by decide +kernel
theorem p140 : chkP 4480 32 = true := by decide +kernel
theorem p141 : chkP 4512 32 = true := by decide +kernel
theorem p142 : chkP 4544 32 = true := by decide +kernel
theorem p143 : chkP 4576 32 = true := by decide +kernel
theorem p144 : chkP 4608 32 = true := by decide +kernel
theorem p145 : chkP 4640 32 = true := by decide +kernel
theorem p146 : chkP 4672 32 = true := by decide +kernel
theorem p147 : chkP 4704 32 = true := by decide +kernel
theorem p148 : chkP 4736 32 = true := by decide +kernel
theorem p149 : chkP 4768 32 = true := by decide +kernel
theorem p150 : chkP 4800 32 = true := by decide +kernel
theorem p151 : chkP 4832 32 = true := by decide +kernel
theorem p152 : chkP 4864 32 = true := by decide +kernel
theorem p153 : chkP 4896 32 = true := by decide +kernel
theorem p154 : chkP 4928 32 = true := by decide +kernel
theorem p155 : chkP 4960 32 = true := by decide +kernel
theorem p156 : chkP 4992 32 = true := by decide +kernel
theorem p157 : chkP 5024 32 = true := by decide +kernel
theorem p158 : chkP 5056 32 = true := by decide +kernel
theorem p159 : chkP 5088 32 = true := by decide +kernel
theorem p160 : chkP 5120 32 = true := by decide +kernel
theorem p161 : chkP 5152 32 = true := by decide +kernel
theorem p162 : chkP 5184 32 = true := by decide +kernel
theorem p163 : chkP 5216 32 = true := by decide +kernel
theorem p164 : chkP 5248 32 = true := by decide +kernel
theorem p165 : chkP 5280 32 = true := by decide +kernel
theorem p166 : chkP 5312 32 = true := by decide +kernel
theorem p167 : chkP 5344 32 = true := by decide +kernel
theorem p168 : chkP 5376 32 = true := by decide +kernel
theorem p169 : chkP 5408 32 = true := by decide +kernel
theorem p170 : chkP 5440 32 = true := by decide +kernel
theorem p171 : chkP 5472 32 = true := by decide +kernel
theorem p172 : chkP 5504 32 = true := by decide +kernel
theorem p173 : chkP 5536 32 = true := by decide +kernel
theorem p174 : chkP 5568 32 = true := by decide +kernel
theorem p175 : chkP 5600 32 = true := by decide +kernel
theorem p176 : chkP 5632 32 = true := by decide +kernel
theorem p177 : chkP 5664 32 = true := by decide +kernel
theorem p178 : chkP 5696 32 = true := by decide +kernel
theorem p179 : chkP 5728 32 = true := by decide +kernel
theorem p180 : chkP 5760 32 = true := by decide +kernel
theorem p181 : chkP 5792 32 = true := by decide +kernel
theorem p182 : chkP 5824 32 = true := by decide +kernel
theorem p183 : chkP 5856 32 = true := by decide +kernel
theorem p184 : chkP 5888 32 = true := by decide +kernel
theorem p185 : chkP 5920 32 = true := by decide +kernel
theorem p186 : chkP 5952 32 = true := by decide +kernel
theorem p187 : chkP 5984 32 = true := by decide +kernel
theorem p188 : chkP 6016 32 = true := by decide +kernel
theorem p189 : chkP 6048 32 = true := by decide +kernel
theorem p190 : chkP 6080 32 = true := by decide +kernel
theorem p191 : chkP 6112 32 = true := by decide +kernel

end One.G.SLP
