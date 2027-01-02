import One.G.SiluP.P03   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 8192 .. 10239 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p256 : chkP 8192 32 = true := by decide +kernel
theorem p257 : chkP 8224 32 = true := by decide +kernel
theorem p258 : chkP 8256 32 = true := by decide +kernel
theorem p259 : chkP 8288 32 = true := by decide +kernel
theorem p260 : chkP 8320 32 = true := by decide +kernel
theorem p261 : chkP 8352 32 = true := by decide +kernel
theorem p262 : chkP 8384 32 = true := by decide +kernel
theorem p263 : chkP 8416 32 = true := by decide +kernel
theorem p264 : chkP 8448 32 = true := by decide +kernel
theorem p265 : chkP 8480 32 = true := by decide +kernel
theorem p266 : chkP 8512 32 = true := by decide +kernel
theorem p267 : chkP 8544 32 = true := by decide +kernel
theorem p268 : chkP 8576 32 = true := by decide +kernel
theorem p269 : chkP 8608 32 = true := by decide +kernel
theorem p270 : chkP 8640 32 = true := by decide +kernel
theorem p271 : chkP 8672 32 = true := by decide +kernel
theorem p272 : chkP 8704 32 = true := by decide +kernel
theorem p273 : chkP 8736 32 = true := by decide +kernel
theorem p274 : chkP 8768 32 = true := by decide +kernel
theorem p275 : chkP 8800 32 = true := by decide +kernel
theorem p276 : chkP 8832 32 = true := by decide +kernel
theorem p277 : chkP 8864 32 = true := by decide +kernel
theorem p278 : chkP 8896 32 = true := by decide +kernel
theorem p279 : chkP 8928 32 = true := by decide +kernel
theorem p280 : chkP 8960 32 = true := by decide +kernel
theorem p281 : chkP 8992 32 = true := by decide +kernel
theorem p282 : chkP 9024 32 = true := by decide +kernel
theorem p283 : chkP 9056 32 = true := by decide +kernel
theorem p284 : chkP 9088 32 = true := by decide +kernel
theorem p285 : chkP 9120 32 = true := by decide +kernel
theorem p286 : chkP 9152 32 = true := by decide +kernel
theorem p287 : chkP 9184 32 = true := by decide +kernel
theorem p288 : chkP 9216 32 = true := by decide +kernel
theorem p289 : chkP 9248 32 = true := by decide +kernel
theorem p290 : chkP 9280 32 = true := by decide +kernel
theorem p291 : chkP 9312 32 = true := by decide +kernel
theorem p292 : chkP 9344 32 = true := by decide +kernel
theorem p293 : chkP 9376 32 = true := by decide +kernel
theorem p294 : chkP 9408 32 = true := by decide +kernel
theorem p295 : chkP 9440 32 = true := by decide +kernel
theorem p296 : chkP 9472 32 = true := by decide +kernel
theorem p297 : chkP 9504 32 = true := by decide +kernel
theorem p298 : chkP 9536 32 = true := by decide +kernel
theorem p299 : chkP 9568 32 = true := by decide +kernel
theorem p300 : chkP 9600 32 = true := by decide +kernel
theorem p301 : chkP 9632 32 = true := by decide +kernel
theorem p302 : chkP 9664 32 = true := by decide +kernel
theorem p303 : chkP 9696 32 = true := by decide +kernel
theorem p304 : chkP 9728 32 = true := by decide +kernel
theorem p305 : chkP 9760 32 = true := by decide +kernel
theorem p306 : chkP 9792 32 = true := by decide +kernel
theorem p307 : chkP 9824 32 = true := by decide +kernel
theorem p308 : chkP 9856 32 = true := by decide +kernel
theorem p309 : chkP 9888 32 = true := by decide +kernel
theorem p310 : chkP 9920 32 = true := by decide +kernel
theorem p311 : chkP 9952 32 = true := by decide +kernel
theorem p312 : chkP 9984 32 = true := by decide +kernel
theorem p313 : chkP 10016 32 = true := by decide +kernel
theorem p314 : chkP 10048 32 = true := by decide +kernel
theorem p315 : chkP 10080 32 = true := by decide +kernel
theorem p316 : chkP 10112 32 = true := by decide +kernel
theorem p317 : chkP 10144 32 = true := by decide +kernel
theorem p318 : chkP 10176 32 = true := by decide +kernel
theorem p319 : chkP 10208 32 = true := by decide +kernel

end One.G.SLP
