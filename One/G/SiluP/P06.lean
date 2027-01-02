import One.G.SiluP.P05   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 12288 .. 14335 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p384 : chkP 12288 32 = true := by decide +kernel
theorem p385 : chkP 12320 32 = true := by decide +kernel
theorem p386 : chkP 12352 32 = true := by decide +kernel
theorem p387 : chkP 12384 32 = true := by decide +kernel
theorem p388 : chkP 12416 32 = true := by decide +kernel
theorem p389 : chkP 12448 32 = true := by decide +kernel
theorem p390 : chkP 12480 32 = true := by decide +kernel
theorem p391 : chkP 12512 32 = true := by decide +kernel
theorem p392 : chkP 12544 32 = true := by decide +kernel
theorem p393 : chkP 12576 32 = true := by decide +kernel
theorem p394 : chkP 12608 32 = true := by decide +kernel
theorem p395 : chkP 12640 32 = true := by decide +kernel
theorem p396 : chkP 12672 32 = true := by decide +kernel
theorem p397 : chkP 12704 32 = true := by decide +kernel
theorem p398 : chkP 12736 32 = true := by decide +kernel
theorem p399 : chkP 12768 32 = true := by decide +kernel
theorem p400 : chkP 12800 32 = true := by decide +kernel
theorem p401 : chkP 12832 32 = true := by decide +kernel
theorem p402 : chkP 12864 32 = true := by decide +kernel
theorem p403 : chkP 12896 32 = true := by decide +kernel
theorem p404 : chkP 12928 32 = true := by decide +kernel
theorem p405 : chkP 12960 32 = true := by decide +kernel
theorem p406 : chkP 12992 32 = true := by decide +kernel
theorem p407 : chkP 13024 32 = true := by decide +kernel
theorem p408 : chkP 13056 32 = true := by decide +kernel
theorem p409 : chkP 13088 32 = true := by decide +kernel
theorem p410 : chkP 13120 32 = true := by decide +kernel
theorem p411 : chkP 13152 32 = true := by decide +kernel
theorem p412 : chkP 13184 32 = true := by decide +kernel
theorem p413 : chkP 13216 32 = true := by decide +kernel
theorem p414 : chkP 13248 32 = true := by decide +kernel
theorem p415 : chkP 13280 32 = true := by decide +kernel
theorem p416 : chkP 13312 32 = true := by decide +kernel
theorem p417 : chkP 13344 32 = true := by decide +kernel
theorem p418 : chkP 13376 32 = true := by decide +kernel
theorem p419 : chkP 13408 32 = true := by decide +kernel
theorem p420 : chkP 13440 32 = true := by decide +kernel
theorem p421 : chkP 13472 32 = true := by decide +kernel
theorem p422 : chkP 13504 32 = true := by decide +kernel
theorem p423 : chkP 13536 32 = true := by decide +kernel
theorem p424 : chkP 13568 32 = true := by decide +kernel
theorem p425 : chkP 13600 32 = true := by decide +kernel
theorem p426 : chkP 13632 32 = true := by decide +kernel
theorem p427 : chkP 13664 32 = true := by decide +kernel
theorem p428 : chkP 13696 32 = true := by decide +kernel
theorem p429 : chkP 13728 32 = true := by decide +kernel
theorem p430 : chkP 13760 32 = true := by decide +kernel
theorem p431 : chkP 13792 32 = true := by decide +kernel
theorem p432 : chkP 13824 32 = true := by decide +kernel
theorem p433 : chkP 13856 32 = true := by decide +kernel
theorem p434 : chkP 13888 32 = true := by decide +kernel
theorem p435 : chkP 13920 32 = true := by decide +kernel
theorem p436 : chkP 13952 32 = true := by decide +kernel
theorem p437 : chkP 13984 32 = true := by decide +kernel
theorem p438 : chkP 14016 32 = true := by decide +kernel
theorem p439 : chkP 14048 32 = true := by decide +kernel
theorem p440 : chkP 14080 32 = true := by decide +kernel
theorem p441 : chkP 14112 32 = true := by decide +kernel
theorem p442 : chkP 14144 32 = true := by decide +kernel
theorem p443 : chkP 14176 32 = true := by decide +kernel
theorem p444 : chkP 14208 32 = true := by decide +kernel
theorem p445 : chkP 14240 32 = true := by decide +kernel
theorem p446 : chkP 14272 32 = true := by decide +kernel
theorem p447 : chkP 14304 32 = true := by decide +kernel

end One.G.SLP
