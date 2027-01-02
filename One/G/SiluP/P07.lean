import One.G.SiluP.P06   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 14336 .. 16383 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p448 : chkP 14336 32 = true := by decide +kernel
theorem p449 : chkP 14368 32 = true := by decide +kernel
theorem p450 : chkP 14400 32 = true := by decide +kernel
theorem p451 : chkP 14432 32 = true := by decide +kernel
theorem p452 : chkP 14464 32 = true := by decide +kernel
theorem p453 : chkP 14496 32 = true := by decide +kernel
theorem p454 : chkP 14528 32 = true := by decide +kernel
theorem p455 : chkP 14560 32 = true := by decide +kernel
theorem p456 : chkP 14592 32 = true := by decide +kernel
theorem p457 : chkP 14624 32 = true := by decide +kernel
theorem p458 : chkP 14656 32 = true := by decide +kernel
theorem p459 : chkP 14688 32 = true := by decide +kernel
theorem p460 : chkP 14720 32 = true := by decide +kernel
theorem p461 : chkP 14752 32 = true := by decide +kernel
theorem p462 : chkP 14784 32 = true := by decide +kernel
theorem p463 : chkP 14816 32 = true := by decide +kernel
theorem p464 : chkP 14848 32 = true := by decide +kernel
theorem p465 : chkP 14880 32 = true := by decide +kernel
theorem p466 : chkP 14912 32 = true := by decide +kernel
theorem p467 : chkP 14944 32 = true := by decide +kernel
theorem p468 : chkP 14976 32 = true := by decide +kernel
theorem p469 : chkP 15008 32 = true := by decide +kernel
theorem p470 : chkP 15040 32 = true := by decide +kernel
theorem p471 : chkP 15072 32 = true := by decide +kernel
theorem p472 : chkP 15104 32 = true := by decide +kernel
theorem p473 : chkP 15136 32 = true := by decide +kernel
theorem p474 : chkP 15168 32 = true := by decide +kernel
theorem p475 : chkP 15200 32 = true := by decide +kernel
theorem p476 : chkP 15232 32 = true := by decide +kernel
theorem p477 : chkP 15264 32 = true := by decide +kernel
theorem p478 : chkP 15296 32 = true := by decide +kernel
theorem p479 : chkP 15328 32 = true := by decide +kernel
theorem p480 : chkP 15360 32 = true := by decide +kernel
theorem p481 : chkP 15392 32 = true := by decide +kernel
theorem p482 : chkP 15424 32 = true := by decide +kernel
theorem p483 : chkP 15456 32 = true := by decide +kernel
theorem p484 : chkP 15488 32 = true := by decide +kernel
theorem p485 : chkP 15520 32 = true := by decide +kernel
theorem p486 : chkP 15552 32 = true := by decide +kernel
theorem p487 : chkP 15584 32 = true := by decide +kernel
theorem p488 : chkP 15616 32 = true := by decide +kernel
theorem p489 : chkP 15648 32 = true := by decide +kernel
theorem p490 : chkP 15680 32 = true := by decide +kernel
theorem p491 : chkP 15712 32 = true := by decide +kernel
theorem p492 : chkP 15744 32 = true := by decide +kernel
theorem p493 : chkP 15776 32 = true := by decide +kernel
theorem p494 : chkP 15808 32 = true := by decide +kernel
theorem p495 : chkP 15840 32 = true := by decide +kernel
theorem p496 : chkP 15872 32 = true := by decide +kernel
theorem p497 : chkP 15904 32 = true := by decide +kernel
theorem p498 : chkP 15936 32 = true := by decide +kernel
theorem p499 : chkP 15968 32 = true := by decide +kernel
theorem p500 : chkP 16000 32 = true := by decide +kernel
theorem p501 : chkP 16032 32 = true := by decide +kernel
theorem p502 : chkP 16064 32 = true := by decide +kernel
theorem p503 : chkP 16096 32 = true := by decide +kernel
theorem p504 : chkP 16128 32 = true := by decide +kernel
theorem p505 : chkP 16160 32 = true := by decide +kernel
theorem p506 : chkP 16192 32 = true := by decide +kernel
theorem p507 : chkP 16224 32 = true := by decide +kernel
theorem p508 : chkP 16256 32 = true := by decide +kernel
theorem p509 : chkP 16288 32 = true := by decide +kernel
theorem p510 : chkP 16320 32 = true := by decide +kernel
theorem p511 : chkP 16352 32 = true := by decide +kernel

end One.G.SLP
