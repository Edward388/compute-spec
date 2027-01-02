import One.G.SiluP.P09   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 20480 .. 22527 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p640 : chkP 20480 32 = true := by decide +kernel
theorem p641 : chkP 20512 32 = true := by decide +kernel
theorem p642 : chkP 20544 32 = true := by decide +kernel
theorem p643 : chkP 20576 32 = true := by decide +kernel
theorem p644 : chkP 20608 32 = true := by decide +kernel
theorem p645 : chkP 20640 32 = true := by decide +kernel
theorem p646 : chkP 20672 32 = true := by decide +kernel
theorem p647 : chkP 20704 32 = true := by decide +kernel
theorem p648 : chkP 20736 32 = true := by decide +kernel
theorem p649 : chkP 20768 32 = true := by decide +kernel
theorem p650 : chkP 20800 32 = true := by decide +kernel
theorem p651 : chkP 20832 32 = true := by decide +kernel
theorem p652 : chkP 20864 32 = true := by decide +kernel
theorem p653 : chkP 20896 32 = true := by decide +kernel
theorem p654 : chkP 20928 32 = true := by decide +kernel
theorem p655 : chkP 20960 32 = true := by decide +kernel
theorem p656 : chkP 20992 32 = true := by decide +kernel
theorem p657 : chkP 21024 32 = true := by decide +kernel
theorem p658 : chkP 21056 32 = true := by decide +kernel
theorem p659 : chkP 21088 32 = true := by decide +kernel
theorem p660 : chkP 21120 32 = true := by decide +kernel
theorem p661 : chkP 21152 32 = true := by decide +kernel
theorem p662 : chkP 21184 32 = true := by decide +kernel
theorem p663 : chkP 21216 32 = true := by decide +kernel
theorem p664 : chkP 21248 32 = true := by decide +kernel
theorem p665 : chkP 21280 32 = true := by decide +kernel
theorem p666 : chkP 21312 32 = true := by decide +kernel
theorem p667 : chkP 21344 32 = true := by decide +kernel
theorem p668 : chkP 21376 32 = true := by decide +kernel
theorem p669 : chkP 21408 32 = true := by decide +kernel
theorem p670 : chkP 21440 32 = true := by decide +kernel
theorem p671 : chkP 21472 32 = true := by decide +kernel
theorem p672 : chkP 21504 32 = true := by decide +kernel
theorem p673 : chkP 21536 32 = true := by decide +kernel
theorem p674 : chkP 21568 32 = true := by decide +kernel
theorem p675 : chkP 21600 32 = true := by decide +kernel
theorem p676 : chkP 21632 32 = true := by decide +kernel
theorem p677 : chkP 21664 32 = true := by decide +kernel
theorem p678 : chkP 21696 32 = true := by decide +kernel
theorem p679 : chkP 21728 32 = true := by decide +kernel
theorem p680 : chkP 21760 32 = true := by decide +kernel
theorem p681 : chkP 21792 32 = true := by decide +kernel
theorem p682 : chkP 21824 32 = true := by decide +kernel
theorem p683 : chkP 21856 32 = true := by decide +kernel
theorem p684 : chkP 21888 32 = true := by decide +kernel
theorem p685 : chkP 21920 32 = true := by decide +kernel
theorem p686 : chkP 21952 32 = true := by decide +kernel
theorem p687 : chkP 21984 32 = true := by decide +kernel
theorem p688 : chkP 22016 32 = true := by decide +kernel
theorem p689 : chkP 22048 32 = true := by decide +kernel
theorem p690 : chkP 22080 32 = true := by decide +kernel
theorem p691 : chkP 22112 32 = true := by decide +kernel
theorem p692 : chkP 22144 32 = true := by decide +kernel
theorem p693 : chkP 22176 32 = true := by decide +kernel
theorem p694 : chkP 22208 32 = true := by decide +kernel
theorem p695 : chkP 22240 32 = true := by decide +kernel
theorem p696 : chkP 22272 32 = true := by decide +kernel
theorem p697 : chkP 22304 32 = true := by decide +kernel
theorem p698 : chkP 22336 32 = true := by decide +kernel
theorem p699 : chkP 22368 32 = true := by decide +kernel
theorem p700 : chkP 22400 32 = true := by decide +kernel
theorem p701 : chkP 22432 32 = true := by decide +kernel
theorem p702 : chkP 22464 32 = true := by decide +kernel
theorem p703 : chkP 22496 32 = true := by decide +kernel

end One.G.SLP
