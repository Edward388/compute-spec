import One.G.SiluP.P11   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 24576 .. 26623 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p768 : chkP 24576 32 = true := by decide +kernel
theorem p769 : chkP 24608 32 = true := by decide +kernel
theorem p770 : chkP 24640 32 = true := by decide +kernel
theorem p771 : chkP 24672 32 = true := by decide +kernel
theorem p772 : chkP 24704 32 = true := by decide +kernel
theorem p773 : chkP 24736 32 = true := by decide +kernel
theorem p774 : chkP 24768 32 = true := by decide +kernel
theorem p775 : chkP 24800 32 = true := by decide +kernel
theorem p776 : chkP 24832 32 = true := by decide +kernel
theorem p777 : chkP 24864 32 = true := by decide +kernel
theorem p778 : chkP 24896 32 = true := by decide +kernel
theorem p779 : chkP 24928 32 = true := by decide +kernel
theorem p780 : chkP 24960 32 = true := by decide +kernel
theorem p781 : chkP 24992 32 = true := by decide +kernel
theorem p782 : chkP 25024 32 = true := by decide +kernel
theorem p783 : chkP 25056 32 = true := by decide +kernel
theorem p784 : chkP 25088 32 = true := by decide +kernel
theorem p785 : chkP 25120 32 = true := by decide +kernel
theorem p786 : chkP 25152 32 = true := by decide +kernel
theorem p787 : chkP 25184 32 = true := by decide +kernel
theorem p788 : chkP 25216 32 = true := by decide +kernel
theorem p789 : chkP 25248 32 = true := by decide +kernel
theorem p790 : chkP 25280 32 = true := by decide +kernel
theorem p791 : chkP 25312 32 = true := by decide +kernel
theorem p792 : chkP 25344 32 = true := by decide +kernel
theorem p793 : chkP 25376 32 = true := by decide +kernel
theorem p794 : chkP 25408 32 = true := by decide +kernel
theorem p795 : chkP 25440 32 = true := by decide +kernel
theorem p796 : chkP 25472 32 = true := by decide +kernel
theorem p797 : chkP 25504 32 = true := by decide +kernel
theorem p798 : chkP 25536 32 = true := by decide +kernel
theorem p799 : chkP 25568 32 = true := by decide +kernel
theorem p800 : chkP 25600 32 = true := by decide +kernel
theorem p801 : chkP 25632 32 = true := by decide +kernel
theorem p802 : chkP 25664 32 = true := by decide +kernel
theorem p803 : chkP 25696 32 = true := by decide +kernel
theorem p804 : chkP 25728 32 = true := by decide +kernel
theorem p805 : chkP 25760 32 = true := by decide +kernel
theorem p806 : chkP 25792 32 = true := by decide +kernel
theorem p807 : chkP 25824 32 = true := by decide +kernel
theorem p808 : chkP 25856 32 = true := by decide +kernel
theorem p809 : chkP 25888 32 = true := by decide +kernel
theorem p810 : chkP 25920 32 = true := by decide +kernel
theorem p811 : chkP 25952 32 = true := by decide +kernel
theorem p812 : chkP 25984 32 = true := by decide +kernel
theorem p813 : chkP 26016 32 = true := by decide +kernel
theorem p814 : chkP 26048 32 = true := by decide +kernel
theorem p815 : chkP 26080 32 = true := by decide +kernel
theorem p816 : chkP 26112 32 = true := by decide +kernel
theorem p817 : chkP 26144 32 = true := by decide +kernel
theorem p818 : chkP 26176 32 = true := by decide +kernel
theorem p819 : chkP 26208 32 = true := by decide +kernel
theorem p820 : chkP 26240 32 = true := by decide +kernel
theorem p821 : chkP 26272 32 = true := by decide +kernel
theorem p822 : chkP 26304 32 = true := by decide +kernel
theorem p823 : chkP 26336 32 = true := by decide +kernel
theorem p824 : chkP 26368 32 = true := by decide +kernel
theorem p825 : chkP 26400 32 = true := by decide +kernel
theorem p826 : chkP 26432 32 = true := by decide +kernel
theorem p827 : chkP 26464 32 = true := by decide +kernel
theorem p828 : chkP 26496 32 = true := by decide +kernel
theorem p829 : chkP 26528 32 = true := by decide +kernel
theorem p830 : chkP 26560 32 = true := by decide +kernel
theorem p831 : chkP 26592 32 = true := by decide +kernel

end One.G.SLP
