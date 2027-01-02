import One.G.SiluP.P10   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 22528 .. 24575 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p704 : chkP 22528 32 = true := by decide +kernel
theorem p705 : chkP 22560 32 = true := by decide +kernel
theorem p706 : chkP 22592 32 = true := by decide +kernel
theorem p707 : chkP 22624 32 = true := by decide +kernel
theorem p708 : chkP 22656 32 = true := by decide +kernel
theorem p709 : chkP 22688 32 = true := by decide +kernel
theorem p710 : chkP 22720 32 = true := by decide +kernel
theorem p711 : chkP 22752 32 = true := by decide +kernel
theorem p712 : chkP 22784 32 = true := by decide +kernel
theorem p713 : chkP 22816 32 = true := by decide +kernel
theorem p714 : chkP 22848 32 = true := by decide +kernel
theorem p715 : chkP 22880 32 = true := by decide +kernel
theorem p716 : chkP 22912 32 = true := by decide +kernel
theorem p717 : chkP 22944 32 = true := by decide +kernel
theorem p718 : chkP 22976 32 = true := by decide +kernel
theorem p719 : chkP 23008 32 = true := by decide +kernel
theorem p720 : chkP 23040 32 = true := by decide +kernel
theorem p721 : chkP 23072 32 = true := by decide +kernel
theorem p722 : chkP 23104 32 = true := by decide +kernel
theorem p723 : chkP 23136 32 = true := by decide +kernel
theorem p724 : chkP 23168 32 = true := by decide +kernel
theorem p725 : chkP 23200 32 = true := by decide +kernel
theorem p726 : chkP 23232 32 = true := by decide +kernel
theorem p727 : chkP 23264 32 = true := by decide +kernel
theorem p728 : chkP 23296 32 = true := by decide +kernel
theorem p729 : chkP 23328 32 = true := by decide +kernel
theorem p730 : chkP 23360 32 = true := by decide +kernel
theorem p731 : chkP 23392 32 = true := by decide +kernel
theorem p732 : chkP 23424 32 = true := by decide +kernel
theorem p733 : chkP 23456 32 = true := by decide +kernel
theorem p734 : chkP 23488 32 = true := by decide +kernel
theorem p735 : chkP 23520 32 = true := by decide +kernel
theorem p736 : chkP 23552 32 = true := by decide +kernel
theorem p737 : chkP 23584 32 = true := by decide +kernel
theorem p738 : chkP 23616 32 = true := by decide +kernel
theorem p739 : chkP 23648 32 = true := by decide +kernel
theorem p740 : chkP 23680 32 = true := by decide +kernel
theorem p741 : chkP 23712 32 = true := by decide +kernel
theorem p742 : chkP 23744 32 = true := by decide +kernel
theorem p743 : chkP 23776 32 = true := by decide +kernel
theorem p744 : chkP 23808 32 = true := by decide +kernel
theorem p745 : chkP 23840 32 = true := by decide +kernel
theorem p746 : chkP 23872 32 = true := by decide +kernel
theorem p747 : chkP 23904 32 = true := by decide +kernel
theorem p748 : chkP 23936 32 = true := by decide +kernel
theorem p749 : chkP 23968 32 = true := by decide +kernel
theorem p750 : chkP 24000 32 = true := by decide +kernel
theorem p751 : chkP 24032 32 = true := by decide +kernel
theorem p752 : chkP 24064 32 = true := by decide +kernel
theorem p753 : chkP 24096 32 = true := by decide +kernel
theorem p754 : chkP 24128 32 = true := by decide +kernel
theorem p755 : chkP 24160 32 = true := by decide +kernel
theorem p756 : chkP 24192 32 = true := by decide +kernel
theorem p757 : chkP 24224 32 = true := by decide +kernel
theorem p758 : chkP 24256 32 = true := by decide +kernel
theorem p759 : chkP 24288 32 = true := by decide +kernel
theorem p760 : chkP 24320 32 = true := by decide +kernel
theorem p761 : chkP 24352 32 = true := by decide +kernel
theorem p762 : chkP 24384 32 = true := by decide +kernel
theorem p763 : chkP 24416 32 = true := by decide +kernel
theorem p764 : chkP 24448 32 = true := by decide +kernel
theorem p765 : chkP 24480 32 = true := by decide +kernel
theorem p766 : chkP 24512 32 = true := by decide +kernel
theorem p767 : chkP 24544 32 = true := by decide +kernel

end One.G.SLP
