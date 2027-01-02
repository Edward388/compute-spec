import One.G.SiluP.P12   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 26624 .. 28671 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p832 : chkP 26624 32 = true := by decide +kernel
theorem p833 : chkP 26656 32 = true := by decide +kernel
theorem p834 : chkP 26688 32 = true := by decide +kernel
theorem p835 : chkP 26720 32 = true := by decide +kernel
theorem p836 : chkP 26752 32 = true := by decide +kernel
theorem p837 : chkP 26784 32 = true := by decide +kernel
theorem p838 : chkP 26816 32 = true := by decide +kernel
theorem p839 : chkP 26848 32 = true := by decide +kernel
theorem p840 : chkP 26880 32 = true := by decide +kernel
theorem p841 : chkP 26912 32 = true := by decide +kernel
theorem p842 : chkP 26944 32 = true := by decide +kernel
theorem p843 : chkP 26976 32 = true := by decide +kernel
theorem p844 : chkP 27008 32 = true := by decide +kernel
theorem p845 : chkP 27040 32 = true := by decide +kernel
theorem p846 : chkP 27072 32 = true := by decide +kernel
theorem p847 : chkP 27104 32 = true := by decide +kernel
theorem p848 : chkP 27136 32 = true := by decide +kernel
theorem p849 : chkP 27168 32 = true := by decide +kernel
theorem p850 : chkP 27200 32 = true := by decide +kernel
theorem p851 : chkP 27232 32 = true := by decide +kernel
theorem p852 : chkP 27264 32 = true := by decide +kernel
theorem p853 : chkP 27296 32 = true := by decide +kernel
theorem p854 : chkP 27328 32 = true := by decide +kernel
theorem p855 : chkP 27360 32 = true := by decide +kernel
theorem p856 : chkP 27392 32 = true := by decide +kernel
theorem p857 : chkP 27424 32 = true := by decide +kernel
theorem p858 : chkP 27456 32 = true := by decide +kernel
theorem p859 : chkP 27488 32 = true := by decide +kernel
theorem p860 : chkP 27520 32 = true := by decide +kernel
theorem p861 : chkP 27552 32 = true := by decide +kernel
theorem p862 : chkP 27584 32 = true := by decide +kernel
theorem p863 : chkP 27616 32 = true := by decide +kernel
theorem p864 : chkP 27648 32 = true := by decide +kernel
theorem p865 : chkP 27680 32 = true := by decide +kernel
theorem p866 : chkP 27712 32 = true := by decide +kernel
theorem p867 : chkP 27744 32 = true := by decide +kernel
theorem p868 : chkP 27776 32 = true := by decide +kernel
theorem p869 : chkP 27808 32 = true := by decide +kernel
theorem p870 : chkP 27840 32 = true := by decide +kernel
theorem p871 : chkP 27872 32 = true := by decide +kernel
theorem p872 : chkP 27904 32 = true := by decide +kernel
theorem p873 : chkP 27936 32 = true := by decide +kernel
theorem p874 : chkP 27968 32 = true := by decide +kernel
theorem p875 : chkP 28000 32 = true := by decide +kernel
theorem p876 : chkP 28032 32 = true := by decide +kernel
theorem p877 : chkP 28064 32 = true := by decide +kernel
theorem p878 : chkP 28096 32 = true := by decide +kernel
theorem p879 : chkP 28128 32 = true := by decide +kernel
theorem p880 : chkP 28160 32 = true := by decide +kernel
theorem p881 : chkP 28192 32 = true := by decide +kernel
theorem p882 : chkP 28224 32 = true := by decide +kernel
theorem p883 : chkP 28256 32 = true := by decide +kernel
theorem p884 : chkP 28288 32 = true := by decide +kernel
theorem p885 : chkP 28320 32 = true := by decide +kernel
theorem p886 : chkP 28352 32 = true := by decide +kernel
theorem p887 : chkP 28384 32 = true := by decide +kernel
theorem p888 : chkP 28416 32 = true := by decide +kernel
theorem p889 : chkP 28448 32 = true := by decide +kernel
theorem p890 : chkP 28480 32 = true := by decide +kernel
theorem p891 : chkP 28512 32 = true := by decide +kernel
theorem p892 : chkP 28544 32 = true := by decide +kernel
theorem p893 : chkP 28576 32 = true := by decide +kernel
theorem p894 : chkP 28608 32 = true := by decide +kernel
theorem p895 : chkP 28640 32 = true := by decide +kernel

end One.G.SLP
