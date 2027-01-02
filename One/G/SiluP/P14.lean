import One.G.SiluP.P13   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 28672 .. 30719 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p896 : chkP 28672 32 = true := by decide +kernel
theorem p897 : chkP 28704 32 = true := by decide +kernel
theorem p898 : chkP 28736 32 = true := by decide +kernel
theorem p899 : chkP 28768 32 = true := by decide +kernel
theorem p900 : chkP 28800 32 = true := by decide +kernel
theorem p901 : chkP 28832 32 = true := by decide +kernel
theorem p902 : chkP 28864 32 = true := by decide +kernel
theorem p903 : chkP 28896 32 = true := by decide +kernel
theorem p904 : chkP 28928 32 = true := by decide +kernel
theorem p905 : chkP 28960 32 = true := by decide +kernel
theorem p906 : chkP 28992 32 = true := by decide +kernel
theorem p907 : chkP 29024 32 = true := by decide +kernel
theorem p908 : chkP 29056 32 = true := by decide +kernel
theorem p909 : chkP 29088 32 = true := by decide +kernel
theorem p910 : chkP 29120 32 = true := by decide +kernel
theorem p911 : chkP 29152 32 = true := by decide +kernel
theorem p912 : chkP 29184 32 = true := by decide +kernel
theorem p913 : chkP 29216 32 = true := by decide +kernel
theorem p914 : chkP 29248 32 = true := by decide +kernel
theorem p915 : chkP 29280 32 = true := by decide +kernel
theorem p916 : chkP 29312 32 = true := by decide +kernel
theorem p917 : chkP 29344 32 = true := by decide +kernel
theorem p918 : chkP 29376 32 = true := by decide +kernel
theorem p919 : chkP 29408 32 = true := by decide +kernel
theorem p920 : chkP 29440 32 = true := by decide +kernel
theorem p921 : chkP 29472 32 = true := by decide +kernel
theorem p922 : chkP 29504 32 = true := by decide +kernel
theorem p923 : chkP 29536 32 = true := by decide +kernel
theorem p924 : chkP 29568 32 = true := by decide +kernel
theorem p925 : chkP 29600 32 = true := by decide +kernel
theorem p926 : chkP 29632 32 = true := by decide +kernel
theorem p927 : chkP 29664 32 = true := by decide +kernel
theorem p928 : chkP 29696 32 = true := by decide +kernel
theorem p929 : chkP 29728 32 = true := by decide +kernel
theorem p930 : chkP 29760 32 = true := by decide +kernel
theorem p931 : chkP 29792 32 = true := by decide +kernel
theorem p932 : chkP 29824 32 = true := by decide +kernel
theorem p933 : chkP 29856 32 = true := by decide +kernel
theorem p934 : chkP 29888 32 = true := by decide +kernel
theorem p935 : chkP 29920 32 = true := by decide +kernel
theorem p936 : chkP 29952 32 = true := by decide +kernel
theorem p937 : chkP 29984 32 = true := by decide +kernel
theorem p938 : chkP 30016 32 = true := by decide +kernel
theorem p939 : chkP 30048 32 = true := by decide +kernel
theorem p940 : chkP 30080 32 = true := by decide +kernel
theorem p941 : chkP 30112 32 = true := by decide +kernel
theorem p942 : chkP 30144 32 = true := by decide +kernel
theorem p943 : chkP 30176 32 = true := by decide +kernel
theorem p944 : chkP 30208 32 = true := by decide +kernel
theorem p945 : chkP 30240 32 = true := by decide +kernel
theorem p946 : chkP 30272 32 = true := by decide +kernel
theorem p947 : chkP 30304 32 = true := by decide +kernel
theorem p948 : chkP 30336 32 = true := by decide +kernel
theorem p949 : chkP 30368 32 = true := by decide +kernel
theorem p950 : chkP 30400 32 = true := by decide +kernel
theorem p951 : chkP 30432 32 = true := by decide +kernel
theorem p952 : chkP 30464 32 = true := by decide +kernel
theorem p953 : chkP 30496 32 = true := by decide +kernel
theorem p954 : chkP 30528 32 = true := by decide +kernel
theorem p955 : chkP 30560 32 = true := by decide +kernel
theorem p956 : chkP 30592 32 = true := by decide +kernel
theorem p957 : chkP 30624 32 = true := by decide +kernel
theorem p958 : chkP 30656 32 = true := by decide +kernel
theorem p959 : chkP 30688 32 = true := by decide +kernel

end One.G.SLP
