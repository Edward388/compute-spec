import One.G.SiluP.P14   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 30720 .. 32767 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p960 : chkP 30720 32 = true := by decide +kernel
theorem p961 : chkP 30752 32 = true := by decide +kernel
theorem p962 : chkP 30784 32 = true := by decide +kernel
theorem p963 : chkP 30816 32 = true := by decide +kernel
theorem p964 : chkP 30848 32 = true := by decide +kernel
theorem p965 : chkP 30880 32 = true := by decide +kernel
theorem p966 : chkP 30912 32 = true := by decide +kernel
theorem p967 : chkP 30944 32 = true := by decide +kernel
theorem p968 : chkP 30976 32 = true := by decide +kernel
theorem p969 : chkP 31008 32 = true := by decide +kernel
theorem p970 : chkP 31040 32 = true := by decide +kernel
theorem p971 : chkP 31072 32 = true := by decide +kernel
theorem p972 : chkP 31104 32 = true := by decide +kernel
theorem p973 : chkP 31136 32 = true := by decide +kernel
theorem p974 : chkP 31168 32 = true := by decide +kernel
theorem p975 : chkP 31200 32 = true := by decide +kernel
theorem p976 : chkP 31232 32 = true := by decide +kernel
theorem p977 : chkP 31264 32 = true := by decide +kernel
theorem p978 : chkP 31296 32 = true := by decide +kernel
theorem p979 : chkP 31328 32 = true := by decide +kernel
theorem p980 : chkP 31360 32 = true := by decide +kernel
theorem p981 : chkP 31392 32 = true := by decide +kernel
theorem p982 : chkP 31424 32 = true := by decide +kernel
theorem p983 : chkP 31456 32 = true := by decide +kernel
theorem p984 : chkP 31488 32 = true := by decide +kernel
theorem p985 : chkP 31520 32 = true := by decide +kernel
theorem p986 : chkP 31552 32 = true := by decide +kernel
theorem p987 : chkP 31584 32 = true := by decide +kernel
theorem p988 : chkP 31616 32 = true := by decide +kernel
theorem p989 : chkP 31648 32 = true := by decide +kernel
theorem p990 : chkP 31680 32 = true := by decide +kernel
theorem p991 : chkP 31712 32 = true := by decide +kernel
theorem p992 : chkP 31744 32 = true := by decide +kernel
theorem p993 : chkP 31776 32 = true := by decide +kernel
theorem p994 : chkP 31808 32 = true := by decide +kernel
theorem p995 : chkP 31840 32 = true := by decide +kernel
theorem p996 : chkP 31872 32 = true := by decide +kernel
theorem p997 : chkP 31904 32 = true := by decide +kernel
theorem p998 : chkP 31936 32 = true := by decide +kernel
theorem p999 : chkP 31968 32 = true := by decide +kernel
theorem p1000 : chkP 32000 32 = true := by decide +kernel
theorem p1001 : chkP 32032 32 = true := by decide +kernel
theorem p1002 : chkP 32064 32 = true := by decide +kernel
theorem p1003 : chkP 32096 32 = true := by decide +kernel
theorem p1004 : chkP 32128 32 = true := by decide +kernel
theorem p1005 : chkP 32160 32 = true := by decide +kernel
theorem p1006 : chkP 32192 32 = true := by decide +kernel
theorem p1007 : chkP 32224 32 = true := by decide +kernel
theorem p1008 : chkP 32256 32 = true := by decide +kernel
theorem p1009 : chkP 32288 32 = true := by decide +kernel
theorem p1010 : chkP 32320 32 = true := by decide +kernel
theorem p1011 : chkP 32352 32 = true := by decide +kernel
theorem p1012 : chkP 32384 32 = true := by decide +kernel
theorem p1013 : chkP 32416 32 = true := by decide +kernel
theorem p1014 : chkP 32448 32 = true := by decide +kernel
theorem p1015 : chkP 32480 32 = true := by decide +kernel
theorem p1016 : chkP 32512 32 = true := by decide +kernel
theorem p1017 : chkP 32544 32 = true := by decide +kernel
theorem p1018 : chkP 32576 32 = true := by decide +kernel
theorem p1019 : chkP 32608 32 = true := by decide +kernel
theorem p1020 : chkP 32640 32 = true := by decide +kernel
theorem p1021 : chkP 32672 32 = true := by decide +kernel
theorem p1022 : chkP 32704 32 = true := by decide +kernel
theorem p1023 : chkP 32736 32 = true := by decide +kernel

end One.G.SLP
