import One.G.SiluPBase

/-! # The program computes the plan: inputs 32768 .. 34815 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1024 : chkP 32768 32 = true := by decide +kernel
theorem p1025 : chkP 32800 32 = true := by decide +kernel
theorem p1026 : chkP 32832 32 = true := by decide +kernel
theorem p1027 : chkP 32864 32 = true := by decide +kernel
theorem p1028 : chkP 32896 32 = true := by decide +kernel
theorem p1029 : chkP 32928 32 = true := by decide +kernel
theorem p1030 : chkP 32960 32 = true := by decide +kernel
theorem p1031 : chkP 32992 32 = true := by decide +kernel
theorem p1032 : chkP 33024 32 = true := by decide +kernel
theorem p1033 : chkP 33056 32 = true := by decide +kernel
theorem p1034 : chkP 33088 32 = true := by decide +kernel
theorem p1035 : chkP 33120 32 = true := by decide +kernel
theorem p1036 : chkP 33152 32 = true := by decide +kernel
theorem p1037 : chkP 33184 32 = true := by decide +kernel
theorem p1038 : chkP 33216 32 = true := by decide +kernel
theorem p1039 : chkP 33248 32 = true := by decide +kernel
theorem p1040 : chkP 33280 32 = true := by decide +kernel
theorem p1041 : chkP 33312 32 = true := by decide +kernel
theorem p1042 : chkP 33344 32 = true := by decide +kernel
theorem p1043 : chkP 33376 32 = true := by decide +kernel
theorem p1044 : chkP 33408 32 = true := by decide +kernel
theorem p1045 : chkP 33440 32 = true := by decide +kernel
theorem p1046 : chkP 33472 32 = true := by decide +kernel
theorem p1047 : chkP 33504 32 = true := by decide +kernel
theorem p1048 : chkP 33536 32 = true := by decide +kernel
theorem p1049 : chkP 33568 32 = true := by decide +kernel
theorem p1050 : chkP 33600 32 = true := by decide +kernel
theorem p1051 : chkP 33632 32 = true := by decide +kernel
theorem p1052 : chkP 33664 32 = true := by decide +kernel
theorem p1053 : chkP 33696 32 = true := by decide +kernel
theorem p1054 : chkP 33728 32 = true := by decide +kernel
theorem p1055 : chkP 33760 32 = true := by decide +kernel
theorem p1056 : chkP 33792 32 = true := by decide +kernel
theorem p1057 : chkP 33824 32 = true := by decide +kernel
theorem p1058 : chkP 33856 32 = true := by decide +kernel
theorem p1059 : chkP 33888 32 = true := by decide +kernel
theorem p1060 : chkP 33920 32 = true := by decide +kernel
theorem p1061 : chkP 33952 32 = true := by decide +kernel
theorem p1062 : chkP 33984 32 = true := by decide +kernel
theorem p1063 : chkP 34016 32 = true := by decide +kernel
theorem p1064 : chkP 34048 32 = true := by decide +kernel
theorem p1065 : chkP 34080 32 = true := by decide +kernel
theorem p1066 : chkP 34112 32 = true := by decide +kernel
theorem p1067 : chkP 34144 32 = true := by decide +kernel
theorem p1068 : chkP 34176 32 = true := by decide +kernel
theorem p1069 : chkP 34208 32 = true := by decide +kernel
theorem p1070 : chkP 34240 32 = true := by decide +kernel
theorem p1071 : chkP 34272 32 = true := by decide +kernel
theorem p1072 : chkP 34304 32 = true := by decide +kernel
theorem p1073 : chkP 34336 32 = true := by decide +kernel
theorem p1074 : chkP 34368 32 = true := by decide +kernel
theorem p1075 : chkP 34400 32 = true := by decide +kernel
theorem p1076 : chkP 34432 32 = true := by decide +kernel
theorem p1077 : chkP 34464 32 = true := by decide +kernel
theorem p1078 : chkP 34496 32 = true := by decide +kernel
theorem p1079 : chkP 34528 32 = true := by decide +kernel
theorem p1080 : chkP 34560 32 = true := by decide +kernel
theorem p1081 : chkP 34592 32 = true := by decide +kernel
theorem p1082 : chkP 34624 32 = true := by decide +kernel
theorem p1083 : chkP 34656 32 = true := by decide +kernel
theorem p1084 : chkP 34688 32 = true := by decide +kernel
theorem p1085 : chkP 34720 32 = true := by decide +kernel
theorem p1086 : chkP 34752 32 = true := by decide +kernel
theorem p1087 : chkP 34784 32 = true := by decide +kernel

end One.G.SLP
