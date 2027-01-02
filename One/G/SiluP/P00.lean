import One.G.SiluPBase

/-! # The program computes the plan: inputs 0 .. 2047 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p0 : chkP 0 32 = true := by decide +kernel
theorem p1 : chkP 32 32 = true := by decide +kernel
theorem p2 : chkP 64 32 = true := by decide +kernel
theorem p3 : chkP 96 32 = true := by decide +kernel
theorem p4 : chkP 128 32 = true := by decide +kernel
theorem p5 : chkP 160 32 = true := by decide +kernel
theorem p6 : chkP 192 32 = true := by decide +kernel
theorem p7 : chkP 224 32 = true := by decide +kernel
theorem p8 : chkP 256 32 = true := by decide +kernel
theorem p9 : chkP 288 32 = true := by decide +kernel
theorem p10 : chkP 320 32 = true := by decide +kernel
theorem p11 : chkP 352 32 = true := by decide +kernel
theorem p12 : chkP 384 32 = true := by decide +kernel
theorem p13 : chkP 416 32 = true := by decide +kernel
theorem p14 : chkP 448 32 = true := by decide +kernel
theorem p15 : chkP 480 32 = true := by decide +kernel
theorem p16 : chkP 512 32 = true := by decide +kernel
theorem p17 : chkP 544 32 = true := by decide +kernel
theorem p18 : chkP 576 32 = true := by decide +kernel
theorem p19 : chkP 608 32 = true := by decide +kernel
theorem p20 : chkP 640 32 = true := by decide +kernel
theorem p21 : chkP 672 32 = true := by decide +kernel
theorem p22 : chkP 704 32 = true := by decide +kernel
theorem p23 : chkP 736 32 = true := by decide +kernel
theorem p24 : chkP 768 32 = true := by decide +kernel
theorem p25 : chkP 800 32 = true := by decide +kernel
theorem p26 : chkP 832 32 = true := by decide +kernel
theorem p27 : chkP 864 32 = true := by decide +kernel
theorem p28 : chkP 896 32 = true := by decide +kernel
theorem p29 : chkP 928 32 = true := by decide +kernel
theorem p30 : chkP 960 32 = true := by decide +kernel
theorem p31 : chkP 992 32 = true := by decide +kernel
theorem p32 : chkP 1024 32 = true := by decide +kernel
theorem p33 : chkP 1056 32 = true := by decide +kernel
theorem p34 : chkP 1088 32 = true := by decide +kernel
theorem p35 : chkP 1120 32 = true := by decide +kernel
theorem p36 : chkP 1152 32 = true := by decide +kernel
theorem p37 : chkP 1184 32 = true := by decide +kernel
theorem p38 : chkP 1216 32 = true := by decide +kernel
theorem p39 : chkP 1248 32 = true := by decide +kernel
theorem p40 : chkP 1280 32 = true := by decide +kernel
theorem p41 : chkP 1312 32 = true := by decide +kernel
theorem p42 : chkP 1344 32 = true := by decide +kernel
theorem p43 : chkP 1376 32 = true := by decide +kernel
theorem p44 : chkP 1408 32 = true := by decide +kernel
theorem p45 : chkP 1440 32 = true := by decide +kernel
theorem p46 : chkP 1472 32 = true := by decide +kernel
theorem p47 : chkP 1504 32 = true := by decide +kernel
theorem p48 : chkP 1536 32 = true := by decide +kernel
theorem p49 : chkP 1568 32 = true := by decide +kernel
theorem p50 : chkP 1600 32 = true := by decide +kernel
theorem p51 : chkP 1632 32 = true := by decide +kernel
theorem p52 : chkP 1664 32 = true := by decide +kernel
theorem p53 : chkP 1696 32 = true := by decide +kernel
theorem p54 : chkP 1728 32 = true := by decide +kernel
theorem p55 : chkP 1760 32 = true := by decide +kernel
theorem p56 : chkP 1792 32 = true := by decide +kernel
theorem p57 : chkP 1824 32 = true := by decide +kernel
theorem p58 : chkP 1856 32 = true := by decide +kernel
theorem p59 : chkP 1888 32 = true := by decide +kernel
theorem p60 : chkP 1920 32 = true := by decide +kernel
theorem p61 : chkP 1952 32 = true := by decide +kernel
theorem p62 : chkP 1984 32 = true := by decide +kernel
theorem p63 : chkP 2016 32 = true := by decide +kernel

end One.G.SLP
