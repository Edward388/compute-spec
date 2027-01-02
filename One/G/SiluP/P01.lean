import One.G.SiluP.P00   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 2048 .. 4095 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p64 : chkP 2048 32 = true := by decide +kernel
theorem p65 : chkP 2080 32 = true := by decide +kernel
theorem p66 : chkP 2112 32 = true := by decide +kernel
theorem p67 : chkP 2144 32 = true := by decide +kernel
theorem p68 : chkP 2176 32 = true := by decide +kernel
theorem p69 : chkP 2208 32 = true := by decide +kernel
theorem p70 : chkP 2240 32 = true := by decide +kernel
theorem p71 : chkP 2272 32 = true := by decide +kernel
theorem p72 : chkP 2304 32 = true := by decide +kernel
theorem p73 : chkP 2336 32 = true := by decide +kernel
theorem p74 : chkP 2368 32 = true := by decide +kernel
theorem p75 : chkP 2400 32 = true := by decide +kernel
theorem p76 : chkP 2432 32 = true := by decide +kernel
theorem p77 : chkP 2464 32 = true := by decide +kernel
theorem p78 : chkP 2496 32 = true := by decide +kernel
theorem p79 : chkP 2528 32 = true := by decide +kernel
theorem p80 : chkP 2560 32 = true := by decide +kernel
theorem p81 : chkP 2592 32 = true := by decide +kernel
theorem p82 : chkP 2624 32 = true := by decide +kernel
theorem p83 : chkP 2656 32 = true := by decide +kernel
theorem p84 : chkP 2688 32 = true := by decide +kernel
theorem p85 : chkP 2720 32 = true := by decide +kernel
theorem p86 : chkP 2752 32 = true := by decide +kernel
theorem p87 : chkP 2784 32 = true := by decide +kernel
theorem p88 : chkP 2816 32 = true := by decide +kernel
theorem p89 : chkP 2848 32 = true := by decide +kernel
theorem p90 : chkP 2880 32 = true := by decide +kernel
theorem p91 : chkP 2912 32 = true := by decide +kernel
theorem p92 : chkP 2944 32 = true := by decide +kernel
theorem p93 : chkP 2976 32 = true := by decide +kernel
theorem p94 : chkP 3008 32 = true := by decide +kernel
theorem p95 : chkP 3040 32 = true := by decide +kernel
theorem p96 : chkP 3072 32 = true := by decide +kernel
theorem p97 : chkP 3104 32 = true := by decide +kernel
theorem p98 : chkP 3136 32 = true := by decide +kernel
theorem p99 : chkP 3168 32 = true := by decide +kernel
theorem p100 : chkP 3200 32 = true := by decide +kernel
theorem p101 : chkP 3232 32 = true := by decide +kernel
theorem p102 : chkP 3264 32 = true := by decide +kernel
theorem p103 : chkP 3296 32 = true := by decide +kernel
theorem p104 : chkP 3328 32 = true := by decide +kernel
theorem p105 : chkP 3360 32 = true := by decide +kernel
theorem p106 : chkP 3392 32 = true := by decide +kernel
theorem p107 : chkP 3424 32 = true := by decide +kernel
theorem p108 : chkP 3456 32 = true := by decide +kernel
theorem p109 : chkP 3488 32 = true := by decide +kernel
theorem p110 : chkP 3520 32 = true := by decide +kernel
theorem p111 : chkP 3552 32 = true := by decide +kernel
theorem p112 : chkP 3584 32 = true := by decide +kernel
theorem p113 : chkP 3616 32 = true := by decide +kernel
theorem p114 : chkP 3648 32 = true := by decide +kernel
theorem p115 : chkP 3680 32 = true := by decide +kernel
theorem p116 : chkP 3712 32 = true := by decide +kernel
theorem p117 : chkP 3744 32 = true := by decide +kernel
theorem p118 : chkP 3776 32 = true := by decide +kernel
theorem p119 : chkP 3808 32 = true := by decide +kernel
theorem p120 : chkP 3840 32 = true := by decide +kernel
theorem p121 : chkP 3872 32 = true := by decide +kernel
theorem p122 : chkP 3904 32 = true := by decide +kernel
theorem p123 : chkP 3936 32 = true := by decide +kernel
theorem p124 : chkP 3968 32 = true := by decide +kernel
theorem p125 : chkP 4000 32 = true := by decide +kernel
theorem p126 : chkP 4032 32 = true := by decide +kernel
theorem p127 : chkP 4064 32 = true := by decide +kernel

end One.G.SLP
