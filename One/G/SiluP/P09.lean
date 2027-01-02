import One.G.SiluP.P08   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 18432 .. 20479 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p576 : chkP 18432 32 = true := by decide +kernel
theorem p577 : chkP 18464 32 = true := by decide +kernel
theorem p578 : chkP 18496 32 = true := by decide +kernel
theorem p579 : chkP 18528 32 = true := by decide +kernel
theorem p580 : chkP 18560 32 = true := by decide +kernel
theorem p581 : chkP 18592 32 = true := by decide +kernel
theorem p582 : chkP 18624 32 = true := by decide +kernel
theorem p583 : chkP 18656 32 = true := by decide +kernel
theorem p584 : chkP 18688 32 = true := by decide +kernel
theorem p585 : chkP 18720 32 = true := by decide +kernel
theorem p586 : chkP 18752 32 = true := by decide +kernel
theorem p587 : chkP 18784 32 = true := by decide +kernel
theorem p588 : chkP 18816 32 = true := by decide +kernel
theorem p589 : chkP 18848 32 = true := by decide +kernel
theorem p590 : chkP 18880 32 = true := by decide +kernel
theorem p591 : chkP 18912 32 = true := by decide +kernel
theorem p592 : chkP 18944 32 = true := by decide +kernel
theorem p593 : chkP 18976 32 = true := by decide +kernel
theorem p594 : chkP 19008 32 = true := by decide +kernel
theorem p595 : chkP 19040 32 = true := by decide +kernel
theorem p596 : chkP 19072 32 = true := by decide +kernel
theorem p597 : chkP 19104 32 = true := by decide +kernel
theorem p598 : chkP 19136 32 = true := by decide +kernel
theorem p599 : chkP 19168 32 = true := by decide +kernel
theorem p600 : chkP 19200 32 = true := by decide +kernel
theorem p601 : chkP 19232 32 = true := by decide +kernel
theorem p602 : chkP 19264 32 = true := by decide +kernel
theorem p603 : chkP 19296 32 = true := by decide +kernel
theorem p604 : chkP 19328 32 = true := by decide +kernel
theorem p605 : chkP 19360 32 = true := by decide +kernel
theorem p606 : chkP 19392 32 = true := by decide +kernel
theorem p607 : chkP 19424 32 = true := by decide +kernel
theorem p608 : chkP 19456 32 = true := by decide +kernel
theorem p609 : chkP 19488 32 = true := by decide +kernel
theorem p610 : chkP 19520 32 = true := by decide +kernel
theorem p611 : chkP 19552 32 = true := by decide +kernel
theorem p612 : chkP 19584 32 = true := by decide +kernel
theorem p613 : chkP 19616 32 = true := by decide +kernel
theorem p614 : chkP 19648 32 = true := by decide +kernel
theorem p615 : chkP 19680 32 = true := by decide +kernel
theorem p616 : chkP 19712 32 = true := by decide +kernel
theorem p617 : chkP 19744 32 = true := by decide +kernel
theorem p618 : chkP 19776 32 = true := by decide +kernel
theorem p619 : chkP 19808 32 = true := by decide +kernel
theorem p620 : chkP 19840 32 = true := by decide +kernel
theorem p621 : chkP 19872 32 = true := by decide +kernel
theorem p622 : chkP 19904 32 = true := by decide +kernel
theorem p623 : chkP 19936 32 = true := by decide +kernel
theorem p624 : chkP 19968 32 = true := by decide +kernel
theorem p625 : chkP 20000 32 = true := by decide +kernel
theorem p626 : chkP 20032 32 = true := by decide +kernel
theorem p627 : chkP 20064 32 = true := by decide +kernel
theorem p628 : chkP 20096 32 = true := by decide +kernel
theorem p629 : chkP 20128 32 = true := by decide +kernel
theorem p630 : chkP 20160 32 = true := by decide +kernel
theorem p631 : chkP 20192 32 = true := by decide +kernel
theorem p632 : chkP 20224 32 = true := by decide +kernel
theorem p633 : chkP 20256 32 = true := by decide +kernel
theorem p634 : chkP 20288 32 = true := by decide +kernel
theorem p635 : chkP 20320 32 = true := by decide +kernel
theorem p636 : chkP 20352 32 = true := by decide +kernel
theorem p637 : chkP 20384 32 = true := by decide +kernel
theorem p638 : chkP 20416 32 = true := by decide +kernel
theorem p639 : chkP 20448 32 = true := by decide +kernel

end One.G.SLP
