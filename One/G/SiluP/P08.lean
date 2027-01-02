import One.G.SiluPBase

/-! # The program computes the plan: inputs 16384 .. 18431 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p512 : chkP 16384 32 = true := by decide +kernel
theorem p513 : chkP 16416 32 = true := by decide +kernel
theorem p514 : chkP 16448 32 = true := by decide +kernel
theorem p515 : chkP 16480 32 = true := by decide +kernel
theorem p516 : chkP 16512 32 = true := by decide +kernel
theorem p517 : chkP 16544 32 = true := by decide +kernel
theorem p518 : chkP 16576 32 = true := by decide +kernel
theorem p519 : chkP 16608 32 = true := by decide +kernel
theorem p520 : chkP 16640 32 = true := by decide +kernel
theorem p521 : chkP 16672 32 = true := by decide +kernel
theorem p522 : chkP 16704 32 = true := by decide +kernel
theorem p523 : chkP 16736 32 = true := by decide +kernel
theorem p524 : chkP 16768 32 = true := by decide +kernel
theorem p525 : chkP 16800 32 = true := by decide +kernel
theorem p526 : chkP 16832 32 = true := by decide +kernel
theorem p527 : chkP 16864 32 = true := by decide +kernel
theorem p528 : chkP 16896 32 = true := by decide +kernel
theorem p529 : chkP 16928 32 = true := by decide +kernel
theorem p530 : chkP 16960 32 = true := by decide +kernel
theorem p531 : chkP 16992 32 = true := by decide +kernel
theorem p532 : chkP 17024 32 = true := by decide +kernel
theorem p533 : chkP 17056 32 = true := by decide +kernel
theorem p534 : chkP 17088 32 = true := by decide +kernel
theorem p535 : chkP 17120 32 = true := by decide +kernel
theorem p536 : chkP 17152 32 = true := by decide +kernel
theorem p537 : chkP 17184 32 = true := by decide +kernel
theorem p538 : chkP 17216 32 = true := by decide +kernel
theorem p539 : chkP 17248 32 = true := by decide +kernel
theorem p540 : chkP 17280 32 = true := by decide +kernel
theorem p541 : chkP 17312 32 = true := by decide +kernel
theorem p542 : chkP 17344 32 = true := by decide +kernel
theorem p543 : chkP 17376 32 = true := by decide +kernel
theorem p544 : chkP 17408 32 = true := by decide +kernel
theorem p545 : chkP 17440 32 = true := by decide +kernel
theorem p546 : chkP 17472 32 = true := by decide +kernel
theorem p547 : chkP 17504 32 = true := by decide +kernel
theorem p548 : chkP 17536 32 = true := by decide +kernel
theorem p549 : chkP 17568 32 = true := by decide +kernel
theorem p550 : chkP 17600 32 = true := by decide +kernel
theorem p551 : chkP 17632 32 = true := by decide +kernel
theorem p552 : chkP 17664 32 = true := by decide +kernel
theorem p553 : chkP 17696 32 = true := by decide +kernel
theorem p554 : chkP 17728 32 = true := by decide +kernel
theorem p555 : chkP 17760 32 = true := by decide +kernel
theorem p556 : chkP 17792 32 = true := by decide +kernel
theorem p557 : chkP 17824 32 = true := by decide +kernel
theorem p558 : chkP 17856 32 = true := by decide +kernel
theorem p559 : chkP 17888 32 = true := by decide +kernel
theorem p560 : chkP 17920 32 = true := by decide +kernel
theorem p561 : chkP 17952 32 = true := by decide +kernel
theorem p562 : chkP 17984 32 = true := by decide +kernel
theorem p563 : chkP 18016 32 = true := by decide +kernel
theorem p564 : chkP 18048 32 = true := by decide +kernel
theorem p565 : chkP 18080 32 = true := by decide +kernel
theorem p566 : chkP 18112 32 = true := by decide +kernel
theorem p567 : chkP 18144 32 = true := by decide +kernel
theorem p568 : chkP 18176 32 = true := by decide +kernel
theorem p569 : chkP 18208 32 = true := by decide +kernel
theorem p570 : chkP 18240 32 = true := by decide +kernel
theorem p571 : chkP 18272 32 = true := by decide +kernel
theorem p572 : chkP 18304 32 = true := by decide +kernel
theorem p573 : chkP 18336 32 = true := by decide +kernel
theorem p574 : chkP 18368 32 = true := by decide +kernel
theorem p575 : chkP 18400 32 = true := by decide +kernel

end One.G.SLP
