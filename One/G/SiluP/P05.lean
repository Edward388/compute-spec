import One.G.SiluP.P04   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 10240 .. 12287 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p320 : chkP 10240 32 = true := by decide +kernel
theorem p321 : chkP 10272 32 = true := by decide +kernel
theorem p322 : chkP 10304 32 = true := by decide +kernel
theorem p323 : chkP 10336 32 = true := by decide +kernel
theorem p324 : chkP 10368 32 = true := by decide +kernel
theorem p325 : chkP 10400 32 = true := by decide +kernel
theorem p326 : chkP 10432 32 = true := by decide +kernel
theorem p327 : chkP 10464 32 = true := by decide +kernel
theorem p328 : chkP 10496 32 = true := by decide +kernel
theorem p329 : chkP 10528 32 = true := by decide +kernel
theorem p330 : chkP 10560 32 = true := by decide +kernel
theorem p331 : chkP 10592 32 = true := by decide +kernel
theorem p332 : chkP 10624 32 = true := by decide +kernel
theorem p333 : chkP 10656 32 = true := by decide +kernel
theorem p334 : chkP 10688 32 = true := by decide +kernel
theorem p335 : chkP 10720 32 = true := by decide +kernel
theorem p336 : chkP 10752 32 = true := by decide +kernel
theorem p337 : chkP 10784 32 = true := by decide +kernel
theorem p338 : chkP 10816 32 = true := by decide +kernel
theorem p339 : chkP 10848 32 = true := by decide +kernel
theorem p340 : chkP 10880 32 = true := by decide +kernel
theorem p341 : chkP 10912 32 = true := by decide +kernel
theorem p342 : chkP 10944 32 = true := by decide +kernel
theorem p343 : chkP 10976 32 = true := by decide +kernel
theorem p344 : chkP 11008 32 = true := by decide +kernel
theorem p345 : chkP 11040 32 = true := by decide +kernel
theorem p346 : chkP 11072 32 = true := by decide +kernel
theorem p347 : chkP 11104 32 = true := by decide +kernel
theorem p348 : chkP 11136 32 = true := by decide +kernel
theorem p349 : chkP 11168 32 = true := by decide +kernel
theorem p350 : chkP 11200 32 = true := by decide +kernel
theorem p351 : chkP 11232 32 = true := by decide +kernel
theorem p352 : chkP 11264 32 = true := by decide +kernel
theorem p353 : chkP 11296 32 = true := by decide +kernel
theorem p354 : chkP 11328 32 = true := by decide +kernel
theorem p355 : chkP 11360 32 = true := by decide +kernel
theorem p356 : chkP 11392 32 = true := by decide +kernel
theorem p357 : chkP 11424 32 = true := by decide +kernel
theorem p358 : chkP 11456 32 = true := by decide +kernel
theorem p359 : chkP 11488 32 = true := by decide +kernel
theorem p360 : chkP 11520 32 = true := by decide +kernel
theorem p361 : chkP 11552 32 = true := by decide +kernel
theorem p362 : chkP 11584 32 = true := by decide +kernel
theorem p363 : chkP 11616 32 = true := by decide +kernel
theorem p364 : chkP 11648 32 = true := by decide +kernel
theorem p365 : chkP 11680 32 = true := by decide +kernel
theorem p366 : chkP 11712 32 = true := by decide +kernel
theorem p367 : chkP 11744 32 = true := by decide +kernel
theorem p368 : chkP 11776 32 = true := by decide +kernel
theorem p369 : chkP 11808 32 = true := by decide +kernel
theorem p370 : chkP 11840 32 = true := by decide +kernel
theorem p371 : chkP 11872 32 = true := by decide +kernel
theorem p372 : chkP 11904 32 = true := by decide +kernel
theorem p373 : chkP 11936 32 = true := by decide +kernel
theorem p374 : chkP 11968 32 = true := by decide +kernel
theorem p375 : chkP 12000 32 = true := by decide +kernel
theorem p376 : chkP 12032 32 = true := by decide +kernel
theorem p377 : chkP 12064 32 = true := by decide +kernel
theorem p378 : chkP 12096 32 = true := by decide +kernel
theorem p379 : chkP 12128 32 = true := by decide +kernel
theorem p380 : chkP 12160 32 = true := by decide +kernel
theorem p381 : chkP 12192 32 = true := by decide +kernel
theorem p382 : chkP 12224 32 = true := by decide +kernel
theorem p383 : chkP 12256 32 = true := by decide +kernel

end One.G.SLP
