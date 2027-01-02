import One.G.SiluP.P21   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 45056 .. 47103 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1408 : chkP 45056 32 = true := by decide +kernel
theorem p1409 : chkP 45088 32 = true := by decide +kernel
theorem p1410 : chkP 45120 32 = true := by decide +kernel
theorem p1411 : chkP 45152 32 = true := by decide +kernel
theorem p1412 : chkP 45184 32 = true := by decide +kernel
theorem p1413 : chkP 45216 32 = true := by decide +kernel
theorem p1414 : chkP 45248 32 = true := by decide +kernel
theorem p1415 : chkP 45280 32 = true := by decide +kernel
theorem p1416 : chkP 45312 32 = true := by decide +kernel
theorem p1417 : chkP 45344 32 = true := by decide +kernel
theorem p1418 : chkP 45376 32 = true := by decide +kernel
theorem p1419 : chkP 45408 32 = true := by decide +kernel
theorem p1420 : chkP 45440 32 = true := by decide +kernel
theorem p1421 : chkP 45472 32 = true := by decide +kernel
theorem p1422 : chkP 45504 32 = true := by decide +kernel
theorem p1423 : chkP 45536 32 = true := by decide +kernel
theorem p1424 : chkP 45568 32 = true := by decide +kernel
theorem p1425 : chkP 45600 32 = true := by decide +kernel
theorem p1426 : chkP 45632 32 = true := by decide +kernel
theorem p1427 : chkP 45664 32 = true := by decide +kernel
theorem p1428 : chkP 45696 32 = true := by decide +kernel
theorem p1429 : chkP 45728 32 = true := by decide +kernel
theorem p1430 : chkP 45760 32 = true := by decide +kernel
theorem p1431 : chkP 45792 32 = true := by decide +kernel
theorem p1432 : chkP 45824 32 = true := by decide +kernel
theorem p1433 : chkP 45856 32 = true := by decide +kernel
theorem p1434 : chkP 45888 32 = true := by decide +kernel
theorem p1435 : chkP 45920 32 = true := by decide +kernel
theorem p1436 : chkP 45952 32 = true := by decide +kernel
theorem p1437 : chkP 45984 32 = true := by decide +kernel
theorem p1438 : chkP 46016 32 = true := by decide +kernel
theorem p1439 : chkP 46048 32 = true := by decide +kernel
theorem p1440 : chkP 46080 32 = true := by decide +kernel
theorem p1441 : chkP 46112 32 = true := by decide +kernel
theorem p1442 : chkP 46144 32 = true := by decide +kernel
theorem p1443 : chkP 46176 32 = true := by decide +kernel
theorem p1444 : chkP 46208 32 = true := by decide +kernel
theorem p1445 : chkP 46240 32 = true := by decide +kernel
theorem p1446 : chkP 46272 32 = true := by decide +kernel
theorem p1447 : chkP 46304 32 = true := by decide +kernel
theorem p1448 : chkP 46336 32 = true := by decide +kernel
theorem p1449 : chkP 46368 32 = true := by decide +kernel
theorem p1450 : chkP 46400 32 = true := by decide +kernel
theorem p1451 : chkP 46432 32 = true := by decide +kernel
theorem p1452 : chkP 46464 32 = true := by decide +kernel
theorem p1453 : chkP 46496 32 = true := by decide +kernel
theorem p1454 : chkP 46528 32 = true := by decide +kernel
theorem p1455 : chkP 46560 32 = true := by decide +kernel
theorem p1456 : chkP 46592 32 = true := by decide +kernel
theorem p1457 : chkP 46624 32 = true := by decide +kernel
theorem p1458 : chkP 46656 32 = true := by decide +kernel
theorem p1459 : chkP 46688 32 = true := by decide +kernel
theorem p1460 : chkP 46720 32 = true := by decide +kernel
theorem p1461 : chkP 46752 32 = true := by decide +kernel
theorem p1462 : chkP 46784 32 = true := by decide +kernel
theorem p1463 : chkP 46816 32 = true := by decide +kernel
theorem p1464 : chkP 46848 32 = true := by decide +kernel
theorem p1465 : chkP 46880 32 = true := by decide +kernel
theorem p1466 : chkP 46912 32 = true := by decide +kernel
theorem p1467 : chkP 46944 32 = true := by decide +kernel
theorem p1468 : chkP 46976 32 = true := by decide +kernel
theorem p1469 : chkP 47008 32 = true := by decide +kernel
theorem p1470 : chkP 47040 32 = true := by decide +kernel
theorem p1471 : chkP 47072 32 = true := by decide +kernel

end One.G.SLP
