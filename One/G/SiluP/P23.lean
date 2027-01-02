import One.G.SiluP.P22   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 47104 .. 49151 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1472 : chkP 47104 32 = true := by decide +kernel
theorem p1473 : chkP 47136 32 = true := by decide +kernel
theorem p1474 : chkP 47168 32 = true := by decide +kernel
theorem p1475 : chkP 47200 32 = true := by decide +kernel
theorem p1476 : chkP 47232 32 = true := by decide +kernel
theorem p1477 : chkP 47264 32 = true := by decide +kernel
theorem p1478 : chkP 47296 32 = true := by decide +kernel
theorem p1479 : chkP 47328 32 = true := by decide +kernel
theorem p1480 : chkP 47360 32 = true := by decide +kernel
theorem p1481 : chkP 47392 32 = true := by decide +kernel
theorem p1482 : chkP 47424 32 = true := by decide +kernel
theorem p1483 : chkP 47456 32 = true := by decide +kernel
theorem p1484 : chkP 47488 32 = true := by decide +kernel
theorem p1485 : chkP 47520 32 = true := by decide +kernel
theorem p1486 : chkP 47552 32 = true := by decide +kernel
theorem p1487 : chkP 47584 32 = true := by decide +kernel
theorem p1488 : chkP 47616 32 = true := by decide +kernel
theorem p1489 : chkP 47648 32 = true := by decide +kernel
theorem p1490 : chkP 47680 32 = true := by decide +kernel
theorem p1491 : chkP 47712 32 = true := by decide +kernel
theorem p1492 : chkP 47744 32 = true := by decide +kernel
theorem p1493 : chkP 47776 32 = true := by decide +kernel
theorem p1494 : chkP 47808 32 = true := by decide +kernel
theorem p1495 : chkP 47840 32 = true := by decide +kernel
theorem p1496 : chkP 47872 32 = true := by decide +kernel
theorem p1497 : chkP 47904 32 = true := by decide +kernel
theorem p1498 : chkP 47936 32 = true := by decide +kernel
theorem p1499 : chkP 47968 32 = true := by decide +kernel
theorem p1500 : chkP 48000 32 = true := by decide +kernel
theorem p1501 : chkP 48032 32 = true := by decide +kernel
theorem p1502 : chkP 48064 32 = true := by decide +kernel
theorem p1503 : chkP 48096 32 = true := by decide +kernel
theorem p1504 : chkP 48128 32 = true := by decide +kernel
theorem p1505 : chkP 48160 32 = true := by decide +kernel
theorem p1506 : chkP 48192 32 = true := by decide +kernel
theorem p1507 : chkP 48224 32 = true := by decide +kernel
theorem p1508 : chkP 48256 32 = true := by decide +kernel
theorem p1509 : chkP 48288 32 = true := by decide +kernel
theorem p1510 : chkP 48320 32 = true := by decide +kernel
theorem p1511 : chkP 48352 32 = true := by decide +kernel
theorem p1512 : chkP 48384 32 = true := by decide +kernel
theorem p1513 : chkP 48416 32 = true := by decide +kernel
theorem p1514 : chkP 48448 32 = true := by decide +kernel
theorem p1515 : chkP 48480 32 = true := by decide +kernel
theorem p1516 : chkP 48512 32 = true := by decide +kernel
theorem p1517 : chkP 48544 32 = true := by decide +kernel
theorem p1518 : chkP 48576 32 = true := by decide +kernel
theorem p1519 : chkP 48608 32 = true := by decide +kernel
theorem p1520 : chkP 48640 32 = true := by decide +kernel
theorem p1521 : chkP 48672 32 = true := by decide +kernel
theorem p1522 : chkP 48704 32 = true := by decide +kernel
theorem p1523 : chkP 48736 32 = true := by decide +kernel
theorem p1524 : chkP 48768 32 = true := by decide +kernel
theorem p1525 : chkP 48800 32 = true := by decide +kernel
theorem p1526 : chkP 48832 32 = true := by decide +kernel
theorem p1527 : chkP 48864 32 = true := by decide +kernel
theorem p1528 : chkP 48896 32 = true := by decide +kernel
theorem p1529 : chkP 48928 32 = true := by decide +kernel
theorem p1530 : chkP 48960 32 = true := by decide +kernel
theorem p1531 : chkP 48992 32 = true := by decide +kernel
theorem p1532 : chkP 49024 32 = true := by decide +kernel
theorem p1533 : chkP 49056 32 = true := by decide +kernel
theorem p1534 : chkP 49088 32 = true := by decide +kernel
theorem p1535 : chkP 49120 32 = true := by decide +kernel

end One.G.SLP
