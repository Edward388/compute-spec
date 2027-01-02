import One.G.SiluP.P24   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 51200 .. 53247 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1600 : chkP 51200 32 = true := by decide +kernel
theorem p1601 : chkP 51232 32 = true := by decide +kernel
theorem p1602 : chkP 51264 32 = true := by decide +kernel
theorem p1603 : chkP 51296 32 = true := by decide +kernel
theorem p1604 : chkP 51328 32 = true := by decide +kernel
theorem p1605 : chkP 51360 32 = true := by decide +kernel
theorem p1606 : chkP 51392 32 = true := by decide +kernel
theorem p1607 : chkP 51424 32 = true := by decide +kernel
theorem p1608 : chkP 51456 32 = true := by decide +kernel
theorem p1609 : chkP 51488 32 = true := by decide +kernel
theorem p1610 : chkP 51520 32 = true := by decide +kernel
theorem p1611 : chkP 51552 32 = true := by decide +kernel
theorem p1612 : chkP 51584 32 = true := by decide +kernel
theorem p1613 : chkP 51616 32 = true := by decide +kernel
theorem p1614 : chkP 51648 32 = true := by decide +kernel
theorem p1615 : chkP 51680 32 = true := by decide +kernel
theorem p1616 : chkP 51712 32 = true := by decide +kernel
theorem p1617 : chkP 51744 32 = true := by decide +kernel
theorem p1618 : chkP 51776 32 = true := by decide +kernel
theorem p1619 : chkP 51808 32 = true := by decide +kernel
theorem p1620 : chkP 51840 32 = true := by decide +kernel
theorem p1621 : chkP 51872 32 = true := by decide +kernel
theorem p1622 : chkP 51904 32 = true := by decide +kernel
theorem p1623 : chkP 51936 32 = true := by decide +kernel
theorem p1624 : chkP 51968 32 = true := by decide +kernel
theorem p1625 : chkP 52000 32 = true := by decide +kernel
theorem p1626 : chkP 52032 32 = true := by decide +kernel
theorem p1627 : chkP 52064 32 = true := by decide +kernel
theorem p1628 : chkP 52096 32 = true := by decide +kernel
theorem p1629 : chkP 52128 32 = true := by decide +kernel
theorem p1630 : chkP 52160 32 = true := by decide +kernel
theorem p1631 : chkP 52192 32 = true := by decide +kernel
theorem p1632 : chkP 52224 32 = true := by decide +kernel
theorem p1633 : chkP 52256 32 = true := by decide +kernel
theorem p1634 : chkP 52288 32 = true := by decide +kernel
theorem p1635 : chkP 52320 32 = true := by decide +kernel
theorem p1636 : chkP 52352 32 = true := by decide +kernel
theorem p1637 : chkP 52384 32 = true := by decide +kernel
theorem p1638 : chkP 52416 32 = true := by decide +kernel
theorem p1639 : chkP 52448 32 = true := by decide +kernel
theorem p1640 : chkP 52480 32 = true := by decide +kernel
theorem p1641 : chkP 52512 32 = true := by decide +kernel
theorem p1642 : chkP 52544 32 = true := by decide +kernel
theorem p1643 : chkP 52576 32 = true := by decide +kernel
theorem p1644 : chkP 52608 32 = true := by decide +kernel
theorem p1645 : chkP 52640 32 = true := by decide +kernel
theorem p1646 : chkP 52672 32 = true := by decide +kernel
theorem p1647 : chkP 52704 32 = true := by decide +kernel
theorem p1648 : chkP 52736 32 = true := by decide +kernel
theorem p1649 : chkP 52768 32 = true := by decide +kernel
theorem p1650 : chkP 52800 32 = true := by decide +kernel
theorem p1651 : chkP 52832 32 = true := by decide +kernel
theorem p1652 : chkP 52864 32 = true := by decide +kernel
theorem p1653 : chkP 52896 32 = true := by decide +kernel
theorem p1654 : chkP 52928 32 = true := by decide +kernel
theorem p1655 : chkP 52960 32 = true := by decide +kernel
theorem p1656 : chkP 52992 32 = true := by decide +kernel
theorem p1657 : chkP 53024 32 = true := by decide +kernel
theorem p1658 : chkP 53056 32 = true := by decide +kernel
theorem p1659 : chkP 53088 32 = true := by decide +kernel
theorem p1660 : chkP 53120 32 = true := by decide +kernel
theorem p1661 : chkP 53152 32 = true := by decide +kernel
theorem p1662 : chkP 53184 32 = true := by decide +kernel
theorem p1663 : chkP 53216 32 = true := by decide +kernel

end One.G.SLP
