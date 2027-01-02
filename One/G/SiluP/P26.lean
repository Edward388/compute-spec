import One.G.SiluP.P25   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 53248 .. 55295 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1664 : chkP 53248 32 = true := by decide +kernel
theorem p1665 : chkP 53280 32 = true := by decide +kernel
theorem p1666 : chkP 53312 32 = true := by decide +kernel
theorem p1667 : chkP 53344 32 = true := by decide +kernel
theorem p1668 : chkP 53376 32 = true := by decide +kernel
theorem p1669 : chkP 53408 32 = true := by decide +kernel
theorem p1670 : chkP 53440 32 = true := by decide +kernel
theorem p1671 : chkP 53472 32 = true := by decide +kernel
theorem p1672 : chkP 53504 32 = true := by decide +kernel
theorem p1673 : chkP 53536 32 = true := by decide +kernel
theorem p1674 : chkP 53568 32 = true := by decide +kernel
theorem p1675 : chkP 53600 32 = true := by decide +kernel
theorem p1676 : chkP 53632 32 = true := by decide +kernel
theorem p1677 : chkP 53664 32 = true := by decide +kernel
theorem p1678 : chkP 53696 32 = true := by decide +kernel
theorem p1679 : chkP 53728 32 = true := by decide +kernel
theorem p1680 : chkP 53760 32 = true := by decide +kernel
theorem p1681 : chkP 53792 32 = true := by decide +kernel
theorem p1682 : chkP 53824 32 = true := by decide +kernel
theorem p1683 : chkP 53856 32 = true := by decide +kernel
theorem p1684 : chkP 53888 32 = true := by decide +kernel
theorem p1685 : chkP 53920 32 = true := by decide +kernel
theorem p1686 : chkP 53952 32 = true := by decide +kernel
theorem p1687 : chkP 53984 32 = true := by decide +kernel
theorem p1688 : chkP 54016 32 = true := by decide +kernel
theorem p1689 : chkP 54048 32 = true := by decide +kernel
theorem p1690 : chkP 54080 32 = true := by decide +kernel
theorem p1691 : chkP 54112 32 = true := by decide +kernel
theorem p1692 : chkP 54144 32 = true := by decide +kernel
theorem p1693 : chkP 54176 32 = true := by decide +kernel
theorem p1694 : chkP 54208 32 = true := by decide +kernel
theorem p1695 : chkP 54240 32 = true := by decide +kernel
theorem p1696 : chkP 54272 32 = true := by decide +kernel
theorem p1697 : chkP 54304 32 = true := by decide +kernel
theorem p1698 : chkP 54336 32 = true := by decide +kernel
theorem p1699 : chkP 54368 32 = true := by decide +kernel
theorem p1700 : chkP 54400 32 = true := by decide +kernel
theorem p1701 : chkP 54432 32 = true := by decide +kernel
theorem p1702 : chkP 54464 32 = true := by decide +kernel
theorem p1703 : chkP 54496 32 = true := by decide +kernel
theorem p1704 : chkP 54528 32 = true := by decide +kernel
theorem p1705 : chkP 54560 32 = true := by decide +kernel
theorem p1706 : chkP 54592 32 = true := by decide +kernel
theorem p1707 : chkP 54624 32 = true := by decide +kernel
theorem p1708 : chkP 54656 32 = true := by decide +kernel
theorem p1709 : chkP 54688 32 = true := by decide +kernel
theorem p1710 : chkP 54720 32 = true := by decide +kernel
theorem p1711 : chkP 54752 32 = true := by decide +kernel
theorem p1712 : chkP 54784 32 = true := by decide +kernel
theorem p1713 : chkP 54816 32 = true := by decide +kernel
theorem p1714 : chkP 54848 32 = true := by decide +kernel
theorem p1715 : chkP 54880 32 = true := by decide +kernel
theorem p1716 : chkP 54912 32 = true := by decide +kernel
theorem p1717 : chkP 54944 32 = true := by decide +kernel
theorem p1718 : chkP 54976 32 = true := by decide +kernel
theorem p1719 : chkP 55008 32 = true := by decide +kernel
theorem p1720 : chkP 55040 32 = true := by decide +kernel
theorem p1721 : chkP 55072 32 = true := by decide +kernel
theorem p1722 : chkP 55104 32 = true := by decide +kernel
theorem p1723 : chkP 55136 32 = true := by decide +kernel
theorem p1724 : chkP 55168 32 = true := by decide +kernel
theorem p1725 : chkP 55200 32 = true := by decide +kernel
theorem p1726 : chkP 55232 32 = true := by decide +kernel
theorem p1727 : chkP 55264 32 = true := by decide +kernel

end One.G.SLP
