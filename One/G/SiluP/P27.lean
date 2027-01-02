import One.G.SiluP.P26   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 55296 .. 57343 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1728 : chkP 55296 32 = true := by decide +kernel
theorem p1729 : chkP 55328 32 = true := by decide +kernel
theorem p1730 : chkP 55360 32 = true := by decide +kernel
theorem p1731 : chkP 55392 32 = true := by decide +kernel
theorem p1732 : chkP 55424 32 = true := by decide +kernel
theorem p1733 : chkP 55456 32 = true := by decide +kernel
theorem p1734 : chkP 55488 32 = true := by decide +kernel
theorem p1735 : chkP 55520 32 = true := by decide +kernel
theorem p1736 : chkP 55552 32 = true := by decide +kernel
theorem p1737 : chkP 55584 32 = true := by decide +kernel
theorem p1738 : chkP 55616 32 = true := by decide +kernel
theorem p1739 : chkP 55648 32 = true := by decide +kernel
theorem p1740 : chkP 55680 32 = true := by decide +kernel
theorem p1741 : chkP 55712 32 = true := by decide +kernel
theorem p1742 : chkP 55744 32 = true := by decide +kernel
theorem p1743 : chkP 55776 32 = true := by decide +kernel
theorem p1744 : chkP 55808 32 = true := by decide +kernel
theorem p1745 : chkP 55840 32 = true := by decide +kernel
theorem p1746 : chkP 55872 32 = true := by decide +kernel
theorem p1747 : chkP 55904 32 = true := by decide +kernel
theorem p1748 : chkP 55936 32 = true := by decide +kernel
theorem p1749 : chkP 55968 32 = true := by decide +kernel
theorem p1750 : chkP 56000 32 = true := by decide +kernel
theorem p1751 : chkP 56032 32 = true := by decide +kernel
theorem p1752 : chkP 56064 32 = true := by decide +kernel
theorem p1753 : chkP 56096 32 = true := by decide +kernel
theorem p1754 : chkP 56128 32 = true := by decide +kernel
theorem p1755 : chkP 56160 32 = true := by decide +kernel
theorem p1756 : chkP 56192 32 = true := by decide +kernel
theorem p1757 : chkP 56224 32 = true := by decide +kernel
theorem p1758 : chkP 56256 32 = true := by decide +kernel
theorem p1759 : chkP 56288 32 = true := by decide +kernel
theorem p1760 : chkP 56320 32 = true := by decide +kernel
theorem p1761 : chkP 56352 32 = true := by decide +kernel
theorem p1762 : chkP 56384 32 = true := by decide +kernel
theorem p1763 : chkP 56416 32 = true := by decide +kernel
theorem p1764 : chkP 56448 32 = true := by decide +kernel
theorem p1765 : chkP 56480 32 = true := by decide +kernel
theorem p1766 : chkP 56512 32 = true := by decide +kernel
theorem p1767 : chkP 56544 32 = true := by decide +kernel
theorem p1768 : chkP 56576 32 = true := by decide +kernel
theorem p1769 : chkP 56608 32 = true := by decide +kernel
theorem p1770 : chkP 56640 32 = true := by decide +kernel
theorem p1771 : chkP 56672 32 = true := by decide +kernel
theorem p1772 : chkP 56704 32 = true := by decide +kernel
theorem p1773 : chkP 56736 32 = true := by decide +kernel
theorem p1774 : chkP 56768 32 = true := by decide +kernel
theorem p1775 : chkP 56800 32 = true := by decide +kernel
theorem p1776 : chkP 56832 32 = true := by decide +kernel
theorem p1777 : chkP 56864 32 = true := by decide +kernel
theorem p1778 : chkP 56896 32 = true := by decide +kernel
theorem p1779 : chkP 56928 32 = true := by decide +kernel
theorem p1780 : chkP 56960 32 = true := by decide +kernel
theorem p1781 : chkP 56992 32 = true := by decide +kernel
theorem p1782 : chkP 57024 32 = true := by decide +kernel
theorem p1783 : chkP 57056 32 = true := by decide +kernel
theorem p1784 : chkP 57088 32 = true := by decide +kernel
theorem p1785 : chkP 57120 32 = true := by decide +kernel
theorem p1786 : chkP 57152 32 = true := by decide +kernel
theorem p1787 : chkP 57184 32 = true := by decide +kernel
theorem p1788 : chkP 57216 32 = true := by decide +kernel
theorem p1789 : chkP 57248 32 = true := by decide +kernel
theorem p1790 : chkP 57280 32 = true := by decide +kernel
theorem p1791 : chkP 57312 32 = true := by decide +kernel

end One.G.SLP
