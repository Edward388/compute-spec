import One.G.SiluP.P27   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 57344 .. 59391 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1792 : chkP 57344 32 = true := by decide +kernel
theorem p1793 : chkP 57376 32 = true := by decide +kernel
theorem p1794 : chkP 57408 32 = true := by decide +kernel
theorem p1795 : chkP 57440 32 = true := by decide +kernel
theorem p1796 : chkP 57472 32 = true := by decide +kernel
theorem p1797 : chkP 57504 32 = true := by decide +kernel
theorem p1798 : chkP 57536 32 = true := by decide +kernel
theorem p1799 : chkP 57568 32 = true := by decide +kernel
theorem p1800 : chkP 57600 32 = true := by decide +kernel
theorem p1801 : chkP 57632 32 = true := by decide +kernel
theorem p1802 : chkP 57664 32 = true := by decide +kernel
theorem p1803 : chkP 57696 32 = true := by decide +kernel
theorem p1804 : chkP 57728 32 = true := by decide +kernel
theorem p1805 : chkP 57760 32 = true := by decide +kernel
theorem p1806 : chkP 57792 32 = true := by decide +kernel
theorem p1807 : chkP 57824 32 = true := by decide +kernel
theorem p1808 : chkP 57856 32 = true := by decide +kernel
theorem p1809 : chkP 57888 32 = true := by decide +kernel
theorem p1810 : chkP 57920 32 = true := by decide +kernel
theorem p1811 : chkP 57952 32 = true := by decide +kernel
theorem p1812 : chkP 57984 32 = true := by decide +kernel
theorem p1813 : chkP 58016 32 = true := by decide +kernel
theorem p1814 : chkP 58048 32 = true := by decide +kernel
theorem p1815 : chkP 58080 32 = true := by decide +kernel
theorem p1816 : chkP 58112 32 = true := by decide +kernel
theorem p1817 : chkP 58144 32 = true := by decide +kernel
theorem p1818 : chkP 58176 32 = true := by decide +kernel
theorem p1819 : chkP 58208 32 = true := by decide +kernel
theorem p1820 : chkP 58240 32 = true := by decide +kernel
theorem p1821 : chkP 58272 32 = true := by decide +kernel
theorem p1822 : chkP 58304 32 = true := by decide +kernel
theorem p1823 : chkP 58336 32 = true := by decide +kernel
theorem p1824 : chkP 58368 32 = true := by decide +kernel
theorem p1825 : chkP 58400 32 = true := by decide +kernel
theorem p1826 : chkP 58432 32 = true := by decide +kernel
theorem p1827 : chkP 58464 32 = true := by decide +kernel
theorem p1828 : chkP 58496 32 = true := by decide +kernel
theorem p1829 : chkP 58528 32 = true := by decide +kernel
theorem p1830 : chkP 58560 32 = true := by decide +kernel
theorem p1831 : chkP 58592 32 = true := by decide +kernel
theorem p1832 : chkP 58624 32 = true := by decide +kernel
theorem p1833 : chkP 58656 32 = true := by decide +kernel
theorem p1834 : chkP 58688 32 = true := by decide +kernel
theorem p1835 : chkP 58720 32 = true := by decide +kernel
theorem p1836 : chkP 58752 32 = true := by decide +kernel
theorem p1837 : chkP 58784 32 = true := by decide +kernel
theorem p1838 : chkP 58816 32 = true := by decide +kernel
theorem p1839 : chkP 58848 32 = true := by decide +kernel
theorem p1840 : chkP 58880 32 = true := by decide +kernel
theorem p1841 : chkP 58912 32 = true := by decide +kernel
theorem p1842 : chkP 58944 32 = true := by decide +kernel
theorem p1843 : chkP 58976 32 = true := by decide +kernel
theorem p1844 : chkP 59008 32 = true := by decide +kernel
theorem p1845 : chkP 59040 32 = true := by decide +kernel
theorem p1846 : chkP 59072 32 = true := by decide +kernel
theorem p1847 : chkP 59104 32 = true := by decide +kernel
theorem p1848 : chkP 59136 32 = true := by decide +kernel
theorem p1849 : chkP 59168 32 = true := by decide +kernel
theorem p1850 : chkP 59200 32 = true := by decide +kernel
theorem p1851 : chkP 59232 32 = true := by decide +kernel
theorem p1852 : chkP 59264 32 = true := by decide +kernel
theorem p1853 : chkP 59296 32 = true := by decide +kernel
theorem p1854 : chkP 59328 32 = true := by decide +kernel
theorem p1855 : chkP 59360 32 = true := by decide +kernel

end One.G.SLP
