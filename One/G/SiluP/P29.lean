import One.G.SiluP.P28   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 59392 .. 61439 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1856 : chkP 59392 32 = true := by decide +kernel
theorem p1857 : chkP 59424 32 = true := by decide +kernel
theorem p1858 : chkP 59456 32 = true := by decide +kernel
theorem p1859 : chkP 59488 32 = true := by decide +kernel
theorem p1860 : chkP 59520 32 = true := by decide +kernel
theorem p1861 : chkP 59552 32 = true := by decide +kernel
theorem p1862 : chkP 59584 32 = true := by decide +kernel
theorem p1863 : chkP 59616 32 = true := by decide +kernel
theorem p1864 : chkP 59648 32 = true := by decide +kernel
theorem p1865 : chkP 59680 32 = true := by decide +kernel
theorem p1866 : chkP 59712 32 = true := by decide +kernel
theorem p1867 : chkP 59744 32 = true := by decide +kernel
theorem p1868 : chkP 59776 32 = true := by decide +kernel
theorem p1869 : chkP 59808 32 = true := by decide +kernel
theorem p1870 : chkP 59840 32 = true := by decide +kernel
theorem p1871 : chkP 59872 32 = true := by decide +kernel
theorem p1872 : chkP 59904 32 = true := by decide +kernel
theorem p1873 : chkP 59936 32 = true := by decide +kernel
theorem p1874 : chkP 59968 32 = true := by decide +kernel
theorem p1875 : chkP 60000 32 = true := by decide +kernel
theorem p1876 : chkP 60032 32 = true := by decide +kernel
theorem p1877 : chkP 60064 32 = true := by decide +kernel
theorem p1878 : chkP 60096 32 = true := by decide +kernel
theorem p1879 : chkP 60128 32 = true := by decide +kernel
theorem p1880 : chkP 60160 32 = true := by decide +kernel
theorem p1881 : chkP 60192 32 = true := by decide +kernel
theorem p1882 : chkP 60224 32 = true := by decide +kernel
theorem p1883 : chkP 60256 32 = true := by decide +kernel
theorem p1884 : chkP 60288 32 = true := by decide +kernel
theorem p1885 : chkP 60320 32 = true := by decide +kernel
theorem p1886 : chkP 60352 32 = true := by decide +kernel
theorem p1887 : chkP 60384 32 = true := by decide +kernel
theorem p1888 : chkP 60416 32 = true := by decide +kernel
theorem p1889 : chkP 60448 32 = true := by decide +kernel
theorem p1890 : chkP 60480 32 = true := by decide +kernel
theorem p1891 : chkP 60512 32 = true := by decide +kernel
theorem p1892 : chkP 60544 32 = true := by decide +kernel
theorem p1893 : chkP 60576 32 = true := by decide +kernel
theorem p1894 : chkP 60608 32 = true := by decide +kernel
theorem p1895 : chkP 60640 32 = true := by decide +kernel
theorem p1896 : chkP 60672 32 = true := by decide +kernel
theorem p1897 : chkP 60704 32 = true := by decide +kernel
theorem p1898 : chkP 60736 32 = true := by decide +kernel
theorem p1899 : chkP 60768 32 = true := by decide +kernel
theorem p1900 : chkP 60800 32 = true := by decide +kernel
theorem p1901 : chkP 60832 32 = true := by decide +kernel
theorem p1902 : chkP 60864 32 = true := by decide +kernel
theorem p1903 : chkP 60896 32 = true := by decide +kernel
theorem p1904 : chkP 60928 32 = true := by decide +kernel
theorem p1905 : chkP 60960 32 = true := by decide +kernel
theorem p1906 : chkP 60992 32 = true := by decide +kernel
theorem p1907 : chkP 61024 32 = true := by decide +kernel
theorem p1908 : chkP 61056 32 = true := by decide +kernel
theorem p1909 : chkP 61088 32 = true := by decide +kernel
theorem p1910 : chkP 61120 32 = true := by decide +kernel
theorem p1911 : chkP 61152 32 = true := by decide +kernel
theorem p1912 : chkP 61184 32 = true := by decide +kernel
theorem p1913 : chkP 61216 32 = true := by decide +kernel
theorem p1914 : chkP 61248 32 = true := by decide +kernel
theorem p1915 : chkP 61280 32 = true := by decide +kernel
theorem p1916 : chkP 61312 32 = true := by decide +kernel
theorem p1917 : chkP 61344 32 = true := by decide +kernel
theorem p1918 : chkP 61376 32 = true := by decide +kernel
theorem p1919 : chkP 61408 32 = true := by decide +kernel

end One.G.SLP
