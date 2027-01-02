import One.G.SiluP.P29   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 61440 .. 63487 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1920 : chkP 61440 32 = true := by decide +kernel
theorem p1921 : chkP 61472 32 = true := by decide +kernel
theorem p1922 : chkP 61504 32 = true := by decide +kernel
theorem p1923 : chkP 61536 32 = true := by decide +kernel
theorem p1924 : chkP 61568 32 = true := by decide +kernel
theorem p1925 : chkP 61600 32 = true := by decide +kernel
theorem p1926 : chkP 61632 32 = true := by decide +kernel
theorem p1927 : chkP 61664 32 = true := by decide +kernel
theorem p1928 : chkP 61696 32 = true := by decide +kernel
theorem p1929 : chkP 61728 32 = true := by decide +kernel
theorem p1930 : chkP 61760 32 = true := by decide +kernel
theorem p1931 : chkP 61792 32 = true := by decide +kernel
theorem p1932 : chkP 61824 32 = true := by decide +kernel
theorem p1933 : chkP 61856 32 = true := by decide +kernel
theorem p1934 : chkP 61888 32 = true := by decide +kernel
theorem p1935 : chkP 61920 32 = true := by decide +kernel
theorem p1936 : chkP 61952 32 = true := by decide +kernel
theorem p1937 : chkP 61984 32 = true := by decide +kernel
theorem p1938 : chkP 62016 32 = true := by decide +kernel
theorem p1939 : chkP 62048 32 = true := by decide +kernel
theorem p1940 : chkP 62080 32 = true := by decide +kernel
theorem p1941 : chkP 62112 32 = true := by decide +kernel
theorem p1942 : chkP 62144 32 = true := by decide +kernel
theorem p1943 : chkP 62176 32 = true := by decide +kernel
theorem p1944 : chkP 62208 32 = true := by decide +kernel
theorem p1945 : chkP 62240 32 = true := by decide +kernel
theorem p1946 : chkP 62272 32 = true := by decide +kernel
theorem p1947 : chkP 62304 32 = true := by decide +kernel
theorem p1948 : chkP 62336 32 = true := by decide +kernel
theorem p1949 : chkP 62368 32 = true := by decide +kernel
theorem p1950 : chkP 62400 32 = true := by decide +kernel
theorem p1951 : chkP 62432 32 = true := by decide +kernel
theorem p1952 : chkP 62464 32 = true := by decide +kernel
theorem p1953 : chkP 62496 32 = true := by decide +kernel
theorem p1954 : chkP 62528 32 = true := by decide +kernel
theorem p1955 : chkP 62560 32 = true := by decide +kernel
theorem p1956 : chkP 62592 32 = true := by decide +kernel
theorem p1957 : chkP 62624 32 = true := by decide +kernel
theorem p1958 : chkP 62656 32 = true := by decide +kernel
theorem p1959 : chkP 62688 32 = true := by decide +kernel
theorem p1960 : chkP 62720 32 = true := by decide +kernel
theorem p1961 : chkP 62752 32 = true := by decide +kernel
theorem p1962 : chkP 62784 32 = true := by decide +kernel
theorem p1963 : chkP 62816 32 = true := by decide +kernel
theorem p1964 : chkP 62848 32 = true := by decide +kernel
theorem p1965 : chkP 62880 32 = true := by decide +kernel
theorem p1966 : chkP 62912 32 = true := by decide +kernel
theorem p1967 : chkP 62944 32 = true := by decide +kernel
theorem p1968 : chkP 62976 32 = true := by decide +kernel
theorem p1969 : chkP 63008 32 = true := by decide +kernel
theorem p1970 : chkP 63040 32 = true := by decide +kernel
theorem p1971 : chkP 63072 32 = true := by decide +kernel
theorem p1972 : chkP 63104 32 = true := by decide +kernel
theorem p1973 : chkP 63136 32 = true := by decide +kernel
theorem p1974 : chkP 63168 32 = true := by decide +kernel
theorem p1975 : chkP 63200 32 = true := by decide +kernel
theorem p1976 : chkP 63232 32 = true := by decide +kernel
theorem p1977 : chkP 63264 32 = true := by decide +kernel
theorem p1978 : chkP 63296 32 = true := by decide +kernel
theorem p1979 : chkP 63328 32 = true := by decide +kernel
theorem p1980 : chkP 63360 32 = true := by decide +kernel
theorem p1981 : chkP 63392 32 = true := by decide +kernel
theorem p1982 : chkP 63424 32 = true := by decide +kernel
theorem p1983 : chkP 63456 32 = true := by decide +kernel

end One.G.SLP
