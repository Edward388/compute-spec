import One.G.SiluP.P30   -- built after it: four chains of eight, so that a build holds about four parts (7 GB each) at once
import One.G.SiluPBase

/-! # The program computes the plan: inputs 63488 .. 65535 (kernel, `decide +kernel`, 64 checks of 32 inputs) -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SLP
open One One.G

theorem p1984 : chkP 63488 32 = true := by decide +kernel
theorem p1985 : chkP 63520 32 = true := by decide +kernel
theorem p1986 : chkP 63552 32 = true := by decide +kernel
theorem p1987 : chkP 63584 32 = true := by decide +kernel
theorem p1988 : chkP 63616 32 = true := by decide +kernel
theorem p1989 : chkP 63648 32 = true := by decide +kernel
theorem p1990 : chkP 63680 32 = true := by decide +kernel
theorem p1991 : chkP 63712 32 = true := by decide +kernel
theorem p1992 : chkP 63744 32 = true := by decide +kernel
theorem p1993 : chkP 63776 32 = true := by decide +kernel
theorem p1994 : chkP 63808 32 = true := by decide +kernel
theorem p1995 : chkP 63840 32 = true := by decide +kernel
theorem p1996 : chkP 63872 32 = true := by decide +kernel
theorem p1997 : chkP 63904 32 = true := by decide +kernel
theorem p1998 : chkP 63936 32 = true := by decide +kernel
theorem p1999 : chkP 63968 32 = true := by decide +kernel
theorem p2000 : chkP 64000 32 = true := by decide +kernel
theorem p2001 : chkP 64032 32 = true := by decide +kernel
theorem p2002 : chkP 64064 32 = true := by decide +kernel
theorem p2003 : chkP 64096 32 = true := by decide +kernel
theorem p2004 : chkP 64128 32 = true := by decide +kernel
theorem p2005 : chkP 64160 32 = true := by decide +kernel
theorem p2006 : chkP 64192 32 = true := by decide +kernel
theorem p2007 : chkP 64224 32 = true := by decide +kernel
theorem p2008 : chkP 64256 32 = true := by decide +kernel
theorem p2009 : chkP 64288 32 = true := by decide +kernel
theorem p2010 : chkP 64320 32 = true := by decide +kernel
theorem p2011 : chkP 64352 32 = true := by decide +kernel
theorem p2012 : chkP 64384 32 = true := by decide +kernel
theorem p2013 : chkP 64416 32 = true := by decide +kernel
theorem p2014 : chkP 64448 32 = true := by decide +kernel
theorem p2015 : chkP 64480 32 = true := by decide +kernel
theorem p2016 : chkP 64512 32 = true := by decide +kernel
theorem p2017 : chkP 64544 32 = true := by decide +kernel
theorem p2018 : chkP 64576 32 = true := by decide +kernel
theorem p2019 : chkP 64608 32 = true := by decide +kernel
theorem p2020 : chkP 64640 32 = true := by decide +kernel
theorem p2021 : chkP 64672 32 = true := by decide +kernel
theorem p2022 : chkP 64704 32 = true := by decide +kernel
theorem p2023 : chkP 64736 32 = true := by decide +kernel
theorem p2024 : chkP 64768 32 = true := by decide +kernel
theorem p2025 : chkP 64800 32 = true := by decide +kernel
theorem p2026 : chkP 64832 32 = true := by decide +kernel
theorem p2027 : chkP 64864 32 = true := by decide +kernel
theorem p2028 : chkP 64896 32 = true := by decide +kernel
theorem p2029 : chkP 64928 32 = true := by decide +kernel
theorem p2030 : chkP 64960 32 = true := by decide +kernel
theorem p2031 : chkP 64992 32 = true := by decide +kernel
theorem p2032 : chkP 65024 32 = true := by decide +kernel
theorem p2033 : chkP 65056 32 = true := by decide +kernel
theorem p2034 : chkP 65088 32 = true := by decide +kernel
theorem p2035 : chkP 65120 32 = true := by decide +kernel
theorem p2036 : chkP 65152 32 = true := by decide +kernel
theorem p2037 : chkP 65184 32 = true := by decide +kernel
theorem p2038 : chkP 65216 32 = true := by decide +kernel
theorem p2039 : chkP 65248 32 = true := by decide +kernel
theorem p2040 : chkP 65280 32 = true := by decide +kernel
theorem p2041 : chkP 65312 32 = true := by decide +kernel
theorem p2042 : chkP 65344 32 = true := by decide +kernel
theorem p2043 : chkP 65376 32 = true := by decide +kernel
theorem p2044 : chkP 65408 32 = true := by decide +kernel
theorem p2045 : chkP 65440 32 = true := by decide +kernel
theorem p2046 : chkP 65472 32 = true := by decide +kernel
theorem p2047 : chkP 65504 32 = true := by decide +kernel

end One.G.SLP
