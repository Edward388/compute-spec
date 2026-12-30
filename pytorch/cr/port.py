"""Makes crmath.h from the files of CORE-MATH: one text that g++ and the CUDA compiler both read. Only the replacements written here are made; each must fit as often as stated, otherwise the script stops."""
import os, re
H = os.path.dirname(os.path.abspath(__file__)) + "/"; out = []; notes = []
def body(name, extra):
    s = open(H + f"core-math/{name}.c").read(); lic = s[:s.index("*/") + 2]; s = s[s.index("*/") + 2:]
    n = lambda pat, rep, times, flags=re.S: _sub(pat, rep, times, flags)
    def _sub(pat, rep, times, flags):
        nonlocal s; s, k = re.subn(pat, rep, s, flags=flags); assert k == times, (name, pat, k)
    s = re.sub(r"#ifdef CORE_MATH_SUPPORT_ERRNO.*?#endif\n", "", s, flags=re.S); s = re.sub(r"[^\n]*#pragma[^\n]*\n", "", s); s = re.sub(r"#include[^\n]*\n", "", s); s = re.sub(r"// Warning: clang[^\n]*\n#if [^\n]*\n#endif\n", "", s)
    for a, b, t in extra: n(a, b, t)
    s = re.sub(r"typedef union \{[^\n]*\n", "", s); s = re.sub(r"\n\s*\n+", "\n", s).strip()
    out.append(f"{lic}\nnamespace cm_{name} {{\n{s}\n}}\n")
def trig(name, big):
    body(name, [
        (r"\A.*?(?=typedef union \{float f)", "\n", 1),                                                        # their roundeven for old compilers: rint below does the same
        (r"#if \(defined\(__clang__\)[^\n]*\n[^\n]*\n#else\n[^\n]*\n#endif\ntypedef uint64_t u64;\n", "", 1),       # names of integer types: defined once below
        (r"static (\w+) __attribute__\(\(noinline\)\)", r"FN \1", 3), (r"static inline", "FN", big), (r"roundeven_finite", "CM_RINT", 2),
        (r"static const double (b|a|tb)\[\]", r"CM_TABLE double \1[]", 3), (r"\nfloat cr_", r"\nFN float cr_", 1)])
trig("cosf", 2); trig("sinf", 3)
body("expf", [(r"\nfloat cr_", r"\nFN float cr_", 1)])
body("rsqrtf", [(r"\n#ifdef __INTEL_CLANG_COMPILER.*\Z", "\n", 1), (r"\n\s*feraiseexcept \(FE_INVALID\);", "", 1), (r'__builtin_nanf\("<0"\)', "0.0f/0.0f", 1), (r"\nfloat cr_", r"\nFN float cr_", 1)])
HEAD = """// Correctly rounded cos, sin, exp and 1/sqrt for fp32: the exact value, rounded once (half to even). The same text for g++ and for the CUDA compiler.
// Written by port.py from the files of the CORE-MATH project (core-math/, MIT licence, kept below in front of each part). Do not edit.
// Compile without contraction of a*b+c and without fast-math: g++ -ffp-contract=off ; CUDA -fmad=false -ftz=false -prec-div=true -prec-sqrt=true . An fma is used only where the original writes one.
#ifndef CSPEC_CRMATH_H
#define CSPEC_CRMATH_H
#ifndef FN
#define FN static inline
#endif
#if defined(__CUDA_ARCH__) || defined(__CUDACC_RTC__) || defined(__HIP__)
#define CM_TABLE static __device__ const
#define CM_RINT(x) rint(x)
#define __builtin_fmaf fmaf
#define __builtin_fmax fmax
#define __builtin_fabsf fabsf
#define __builtin_copysignf copysignf
#define __builtin_sqrt sqrt
#define __builtin_inff() (1.0f/0.0f)
#undef __builtin_expect
#define __builtin_expect(x, y) (x)
typedef unsigned int uint32_t; typedef int int32_t; typedef unsigned long long uint64_t; typedef long long int64_t;
#else
#include <stdint.h>
#include <math.h>
#define CM_TABLE static const
#define CM_RINT(x) __builtin_rint(x)
#endif
#ifdef __FAST_MATH__
#error "fast-math changes the results"
#endif
typedef uint64_t u64; typedef unsigned __int128 u128;
typedef union {float f; uint32_t u;} b32u32_u; typedef union {double f; uint64_t u;} b64u64_u;

"""
TAIL = """
// NaN always comes out as 0x7fc00000: which bits a NaN carries differs from chip to chip.
FN float cm_nan(float r) { b32u32_u t; t.f = r; if ((t.u << 1) > 0xff000000u) t.u = 0x7fc00000u; return t.f; }
FN float cr_cos(float x) { return cm_nan(cm_cosf::cr_cosf(x)); }
FN float cr_sin(float x) { return cm_nan(cm_sinf::cr_sinf(x)); }
FN float cr_exp(float x) { return cm_nan(cm_expf::cr_expf(x)); }
FN float cr_rsqrt(float x) { return cm_nan(cm_rsqrtf::cr_rsqrtf(x)); }
#endif
"""
open(H + "crmath.h", "w").write(HEAD + "\n".join(out) + TAIL)
