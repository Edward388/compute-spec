import One.G.SiluNat

/-! # Every bf16 input is checked: `good x` for all 65,536 x, by the kernel (`decide +kernel`, no `native_decide`), in 32 parts -/

set_option linter.all false
set_option maxRecDepth 100000

namespace One.G.SL

theorem k0 : chk 0 2048 = true := by decide +kernel
theorem k1 : chk 2048 2048 = true := by decide +kernel
theorem k2 : chk 4096 2048 = true := by decide +kernel
theorem k3 : chk 6144 2048 = true := by decide +kernel
theorem k4 : chk 8192 2048 = true := by decide +kernel
theorem k5 : chk 10240 2048 = true := by decide +kernel
theorem k6 : chk 12288 2048 = true := by decide +kernel
theorem k7 : chk 14336 2048 = true := by decide +kernel
theorem k8 : chk 16384 2048 = true := by decide +kernel
theorem k9 : chk 18432 2048 = true := by decide +kernel
theorem k10 : chk 20480 2048 = true := by decide +kernel
theorem k11 : chk 22528 2048 = true := by decide +kernel
theorem k12 : chk 24576 2048 = true := by decide +kernel
theorem k13 : chk 26624 2048 = true := by decide +kernel
theorem k14 : chk 28672 2048 = true := by decide +kernel
theorem k15 : chk 30720 2048 = true := by decide +kernel
theorem k16 : chk 32768 2048 = true := by decide +kernel
theorem k17 : chk 34816 2048 = true := by decide +kernel
theorem k18 : chk 36864 2048 = true := by decide +kernel
theorem k19 : chk 38912 2048 = true := by decide +kernel
theorem k20 : chk 40960 2048 = true := by decide +kernel
theorem k21 : chk 43008 2048 = true := by decide +kernel
theorem k22 : chk 45056 2048 = true := by decide +kernel
theorem k23 : chk 47104 2048 = true := by decide +kernel
theorem k24 : chk 49152 2048 = true := by decide +kernel
theorem k25 : chk 51200 2048 = true := by decide +kernel
theorem k26 : chk 53248 2048 = true := by decide +kernel
theorem k27 : chk 55296 2048 = true := by decide +kernel
theorem k28 : chk 57344 2048 = true := by decide +kernel
theorem k29 : chk 59392 2048 = true := by decide +kernel
theorem k30 : chk 61440 2048 = true := by decide +kernel
theorem k31 : chk 63488 2048 = true := by decide +kernel

theorem chk_spec {lo n : ℕ} (h : chk lo n = true) : ∀ i < n, good (lo + i) = true := by
  intro i hi; unfold chk at h; rw [List.all_eq_true] at h; exact h i (List.mem_range.2 hi)

/-- **`good x` for every x below 2^16** -/
theorem good_all (x : ℕ) (hx : x < 2 ^ 16) : good x = true := by
  have hq : x / 2048 < 32 := by omega
  have e : x = x / 2048 * 2048 + x % 2048 := (Nat.div_add_mod' x 2048).symm
  have hr : x % 2048 < 2048 := Nat.mod_lt _ (by norm_num)
  generalize x / 2048 = q at hq e
  generalize x % 2048 = r at hr e
  subst e
  interval_cases q
  all_goals first
    | exact chk_spec k0 r hr
    | exact chk_spec k1 r hr
    | exact chk_spec k2 r hr
    | exact chk_spec k3 r hr
    | exact chk_spec k4 r hr
    | exact chk_spec k5 r hr
    | exact chk_spec k6 r hr
    | exact chk_spec k7 r hr
    | exact chk_spec k8 r hr
    | exact chk_spec k9 r hr
    | exact chk_spec k10 r hr
    | exact chk_spec k11 r hr
    | exact chk_spec k12 r hr
    | exact chk_spec k13 r hr
    | exact chk_spec k14 r hr
    | exact chk_spec k15 r hr
    | exact chk_spec k16 r hr
    | exact chk_spec k17 r hr
    | exact chk_spec k18 r hr
    | exact chk_spec k19 r hr
    | exact chk_spec k20 r hr
    | exact chk_spec k21 r hr
    | exact chk_spec k22 r hr
    | exact chk_spec k23 r hr
    | exact chk_spec k24 r hr
    | exact chk_spec k25 r hr
    | exact chk_spec k26 r hr
    | exact chk_spec k27 r hr
    | exact chk_spec k28 r hr
    | exact chk_spec k29 r hr
    | exact chk_spec k30 r hr
    | exact chk_spec k31 r hr

end One.G.SL
