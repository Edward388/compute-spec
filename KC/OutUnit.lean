import KC.OutProof
import KC.Peak
import KC.Up

/-! # The printed answer of each unit: when the "not sure" bit is off, it is the exact sum rounded once
`finish_sound` (KC/OutProof.lean) is about one interval. Here the interval is the one of the three units. -/
namespace KC.Hw

theorem rndTo_scale (q : ℕ) {y : ℝ} (hy : 0 < y) (k : ℤ) : rndTo q (y * 2 ^ k) = rndTo q y * 2 ^ k := by
  have l1 := Int.zpow_log_le_self (b := 2) (by norm_num) hy
  have l2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) y
  push_cast at l1 l2
  have P : (0:ℝ) < 2 ^ k := by positivity
  have L : Int.log 2 (y * 2 ^ k) = Int.log 2 y + k := by
    apply log_eq
    · rw [zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right l1 P.le
    · rw [show Int.log 2 y + k + 1 = (Int.log 2 y + 1) + k by ring, zpow_add₀ (by norm_num)]; exact mul_lt_mul_of_pos_right l2 P
  unfold rndTo
  rw [L, show Int.log 2 y + k - ((q:ℤ) - 1) = (Int.log 2 y - ((q:ℤ) - 1)) + k by ring, zpow_add₀ (by norm_num), mul_div_mul_right _ _ P.ne', mul_assoc]

theorem IsBf.scale {q x : ℕ} {c : ℤ} {y : ℝ} {ex f : ℕ} (h : IsBf q x c y ex f) (k : ℤ) : IsBf q x (c - k) (y * 2 ^ k) ex f := by
  obtain ⟨y0, h⟩ := h
  have P : (0:ℝ) < 2 ^ k := by positivity
  refine ⟨by positivity, ?_⟩
  rw [rndTo_scale q y0]
  rcases h with ⟨a, b, d, e⟩ | ⟨a, b, d⟩
  · left; refine ⟨a, b, d, ?_⟩
    rw [e, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  · right; refine ⟨a, b, ?_⟩
    rw [show ((2 ^ x - 1 : ℕ) : ℤ) - (c - k) = (((2 ^ x - 1 : ℕ) : ℤ) - c) + k by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right d P.le

/-- **The printed number `(s, ex, f)` is the real number `S` rounded once**, to the nearest with ties to even: `q` significant bits, exponent field of `x` bits with offset `bias`.
Zero only for `S = 0`; the largest field with `f = 0` means that the rounded value is too large for the format. A result below the normal range is never printed. -/
def Correct (q x : ℕ) (bias : ℤ) (S : ℝ) (s ex f : ℕ) : Prop :=
  (S = 0 ∧ ex = 0 ∧ f = 0) ∨ (S ≠ 0 ∧ (s = 0 ↔ 0 < S) ∧ IsBf q x bias |S| ex f)

/-- Sizes of the output circuit: `W` bits, `q` significant bits and an `x`-bit exponent in the answer; `off` is `sg` written with `ew+2` bits; register exponents stay below `B`. -/
structure SizesOut (W cb J q x ew off B : ℕ) (sg : ℤ) : Prop where
  hq : 2 ≤ q
  hqW : q + 1 ≤ W
  hW : W < 2 ^ 32
  hJ : J < 32
  hJW : W ≤ 2 ^ (J + 1)
  hcb : W ≤ 2 ^ cb
  hcb' : cb ≤ ew + 2
  hx : 2 ≤ x
  hxe : x ≤ ew + 1
  hew : ew + 1 < 2 ^ 32
  hoff : ((off : ℕ) : ℤ) = sg ∨ ((off : ℕ) : ℤ) = sg + 2 ^ (ew + 2)
  hoff' : off < 2 ^ (ew + 2)
  lo : (W : ℤ) ≤ sg + 2 ^ (ew + 1)
  up : (B : ℤ) + sg + 1 < 2 ^ (ew + 1)

/-- The circuit never decides when the error reaches the register's value. -/
theorem finish_lt {W cb J q x ew off s m e err big s' ex f : ℕ} (h : finish natOps true W cb J q x ew off s m e err big = [s', ex, f, 0]) :
    (m = 0 ∧ err = 0) ∨ err < m := by
  unfold finish at h
  simp only [if_true, List.cons.injEq, and_true] at h
  have h4 := h.2.2.2
  by_cases c : m = 0 ∧ err = 0
  · exact Or.inl c
  · right
    by_contra k
    have k1 : natOps.eq (natOps.lt err m) (natOps.lit 1 0) = 1 := by simp [natOps, k]
    have k2 : natOps.mux 1 (natOps.eq m (natOps.lit W 0)) (natOps.eq err (natOps.lit W 0)) (natOps.lit 1 0) = 0 := by
      by_cases d : m = 0
      · have : err ≠ 0 := fun g => c ⟨d, g⟩
        simp [natOps, d, this]
      · simp [natOps, d]
    rw [k1, k2] at h4
    have k3 : ∀ u : ℕ, or1 natOps u 1 = 1 := fun u => by by_cases g : u = 0 <;> simp [or1, natOps, g]
    have k4 : ∀ v : ℕ, or1 natOps 1 v = 1 := fun v => by simp [or1, natOps]
    rw [k3, k4, k4] at h4
    simp [natOps] at h4

theorem finish_value {W cb J q x ew off B : ℕ} {sg : ℤ} (z : SizesOut W cb J q x ew off B sg) {s m e err big : ℕ} (he : e ≤ B) (hm : m < 2 ^ (W - 1)) (b : ℤ) {S : ℝ}
    (hS : big = 0 → |val b ⟨s, m, e⟩ - S| ≤ err * 2 ^ ((e : ℤ) + b)) {s' ex f : ℕ}
    (h : finish natOps true W cb J q x ew off s m e err big = [s', ex, f, 0]) : Correct q x (sg - ((W : ℤ) - 1) - b) S s' ex f := by
  have hm : m + err < 2 ^ W := by
    have w2 : 2 ^ W = 2 ^ (W - 1) * 2 := by rw [← pow_succ]; congr 1; have := z.hqW; omega
    rcases finish_lt h with ⟨u, v⟩ | u <;> omega
  obtain ⟨h1, h2, h3⟩ := finish_sound z.hq z.hqW z.hW z.hJ z.hJW z.hcb z.hcb' z.hx z.hxe z.hew hm z.hoff z.hoff' (by have := z.lo; omega) (by have := z.up; omega) s' ex f h
  have hS := hS h2
  have P : (0:ℝ) < 2 ^ ((e : ℤ) + b) := by positivity
  subst h1
  rcases h3 with ⟨m0, e0, x0, f0⟩ | h3
  · left; subst m0; subst e0
    refine ⟨?_, x0, f0⟩
    simp [val] at hS; exact hS
  · have low := (h3 _ le_rfl (by linarith [(Nat.cast_nonneg err : (0:ℝ) ≤ err)])).1
    have key : ∀ y : ℝ, ((m:ℝ) - err) * 2 ^ ((e : ℤ) + b) ≤ y → y ≤ ((m:ℝ) + err) * 2 ^ ((e : ℤ) + b) → 0 < y ∧ IsBf q x (sg - ((W : ℤ) - 1) - b) y ex f := by
      intro y a c
      have r := (h3 (y / 2 ^ ((e : ℤ) + b)) (by rwa [le_div_iff₀ P]) (by rwa [div_le_iff₀ P])).scale ((e : ℤ) + b)
      rw [div_mul_cancel₀ _ P.ne', show (e : ℤ) + sg - ((W : ℤ) - 1) - ((e : ℤ) + b) = sg - ((W : ℤ) - 1) - b by ring] at r
      exact ⟨r.1, r⟩
    right
    rw [abs_le] at hS
    by_cases c : s' = 0
    · have v : val b ⟨s', m, e⟩ = m * 2 ^ ((e : ℤ) + b) := by simp [val, c]
      rw [v] at hS
      obtain ⟨k1, k2⟩ := key S (by nlinarith [hS.2]) (by nlinarith [hS.1])
      exact ⟨k1.ne', by simp [c, k1], by rwa [abs_of_pos k1]⟩
    · have v : val b ⟨s', m, e⟩ = -(m * 2 ^ ((e : ℤ) + b)) := by simp [val, c]
      rw [v] at hS
      obtain ⟨k1, k2⟩ := key (-S) (by nlinarith [hS.1]) (by nlinarith [hS.2])
      have k3 : S < 0 := by linarith
      exact ⟨k3.ne, by simp [c]; linarith, by rwa [abs_of_neg k3]⟩

/-- Input of the output circuit as a function of the name. -/
def regIn (a : Acc ℕ) (more : String → ℕ) : String → ℕ := fun n => if n = "rs" then a.s else if n = "rm" then a.m else if n = "re" then a.e else if n = "rf" then a.flag else more n

/-- **Scale-only-up unit: the printed answer.** `K = T (n+2)`, `T` the number of steps. -/
theorem output_up {w c ew eb J n E L kb q x cb J' off : ℕ} {sg : ℤ} (z : SizesUp w c ew eb J n E L) (zo : SizesOut (w + 1) cb J' q x ew off (E + L + 1) sg) (b : ℤ)
    (l : List (Fin n → Num ℕ)) (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) (hK : l.length * (n + 2) < 2 ^ w) {s ex f : ℕ}
    (h : output natOps "up" w ew kb q x cb J' off (regIn (runUp w c ew eb J l Acc.zero) fun _ => l.length * (n + 2)) = [s, ex, f, 0]) :
    Correct q x (sg - w - b) (l.map fun t => ∑ i, val b (t i)).sum s ex f := by
  have g0 : GoodUp w n E L b 0 0 0 Acc.zero := by
    refine ⟨by simp [Acc.zero], Nat.zero_le _, ?_, ?_, ?_⟩ <;> simp [Acc.zero, Acc.num, val]
  have g := runUp_good z b l g0 (by simpa using hl) ht
  rw [zero_add, zero_add, zero_add] at g
  set r := runUp w c ew eb J l Acc.zero with hr
  have w2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  have mm : natOps.shr (w + 1) r.m (natOps.lit 32 0) = r.m := by
    show r.m / 2 ^ (0 % 2 ^ 32) % 2 ^ (w + 1) = r.m
    rw [Nat.zero_mod, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by have := g.m; omega)
  have ee : (errUp natOps (w + 1) kb (l.length * (n + 2)) r.flag).1 = if r.flag = 0 then 0 else l.length * (n + 2) := by
    by_cases k : r.flag = 0
    · simp [errUp, natOps, k]
    · simp only [errUp, natOps, k, if_false, Nat.zero_mod, pow_zero, Nat.div_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
  have := finish_value zo (s := r.s) (m := r.m) (e := r.e) (err := if r.flag = 0 then 0 else l.length * (n + 2)) (big := (errUp natOps (w + 1) kb (l.length * (n + 2)) r.flag).2)
    g.e (by simpa using g.m) b (S := (l.map fun t => ∑ i, val b (t i)).sum) (fun _ => by
      by_cases k : r.flag = 0
      · have := g.exact k
        rw [if_pos k]; simp only [Acc.num] at this; rw [this]; simp
      · rw [if_neg k]; have := g.near; simp only [Acc.num] at this; push_cast; rw [mul_assoc]; exact this) (s' := s) (ex := ex) (f := f) (by
      rw [← h, ← ee]; unfold output; simp only [regIn]; simp [mm])
  convert this using 1; push_cast; ring

theorem errPeak_ok {W w kb ew K e pk flag : ℕ} (hw : w ≤ W) (hw1 : 1 ≤ w) (hW : W < 2 ^ 32) (hwe : w ≤ 2 ^ ew) (hK : K < 2 ^ kb) (he : e < 2 ^ ew) (hp : pk < 2 ^ ew) (f : flag ≠ 0)
    (h : (errPeak natOps W w kb ew K e pk flag).2 = 0) : (errPeak natOps W w kb ew K e pk flag).1 = K * 2 ^ (max pk e - e) := by
  have M : max pk e < 2 ^ ew := max_lt hp he
  have hd : natOps.sub ew (natOps.max ew pk e) e = max pk e - e := by
    show ((max pk e) % 2 ^ ew + (2 ^ ew - e % 2 ^ ew)) % 2 ^ ew = _
    rw [Nat.mod_eq_of_lt M, Nat.mod_eq_of_lt he, show max pk e + (2 ^ ew - e) = (max pk e - e) + 2 ^ ew by have := le_max_right pk e; omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  unfold errPeak at h ⊢
  simp only [hd] at h ⊢
  set d := max pk e - e with dd
  have fd : d ≤ w - 1 := by
    by_contra c
    have : natOps.lt (natOps.lit ew (w - 1)) d = 1 := by
      show (if (w - 1) % 2 ^ ew < d then 1 else 0) = 1
      rw [Nat.mod_eq_of_lt (by omega)]; exact if_pos (by omega)
    rw [this] at h; simp [or1, natOps, f] at h
  have x1 : K * 2 ^ d < 2 ^ (W + kb) := by
    calc K * 2 ^ d < 2 ^ kb * 2 ^ d := Nat.mul_lt_mul_of_pos_right hK (by positivity)
      _ = 2 ^ (kb + d) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (W + kb) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have xv : natOps.shl (W + kb) K d = K * 2 ^ d := Nat.mod_eq_of_lt x1
  rw [xv] at h ⊢
  have x2 : K * 2 ^ d < 2 ^ W := by
    by_contra c
    have q0 : K * 2 ^ d / 2 ^ W ≠ 0 := by rw [Ne, Nat.div_eq_zero_iff]; exact fun g => g.elim (by positivity) c
    have q1 : K * 2 ^ d / 2 ^ W < 2 ^ kb := by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm kb]; exact x1
    have : natOps.shr kb (K * 2 ^ d) (natOps.lit 32 W) = K * 2 ^ d / 2 ^ W := by
      show K * 2 ^ d / 2 ^ (W % 2 ^ 32) % 2 ^ kb = _
      rw [Nat.mod_eq_of_lt hW]; exact Nat.mod_eq_of_lt q1
    rw [this] at h
    have e0 : natOps.eq (K * 2 ^ d / 2 ^ W) (natOps.lit kb 0) = 0 := by
      rw [show natOps.lit kb 0 = 0 from Nat.zero_mod _]; exact if_neg q0
    rw [e0] at h
    by_cases g : natOps.lt (natOps.lit ew (w - 1)) d = 0 <;> simp [or1, natOps, f] at h g <;> simp_all
  show (if flag = 0 then _ else K * 2 ^ d / 2 ^ (0 % 2 ^ 32) % 2 ^ W) % 2 ^ W = _
  rw [if_neg f, Nat.zero_mod, pow_zero, Nat.div_one, Nat.mod_mod]; exact Nat.mod_eq_of_lt x2

theorem runPeak_lt {w c ew J n : ℕ} (l : List (Fin n → Num ℕ)) : ∀ a : Acc ℕ × ℕ, a.2 < 2 ^ ew → (runPeak w c ew J l a).2 < 2 ^ ew := by
  induction l with
  | nil => intro a h; simpa [runPeak] using h
  | cons t l ih => intro a _; exact ih _ (Nat.mod_lt _ (by positivity))

/-- **Unit that keeps the largest scale: the printed answer.** -/
theorem output_peak {w c ew J n E L kb q x cb J' off : ℕ} {sg : ℤ} (z : Sizes w c ew J n E L) (zo : SizesOut (w + 1) cb J' q x ew off (2 ^ ew - 1) sg) (b : ℤ) (hwe : w ≤ 2 ^ ew)
    (l : List (Fin n → Num ℕ)) (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) (hK : l.length * (n + 2) < 2 ^ kb) {s ex f : ℕ}
    (h : output natOps "peak" w ew kb q x cb J' off (regIn (runPeak w c ew J l (Acc.zero, 0)).1 fun m => if m = "rk" then (runPeak w c ew J l (Acc.zero, 0)).2 else l.length * (n + 2)) = [s, ex, f, 0]) :
    Correct q x (sg - w - b) (l.map fun t => ∑ i, val b (t i)).sum s ex f := by
  have pl := peak_loss z b l (k := 0) (j := 0) (pk := 0) (good_zero w ew E b) (by positivity) (by simpa using hl) ht (by simp [Acc.zero, Acc.num, val])
  rw [zero_add, zero_add] at pl
  have pk := runPeak_lt (w := w) (c := c) (ew := ew) (J := J) l (Acc.zero, 0) (by positivity)
  have r1 : (runPeak w c ew J l (Acc.zero, 0)).1 = runUnit w c ew J l Acc.zero := runPeak_fst w c ew J l _
  have g := (run_good z b l (k := 0) (good_zero w ew E b) (by simpa using hl) ht).1
  rw [zero_add, ← r1] at g
  set r := runPeak w c ew J l (Acc.zero, 0) with hr
  have w1 := z.w1
  have w2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  have mm : natOps.shr (w + 1) r.1.m (natOps.lit 32 0) = r.1.m := by
    show r.1.m / 2 ^ (0 % 2 ^ 32) % 2 ^ (w + 1) = r.1.m
    rw [Nat.zero_mod, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by have := g.m; omega)
  have := finish_value zo (s := r.1.s) (m := r.1.m) (e := r.1.e) (err := (errPeak natOps (w + 1) w kb ew (l.length * (n + 2)) r.1.e r.2 r.1.flag).1)
    (big := (errPeak natOps (w + 1) w kb ew (l.length * (n + 2)) r.1.e r.2 r.1.flag).2)
    (by have := g.e; omega) (by simpa using g.m) b (S := (l.map fun t => ∑ i, val b (t i)).sum) (fun hb => by
      by_cases k : r.1.flag = 0
      · have := g.exact k
        rw [zero_add] at this
        simp only [Acc.num] at this; rw [this]; simp; positivity
      · rw [errPeak_ok (by omega) w1 (by have := zo.hW; omega) hwe hK g.e pk k hb]
        have sc : scaleOf r.1 ≤ r.1.e := by unfold scaleOf; split_ifs <;> omega
        have mx : max r.2 (scaleOf r.1) ≤ (max r.2 r.1.e - r.1.e) + r.1.e := by have := le_max_right r.2 r.1.e; have := max_le_max (le_refl r.2) sc; omega
        have m2 : (2:ℝ) ^ (((max r.2 (scaleOf r.1) : ℕ) : ℤ) + b) ≤ 2 ^ (max r.2 r.1.e - r.1.e) * 2 ^ ((r.1.e : ℤ) + b) := by
          rw [← zpow_natCast (2:ℝ) (max r.2 r.1.e - r.1.e), ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        refine pl.trans ?_
        rw [show ((l.length * (n + 2) * 2 ^ (max r.2 r.1.e - r.1.e) : ℕ) : ℝ) = l.length * (n + 2) * 2 ^ (max r.2 r.1.e - r.1.e) by push_cast; ring]
        calc (l.length : ℝ) * ((n + 2) * 2 ^ (((max r.2 (scaleOf r.1) : ℕ) : ℤ) + b)) ≤ l.length * ((n + 2) * (2 ^ (max r.2 r.1.e - r.1.e) * 2 ^ ((r.1.e : ℤ) + b))) := by gcongr
          _ = _ := by ring) (s' := s) (ex := ex) (f := f) (by
      rw [← h]; unfold output; simp only [regIn]; simp [mm])
  convert this using 1; push_cast; ring

theorem errGiven_ok {W w ew bm be e flag : ℕ} (hw1 : 1 ≤ W) (hW : W + 8 < 2 ^ 32) (hew : ew + 1 < 2 ^ 32) (hwe : w + 7 < 2 ^ (ew + 1)) (hwW : w + 7 ≤ W + 7) (h8 : 8 ≤ 2 ^ ew) (hb : bm < 2 ^ 8) (hbe : be < 2 ^ ew)
    (he : e < 2 ^ ew) (f : flag ≠ 0) (h : (errGiven natOps W w ew bm be e flag).2 = 0) : bm * 2 ^ be ≤ (errGiven natOps W w ew bm be e flag).1 * 2 ^ e := by
  have M1 : 2 ^ (ew + 1) = 2 * 2 ^ ew := by rw [pow_succ]; ring
  have M2 : 2 ^ (ew + 2) = 4 * 2 ^ ew := by rw [pow_add]; ring
  have a1 : natOps.add (ew + 2) be (natOps.lit (ew + 2) 8) = be + 8 := by
    show (be + 8 % 2 ^ (ew + 2)) % 2 ^ (ew + 2) = _
    rw [Nat.mod_eq_of_lt (by omega : 8 < 2 ^ (ew + 2))]; exact Nat.mod_eq_of_lt (by omega)
  have l32 : natOps.lit 32 (ew + 1) = ew + 1 := Nat.mod_eq_of_lt hew
  have w2 : 2 ≤ 2 ^ W := by calc 2 = 2 ^ 1 := rfl
                             _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hw1
  have o1 : ∀ u v : ℕ, or1 natOps u v = 0 → u = 0 ∧ v % 2 = 0 := fun u v k => by
    by_cases c : u = 0
    · simp [or1, natOps, c] at k ⊢; omega
    · simp [or1, natOps, c] at k
  unfold errGiven at h ⊢
  simp only [a1, l32] at h ⊢
  by_cases c : e ≤ be + 8
  · have sv : natOps.sub (ew + 2) (be + 8) e = be + 8 - e := by
      show (be + 8 + (2 ^ (ew + 2) - e % 2 ^ (ew + 2))) % 2 ^ (ew + 2) = _
      rw [Nat.mod_eq_of_lt (by omega : e < 2 ^ (ew + 2)), show be + 8 + (2 ^ (ew + 2) - e) = (be + 8 - e) + 2 ^ (ew + 2) by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have ng : natOps.shr 1 (be + 8 - e) (ew + 1) = 0 := by
      show (be + 8 - e) / 2 ^ (ew + 1) % 2 ^ 1 = 0
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [sv, ng] at h ⊢
    set d := be + 8 - e with dd
    have m0 : ∀ (k u v : ℕ), natOps.mux k 0 u v = v % 2 ^ k := fun k u v => rfl
    have mf : ∀ (k u v : ℕ), natOps.mux k flag u v = u % 2 ^ k := fun k u v => by show (if flag = 0 then v else u) % 2 ^ k = _; rw [if_neg f]
    simp only [m0, mf] at h ⊢
    have h' := h
    rw [pow_one] at h'
    have o2 : ∀ u v : ℕ, or1 natOps u v % 2 = 0 → u = 0 ∧ v % 2 = 0 := fun u v k => by
      by_cases c : u = 0
      · simp [or1, natOps, c] at k ⊢; omega
      · simp [or1, natOps, c] at k
    obtain ⟨p1, p2⟩ := o2 _ _ h'
    obtain ⟨p3, p4⟩ := o1 _ _ p1
    have fd : d ≤ w + 7 := by
      by_contra q
      have : natOps.lt (natOps.lit (ew + 2) (w + 7)) d = 1 := by
        show (if (w + 7) % 2 ^ (ew + 2) < d then 1 else 0) = 1
        rw [Nat.mod_eq_of_lt (by omega)]; exact if_pos (by omega)
      rw [this] at p3; norm_num at p3
    have x1 : bm * 2 ^ d < 2 ^ (W + 16) := by
      calc bm * 2 ^ d < 2 ^ 8 * 2 ^ d := Nat.mul_lt_mul_of_pos_right hb (by positivity)
        _ = 2 ^ (8 + d) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (W + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have xv : natOps.shl (W + 16) bm d = bm * 2 ^ d := Nat.mod_eq_of_lt x1
    rw [xv] at p2 p4 ⊢
    set X := bm * 2 ^ d with hX
    have x2 : X < 2 ^ (W + 8) := by
      by_contra q
      have q0 : X / 2 ^ (W + 8) ≠ 0 := by rw [Ne, Nat.div_eq_zero_iff]; exact fun g => g.elim (by positivity) q
      have q1 : X / 2 ^ (W + 8) < 2 ^ 8 := by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 8 + (W + 8) = W + 16 by ring]; exact x1
      have : natOps.shr 8 X (natOps.lit 32 (W + 8)) = X / 2 ^ (W + 8) := by
        show X / 2 ^ ((W + 8) % 2 ^ 32) % 2 ^ 8 = _
        rw [Nat.mod_eq_of_lt hW]; exact Nat.mod_eq_of_lt q1
      rw [this] at p4
      have e0 : natOps.eq (X / 2 ^ (W + 8)) (natOps.lit 8 0) = 0 := by
        rw [show natOps.lit 8 0 = 0 from Nat.zero_mod _]; exact if_neg q0
      rw [e0] at p4; simp [natOps] at p4
    have sr : natOps.shr W X (natOps.lit 32 8) = X / 256 := by
      show X / 2 ^ (8 % 2 ^ 32) % 2 ^ W = _
      norm_num
      apply Nat.mod_eq_of_lt; rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_add] at x2; simpa using x2
    have b1 : X / 256 < 2 ^ W := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_add] at x2; simpa using x2
    have l1 : natOps.lit W 1 = 1 := Nat.mod_eq_of_lt (by omega)
    rw [sr, Nat.mod_eq_of_lt b1, l1] at p2 ⊢
    have ad : natOps.add W (X / 256) 1 = X / 256 + 1 := by
      show (X / 256 + 1) % 2 ^ W = _
      apply Nat.mod_eq_of_lt
      by_contra q
      have q1 : X / 256 + 1 = 2 ^ W := by omega
      have : natOps.eq (natOps.add W (X / 256) 1) (natOps.lit W 0) = 1 := by
        show (if (X / 256 + 1) % 2 ^ W = 0 % 2 ^ W then 1 else 0) = 1
        rw [q1, Nat.mod_self, Nat.zero_mod]; rfl
      rw [this] at p2; norm_num at p2
    have ad2 : (X / 256 + 1) % 2 ^ W = X / 256 + 1 := ad
    rw [ad, ad2]
    have e1 : X * 2 ^ e = bm * 2 ^ be * 256 := by
      rw [hX, mul_assoc, ← pow_add, show d + e = be + 8 by omega, pow_add]; ring
    have e2 : X ≤ (X / 256 + 1) * 256 := by omega
    have e3 := Nat.mul_le_mul_right (2 ^ e) e2
    rw [e1, show (X / 256 + 1) * 256 * 2 ^ e = (X / 256 + 1) * 2 ^ e * 256 by ring] at e3
    exact Nat.le_of_mul_le_mul_right e3 (by norm_num)
  · have sv : natOps.sub (ew + 2) (be + 8) e = be + 8 + (2 ^ (ew + 2) - e) := by
      show (be + 8 + (2 ^ (ew + 2) - e % 2 ^ (ew + 2))) % 2 ^ (ew + 2) = _
      rw [Nat.mod_eq_of_lt (by omega : e < 2 ^ (ew + 2))]; exact Nat.mod_eq_of_lt (by omega)
    have ng : natOps.shr 1 (be + 8 + (2 ^ (ew + 2) - e)) (ew + 1) = 1 := by
      show (be + 8 + (2 ^ (ew + 2) - e)) / 2 ^ (ew + 1) % 2 ^ 1 = 1
      rw [show (be + 8 + (2 ^ (ew + 2) - e)) / 2 ^ (ew + 1) = 1 by rw [Nat.div_eq_iff (by positivity)]; omega]
      norm_num
    rw [sv, ng]
    have l1 : natOps.lit W 1 = 1 := Nat.mod_eq_of_lt (by omega)
    have mv : ∀ u : ℕ, natOps.mux W flag (natOps.add W (natOps.mux W 1 (natOps.lit W 0) u) (natOps.lit W 1)) (natOps.lit W 0) = 1 := fun u => by
      rw [l1]
      show (if flag = 0 then _ else ((0 % 2 ^ W) % 2 ^ W + 1) % 2 ^ W) % 2 ^ W = 1
      rw [if_neg f, Nat.zero_mod, Nat.zero_mod, zero_add, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [mv, one_mul]
    calc bm * 2 ^ be ≤ 2 ^ 8 * 2 ^ be := Nat.mul_le_mul_right _ hb.le
      _ = 2 ^ (8 + be) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The unit of version 1.0 (one flag): the printed answer.** Software gives the bound `bm * 2^be` (in units of `2^b`), at least the bound of `unit_never_wrong` for a safe `H`. -/
theorem output_flag {w c ew J n E L kb q x cb J' off bm be : ℕ} {sg : ℤ} (z : Sizes w c ew J n E L) (zo : SizesOut (w + 1) cb J' q x ew off (2 ^ ew - 1) sg) (b : ℤ)
    (hwe : w + 7 < 2 ^ (ew + 1)) (h8 : 8 ≤ 2 ^ ew) (hW : w + 9 < 2 ^ 32) (hbm : bm < 2 ^ 8) (hbe : be < 2 ^ ew)
    (l : List (Fin n → Num ℕ)) (hl : l.length * n ≤ 2 ^ L) (ht : ∀ t ∈ l, ∀ i, (t i).m < 2 ^ w ∧ (t i).e ≤ E) {G H : ℝ} (hG : 0 ≤ G) (H0 : 0 ≤ H)
    (hH : G + l.length * stepErr w n H ≤ H) (hn : ∀ t ∈ l, ∀ i, (t i).m = 0 ∨ (t i).e = 0 ∨ (2:ℝ) ^ (((t i).e : ℤ) + b) * 2 ^ w ≤ 4 * H)
    (hp : ∀ m ≤ l.length, |((l.take m).map fun t => ∑ i, val b (t i)).sum| ≤ G) (hB : l.length * stepErr w n H ≤ bm * 2 ^ ((be : ℤ) + b)) {s ex f : ℕ}
    (h : output natOps "flag" w ew kb q x cb J' off (regIn (runUnit w c ew J l Acc.zero) fun m => if m = "bm" then bm else be) = [s, ex, f, 0]) :
    Correct q x (sg - w - b) (l.map fun t => ∑ i, val b (t i)).sum s ex f := by
  have ls := run_loss z b H0 l.length hH l (j := 0) (good_zero w ew E b) (by simpa using hl) (by simp) (by simpa using hG)
      (by simp [Acc.zero, Acc.num, val]) ht hn (by simpa using hp)
  rw [zero_add] at ls
  have g := (run_good z b l (k := 0) (good_zero w ew E b) (by simpa using hl) ht).1
  rw [zero_add] at g
  set r := runUnit w c ew J l Acc.zero with hr
  have w2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  have mm : natOps.shr (w + 1) r.m (natOps.lit 32 0) = r.m := by
    show r.m / 2 ^ (0 % 2 ^ 32) % 2 ^ (w + 1) = r.m
    rw [Nat.zero_mod, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by have := g.m; omega)
  have := finish_value zo (s := r.s) (m := r.m) (e := r.e) (err := (errGiven natOps (w + 1) w ew bm be r.e r.flag).1) (big := (errGiven natOps (w + 1) w ew bm be r.e r.flag).2)
    (by have := g.e; omega) (by simpa using g.m) b (S := (l.map fun t => ∑ i, val b (t i)).sum) (fun hb => by
      by_cases k : r.flag = 0
      · have := g.exact k
        rw [zero_add] at this
        simp only [Acc.num] at this; rw [this]; simp; positivity
      · have q := errGiven_ok (W := w + 1) (by omega) (by omega) zo.hew hwe (by omega) h8 hbm hbe g.e k hb
        have q' : (bm : ℝ) * 2 ^ be ≤ (errGiven natOps (w + 1) w ew bm be r.e r.flag).1 * 2 ^ r.e := by exact_mod_cast q
        refine (ls.trans hB).trans ?_
        rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right q' (by positivity)) (s' := s) (ex := ex) (f := f) (by
      rw [← h]; unfold output; simp only [regIn]; simp [mm])
  convert this using 1; push_cast; ring

/-- bf16 out of windows 30 to 40: 8 significant bits, 8 exponent bits, 10-bit register exponent. -/
theorem bf16_out {w : ℕ} (h1 : 30 ≤ w) (h2 : w ≤ 40) : SizesOut (w + 1) 6 5 8 8 10 3971 1023 (-125) := by
  constructor <;> first | omega | norm_num

end KC.Hw

#print axioms KC.Hw.output_up
#print axioms KC.Hw.output_peak

#print axioms KC.Hw.output_flag
#print axioms KC.Hw.bf16_out
