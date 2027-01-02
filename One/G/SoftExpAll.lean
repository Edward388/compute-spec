import One.G.SoftAll
import One.G.SoftNever

/-! # Softmax with exp meaning `ExpDef`: the printed programs meet `SoftDef`, with no 0xffff hypothesis

`soft_progs` (SoftAll) holds for any meaning `Ex` of exp but needs `w i ≠ 0xffff`.
With `Ex = ExpDef`, `never_ffff` (SoftNever) shows the flag cannot come, so the hypothesis goes.
What stays assumed: the exp values `e` meet `ExpDef` (the printed exp program computing them is
tested, not proved: `ProgIsAlg`). -/

namespace One.G.SM

theorem soft_progs_exp (s : ℕ → BitVec 32) (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 2 ^ 20)
    (y0 : ℕ → BitVec 32) (e : ℕ → BitVec 32) :
    let j := (Moves.argmaxP.answerW 64 32 s y0 n).toNat
    let d := fun i => (W32.wholeSum W32.onC W32.toF32).answerW 64 32 (pairS (s i) (s j)) PM 2
    let thi := progHi.answerW 64 32 e e n
    let tlo := progLo.answerW 64 32 e e n
    let w := fun i => progW.answerW 64 16 (pairS (e i) tlo) (pairS thi (s j)) 2
    (∀ i < n, F32.ExpDef (d i) (e i)) → SoftDef s n w := by
  intro j d thi tlo w hE
  have hj := Moves.argmax_right s y0 n hn (by omega)
  exact soft_exp s n hn hn2 j hj d e (fun i _ => F32.wholeSum_f32 _ _ 2 (by norm_num)) hE (thi ++ tlo)
    (sum_right e e n hn2) w (fun i _ => div_right (pairS (e i) tlo) (pairS thi (s j)))

end One.G.SM
