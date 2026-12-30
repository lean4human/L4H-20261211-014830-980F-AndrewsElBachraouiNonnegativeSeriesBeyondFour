import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp

namespace TwoColorWindow

open scoped Real

noncomputable def angularFactor (t θ : ℝ) (l : ℕ) : ℝ :=
  (213/1000)/max |Real.sin ((l:ℝ)*θ)| (Real.sinh ((l:ℝ)*t))

private theorem abs_sin_translate (x : ℝ) (k : ℕ) :
    |Real.sin x| = |Real.sin (x-(k:ℝ)*π)| := by
  have h := congrArg abs (Real.sin_add_nat_mul_pi (x-(k:ℝ)*π) k)
  simpa only [sub_add_cancel, abs_mul, abs_neg_one_pow, one_mul] using h

theorem angularFactor_between (t θ : ℝ) (l k : ℕ)
    (hL : π/6 ≤ (l:ℝ)*θ-(k:ℝ)*π) (hR : (l:ℝ)*θ-(k:ℝ)*π ≤ 5*π/6) :
    angularFactor t θ l ≤ 426/1000 := by
  let x := (l:ℝ)*θ-(k:ℝ)*π
  have hsin : (1/2:ℝ) ≤ Real.sin x := by
    rcases le_or_gt x (π/2) with hx | hx
    · rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx hL
    · rw [← Real.sin_pi_sub x, ← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith only [hR])
  have hM : (1/2:ℝ) ≤ max |Real.sin ((l:ℝ)*θ)| (Real.sinh ((l:ℝ)*t)) := by
    apply le_max_of_le_left
    exact (hsin.trans (le_abs_self _)).trans_eq (abs_sin_translate _ _).symm
  unfold angularFactor
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM).trans_eq (by norm_num)

theorem angularFactor_near_head {t θ : ℝ} (hθ : 0 < θ)
    (htl : (99/100:ℝ)*θ^2 ≤ t) (l k : ℕ) (hk : 1 ≤ k)
    (hδ : |(l:ℝ)*θ-(k:ℝ)*π| ≤ π/6) :
    angularFactor t θ l ≤ (107/1000)/θ := by
  have hkr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hpi := mul_le_mul_of_nonneg_right hkr Real.pi_pos.le
  have hy : (5/2:ℝ) ≤ (l:ℝ)*θ := by
    linarith only [(abs_le.mp hδ).1,hpi,Real.pi_gt_three]
  have hlt : 2*θ ≤ (l:ℝ)*t := by
    calc
      _ ≤ ((99/100:ℝ)*(l*θ))*θ := by
        have hh := mul_le_mul_of_nonneg_right hy hθ.le
        nlinarith only [hh,hθ]
      _ = (l:ℝ)*((99/100:ℝ)*θ^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htl (Nat.cast_nonneg _)
  have hm : 2*θ ≤ max |Real.sin ((l:ℝ)*θ)| (Real.sinh ((l:ℝ)*t)) :=
    hlt.trans ((Real.self_le_sinh_iff.2 ((by positivity : 0 ≤ 2*θ).trans hlt)).trans
      (le_max_right _ _))
  apply (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < 2*θ) hm).trans
  apply (div_le_div_iff₀ (by positivity : 0 < 2*θ) hθ).2
  linarith

theorem angularFactor_near_distance {t θ : ℝ} (l k : ℕ)
    (hδ : |(l:ℝ)*θ-(k:ℝ)*π| ≤ π/6) (hδ₀ : (l:ℝ)*θ-(k:ℝ)*π ≠ 0) :
    angularFactor t θ l ≤ (34/100)/|(l:ℝ)*θ-(k:ℝ)*π| := by
  let d := |(l:ℝ)*θ-(k:ℝ)*π|
  have hd : 0 < d := abs_pos.2 hδ₀
  have hx : d ≤ π/2 := hδ.trans (by linarith [Real.pi_pos])
  have hsin : (2/π)*d ≤ |Real.sin ((l:ℝ)*θ)| := by
    rw [abs_sin_translate ((l:ℝ)*θ) k]
    exact Real.mul_abs_le_abs_sin hx
  have hlo := hsin.trans (le_max_left _ (Real.sinh ((l:ℝ)*t)))
  apply (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < (2/π)*d) hlo).trans
  apply (div_le_div_iff₀ (by positivity : 0 < (2/π)*d) hd).2
  have hπ : (0:ℝ) < π := Real.pi_pos
  have he : (213/1000:ℝ) ≤ (34/100)*2/π := by
    apply (le_div_iff₀ hπ).2
    linarith only [Real.pi_lt_d2]
  apply (mul_le_mul_of_nonneg_right he hd.le).trans_eq
  ring


end TwoColorWindow
