import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

namespace TwoColorWindow

open Complex

theorem resonantBounds {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) (htu : t ≤ (101/100:ℝ)*θ^2) :
    let w : ℂ := (t:ℂ)-(θ:ℂ)*I
    0 < w.re ∧ ‖w‖ ^ 2 ≤ (102/100:ℝ)*t ∧
      (1/2:ℝ) ≤ (1/w).re ∧ (1/w).re ≤ (101/100:ℝ) ∧
      ‖1-(-exp (-w))^2‖ ≤ 4*‖w‖ := by
  let w : ℂ := (t:ℂ)-(θ:ℂ)*I
  change 0 < w.re ∧ ‖w‖^2 ≤ _ ∧ _ ≤ (1/w).re ∧ (1/w).re ≤ _ ∧ _
  have hwre : w.re = t := by simp [w]
  have hwi : w.im = -θ := by simp [w]
  have ht : 0 < t := (by positivity : 0 < (99/100:ℝ)*θ^2).trans_le htl
  have hs : ‖w‖^2 = t^2+θ^2 := by
    rw [Complex.sq_norm, normSq_apply, hwre, hwi, neg_mul_neg]
    ring
  have hs₀ : 0 < t^2+θ^2 := by positivity
  have ht_small : t ≤ 1/10000 := by
    have h := (sq_le_sq₀ hθ.le (by norm_num : (0:ℝ) ≤ 1/700)).2 hθu
    nlinarith only [htu, h]
  have hts : t^2 ≤ t/10000 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht_small ht.le]
  have hsize : t^2+θ^2 ≤ (102/100:ℝ)*t := by linarith only [htl, hts, ht]
  have hi : (1/w).re = t/(t^2+θ^2) := by
    rw [one_div, inv_re, ← Complex.sq_norm, hwre, hs]
  refine ⟨hwre.symm ▸ ht, hs.trans_le hsize, ?_, ?_, ?_⟩
  · rw [hi]
    exact (le_div_iff₀ hs₀).2 (by linarith only [hsize, ht])
  · rw [hi]
    exact (div_le_iff₀ hs₀).2 (by linarith only [htu, sq_nonneg t])
  · have hw_small : ‖w‖ ≤ 1/2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      rw [hs]
      linarith only [hsize, ht_small]
    have hnorm : ‖-(2:ℂ)*w‖ = 2*‖w‖ := by
      rw [Complex.norm_mul, norm_neg, show ‖(2:ℂ)‖ = 2 by norm_num]
    have he : ‖-(2:ℂ)*w‖ ≤ 1 := by rw [hnorm]; linarith
    rw [neg_sq, ← exp_nat_mul, norm_sub_rev]
    change ‖exp ((2:ℂ)*(-w))-1‖ ≤ 4*‖w‖
    rw [show (2:ℂ)*(-w) = -(2:ℂ)*w by ring]
    exact (norm_exp_sub_one_le he).trans_eq (by rw [hnorm]; ring)


end TwoColorWindow
