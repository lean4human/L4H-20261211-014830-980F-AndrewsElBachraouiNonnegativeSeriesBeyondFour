import RatioAt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

namespace TwoColorWindow

open Complex

theorem norm_sinh_add_I_sq (x y : ℝ) :
    ‖sinh ((x:ℂ)+(y:ℂ)*I)‖^2 = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
  rw [Complex.sq_norm, sinh_add, cosh_mul_I, sinh_mul_I, ← ofReal_sinh,
    ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin, normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
  have hcos := Real.sin_sq_add_cos_sq y
  have hcosh := Real.cosh_sq_sub_sinh_sq x
  calc
    _ = Real.sinh x ^ 2 * (Real.sin y ^ 2 + Real.cos y ^ 2) +
      (Real.cosh x ^ 2 - Real.sinh x ^ 2) * Real.sin y ^ 2 := by ring
    _ = _ := by rw [hcos, hcosh, mul_one, one_mul]

theorem norm_cosh_add_I_sq (x y : ℝ) :
    ‖cosh ((x:ℂ)+(y:ℂ)*I)‖^2 = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
  rw [Complex.sq_norm, cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_sinh,
    ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin, normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
  have hcos := Real.sin_sq_add_cos_sq y
  have hcosh := Real.cosh_sq_sub_sinh_sq x
  calc
    _ = Real.sinh x ^ 2 * (Real.sin y ^ 2 + Real.cos y ^ 2) +
      (Real.cosh x ^ 2 - Real.sinh x ^ 2) * Real.cos y ^ 2 := by ring
    _ = _ := by rw [hcos, hcosh, mul_one, one_mul]

theorem sinh_norm_lower (x y : ℝ) :
    max |Real.sin y| (Real.sinh x) ≤ ‖sinh ((x:ℂ)+(y:ℂ)*I)‖ := by
  apply max_le
  · apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [norm_sinh_add_I_sq, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · by_cases h : 0 ≤ Real.sinh x
    · apply (sq_le_sq₀ h (norm_nonneg _)).mp
      rw [norm_sinh_add_I_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · exact (le_of_not_ge h).trans (norm_nonneg _)

theorem cosh_norm_upper (x y : ℝ) :
    ‖cosh ((x:ℂ)+(y:ℂ)*I)‖ ≤ Real.cosh x := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp
  rw [norm_cosh_add_I_sq, Real.cosh_sq]
  exact add_le_add_right (Real.cos_sq_le_one y) _


end TwoColorWindow
