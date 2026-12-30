import PrimalGaussian
import GaussianDominance
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TwoColorWindow

open Complex
open scoped Real

private theorem exp_thirteen_tenths : Real.exp (13/10) < 4 := by
  rw [show (13/10:ℝ)=1+3/10 by norm_num, Real.exp_add]
  have h1 : Real.exp 1 ≤ 11/4 := by linarith only [Real.exp_one_lt_d9]
  have h2 : Real.exp (3/10) ≤ 10/7 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num : (3/10:ℝ) < 1) using 1
    norm_num
  apply lt_of_le_of_lt (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num))
  norm_num

private theorem dualGaussian_zero_lower {w : ℂ} (hw : (1/w).re ≤ 101/100) :
    1/4 ≤ ‖dualGaussian w 0‖ := by
  have hπsq : (π:ℝ)^2 ≤ 10 := by
    have h := (sq_le_sq₀ Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 63/20)).2
      (show π ≤ (63/20:ℝ) by linarith only [Real.pi_lt_d2])
    exact h.trans (by norm_num)
  have hc : (2*π^2)*(1/w).re ≤ 2*10*(101/100) := by
    calc
      _ ≤ (2*π^2)*(101/100) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ _ := by linarith only [hπsq]
  have he : (1/4:ℝ) ≤ Real.exp (-(13/10)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) exp_thirteen_tenths.le
  rw [dualGaussian_norm, Int.cast_zero]
  apply he.trans (Real.exp_le_exp.2 ?_)
  nlinarith only [hc]

theorem psi_norm_sq_lower {w : ℂ} (hw : 0 < w.re)
    (hl : (1/2:ℝ) ≤ (1/w).re) (hu : (1/w).re ≤ 101/100) :
    (3/64:ℝ) ≤ ‖w‖ * ‖∑' n : ℕ, (-exp (-w))^((n+1).choose 2)‖^2 := by
  let ψ := ∑' n : ℕ, (-exp (-w))^((n+1).choose 2)
  let D := ∑' n : ℤ, dualGaussian w n
  let a := w/(2*(π:ℂ))
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hπ0 : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha0 : a ≠ 0 := div_ne_zero hw0 (mul_ne_zero (by norm_num) hπ0)
  have hp0 : a^(1/2:ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (1/2:ℂ) ≠ 0)).2 ha0
  have he : (((√2:ℝ):ℂ)*exp (-w/8)*ψ)*a^(1/2:ℂ) = D := by
    have h := (halfGaussian_eq_tri_sum hw).symm.trans (halfGaussian_transform hw)
    change ((√2:ℝ):ℂ)*exp (-w/8)*ψ = 1/a^(1/2:ℂ)*D at h
    rw [h]
    field_simp
  have hs : ‖a^(1/2:ℂ)‖^2=‖a‖ := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num, norm_cpow_real,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
  have hnorma : ‖a‖ = ‖w‖/(2*π) := by
    dsimp [a]
    rw [Complex.norm_div, Complex.norm_mul]
    simp [abs_of_nonneg Real.pi_pos.le]
  have hθ : ‖exp (-w/8)‖ ≤ 1 := by
    rw [norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.2
    change (-w*(8:ℂ)⁻¹).re ≤ 0
    rw [mul_comm]
    norm_num [show ((8:ℂ)⁻¹) = ((1/8:ℝ):ℂ) by norm_num, re_ofReal_mul]
    linarith
  have hD : (1/8:ℝ) ≤ ‖D‖ := by
    calc
      _ ≤ ‖dualGaussian w 0‖/2 := by linarith only [dualGaussian_zero_lower hu]
      _ ≤ _ := dualGaussian_lower hl
  have hD2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/8) (norm_nonneg D)).2 hD
  have hnorm := congrArg (fun z : ℂ => ‖z‖^2) he
  simp only [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow] at hnorm
  rw [hs, hnorma, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hnorm
  have hP : ‖D‖^2 ≤ 2 * ‖ψ‖^2 * (‖w‖/(2*π)) := by
    rw [← hnorm]
    have hle := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).2 hθ
    have hx : 2 * ‖exp (-w/8)‖^2 ≤ 2 := by nlinarith only [hle]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
      (by positivity)
  have h := (hD2.trans hP)
  have h' : (1/64:ℝ) ≤ (‖w‖*‖ψ‖^2)/π := by
    convert h using 1 <;> ring
  have h'' := (le_div_iff₀ Real.pi_pos).1 h'
  exact (by linarith only [Real.pi_gt_three] : (3/64:ℝ) ≤ (1/64)*π).trans h''


end TwoColorWindow
