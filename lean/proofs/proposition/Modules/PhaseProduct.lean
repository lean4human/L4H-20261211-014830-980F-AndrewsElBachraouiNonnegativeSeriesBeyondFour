import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

namespace TwoColorWindow

open Finset Complex

private theorem cos_lower_short_arc {x : ℝ} (hx : |x| ≤ 1338/1000) :
    1/5 ≤ Real.cos x := by
  let y : ℝ := x/2
  have hy : |y| ≤ 669/1000 := by
    change |x/2| ≤ _
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hy2 := (sq_le_sq₀ (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 669/1000)).2 hy
  rw [sq_abs] at hy2
  have hc : (31/40:ℝ) ≤ Real.cos y :=
    (by linarith only [hy2] : (31/40:ℝ) ≤ 1-y^2/2).trans Real.one_sub_sq_div_two_le_cos
  have hc2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 31/40) (by linarith only [hc])).2 hc
  have he : x = 2*y := by dsimp [y]; ring
  rw [he, Real.cos_two_mul]
  linarith only [hc2]

theorem phaseProduct_lower (j : ℕ) (Q : ℕ → ℂ) (α : ℕ → ℝ) (step : ℝ)
    (harg : ∀ i < j, Q i = (‖Q i‖:ℂ)*exp ((α i:ℂ)*I))
    (hsmall : ∀ i < j, |α i| ≤ step) (hbudget : (j:ℝ)*step ≤ 1338/1000) :
    (1/5:ℝ)*‖∏ i ∈ range j, Q i‖ ≤ (∏ i ∈ range j, Q i).re := by
  let total := ∑ i ∈ range j, α i
  have ht : |total| ≤ 1338/1000 := by
    calc
      _ ≤ ∑ i ∈ range j, |α i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range j, step := sum_le_sum fun i hi => hsmall i (mem_range.mp hi)
      _ = (j:ℝ)*step := by simp
      _ ≤ _ := hbudget
  have hprod : (∏ i ∈ range j, Q i) =
      ((∏ i ∈ range j, ‖Q i‖:ℝ):ℂ)*exp ((total:ℂ)*I) := by
    unfold total
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    exact harg i (mem_range.mp hi)
  have hre : (∏ i ∈ range j, Q i).re =
      (∏ i ∈ range j, ‖Q i‖)*Real.cos total := by
    rw [hprod, re_ofReal_mul, exp_mul_I, add_re, ← Complex.ofReal_cos, ofReal_re,
      ← Complex.ofReal_sin, mul_I_re, ofReal_im, neg_zero, add_zero]
  have ht' : ‖∏ i ∈ range j, Q i‖ = ∏ i ∈ range j, ‖Q i‖ := norm_prod _ _
  have hn := mul_le_mul_of_nonneg_right (cos_lower_short_arc ht) (norm_nonneg (∏ i ∈ range j, Q i))
  rw [hre, ← ht', mul_comm _ (Real.cos total)]
  exact hn


end TwoColorWindow
