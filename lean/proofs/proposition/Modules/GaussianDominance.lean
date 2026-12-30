import GaussianPoisson
import Mathlib.Analysis.Real.Pi.Bounds

namespace TwoColorWindow

open Complex
open scoped Real

theorem dualGaussian_norm (w : ℂ) (n : ℤ) :
    ‖dualGaussian w n‖ =
      Real.exp (- (2*π^2*(1/w).re) * ((n:ℝ)-1/4)^2) := by
  rw [dualGaussian, norm_mul, norm_exp, norm_exp]
  have hphase : (((n:ℂ)*(π:ℂ)*I)).re = 0 := by simp
  have hrewrite : -2*(π:ℂ)^2/w*((n:ℂ)-1/4)^2 =
      ((-(2*π^2)*((n:ℝ)-1/4)^2:ℝ):ℂ)*(1/w) := by push_cast; ring
  rw [hphase, Real.exp_zero, one_mul, hrewrite, re_ofReal_mul]
  congr 1
  ring

private theorem quadraticGap (n : ℤ) :
    1/16 + (n.natAbs:ℝ)/2 ≤ ((n:ℝ)-1/4)^2 := by
  have habs : (n.natAbs:ℝ) = |(n:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  by_cases hn : 0 ≤ n
  · have hr : 0 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg hr]
    by_cases hz : n=0
    · simp [hz]; norm_num
    · have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith only [mul_nonneg hr (sub_nonneg.2 h1)]
  · have hr : (n:ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    rw [abs_of_nonpos hr]
    nlinarith only [sq_nonneg (n:ℝ)]

private theorem geometric_dual_bound {w : ℂ} (hw : (1/2:ℝ) ≤ (1/w).re) (n : ℤ) :
    ‖dualGaussian w n‖ ≤ ‖dualGaussian w 0‖ * (Real.exp (-(9/2)))^n.natAbs := by
  have hπ : 3 < π := Real.pi_gt_three
  have hπ2 : (9:ℝ) ≤ π^2 := by nlinarith only [hπ, sq_nonneg (π-3)]
  let c := 2*π^2*(1/w).re
  have hc : 9 ≤ c := by
    calc
      _ ≤ π^2 := hπ2
      _ = (2*π^2)*(1/2) := by ring
      _ ≤ c := mul_le_mul_of_nonneg_left hw (by positivity)
  rw [dualGaussian_norm, dualGaussian_norm w 0, Int.cast_zero, ← Real.exp_nat_mul,
    ← Real.exp_add]
  apply Real.exp_le_exp.2
  change -c*((n:ℝ)-1/4)^2 ≤ -c*(0-1/4)^2+(n.natAbs:ℝ)*(-(9/2))
  have hm := mul_le_mul_of_nonpos_left (quadraticGap n) (show -c ≤ 0 by linarith)
  have hn := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n.natAbs:ℝ) by positivity)
  nlinarith only [hm, hn]

private theorem geometric_complex_tail (A q : ℝ) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hq₅ : q < 1/5) (f : ℕ → ℂ) (hdom : ∀ n : ℕ, ‖f n‖ ≤ A*q^(n+1)) :
    ‖∑' n, f n‖ ≤ A/4 := by
  have hq₁ : q < 1 := by linarith
  have hgeo := (hasSum_geometric_of_lt_one hq hq₁).mul_left (A*q)
  have htail : HasSum (fun n : ℕ => A*q^(n+1)) (A*q*(1-q)⁻¹) := by
    convert hgeo using 1
    ext n
    rw [pow_succ]
    ring
  have hsn := htail.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  apply (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hdom htail.summable).trans ?_)
  rw [htail.tsum_eq, mul_assoc, ← div_eq_mul_inv]
  have hqdiv : q/(1-q) ≤ 1/4 := (div_le_iff₀ (by linarith)).2 (by linarith)
  exact (mul_le_mul_of_nonneg_left hqdiv hA).trans_eq (by ring)

private theorem dual_ratio_bounds : 0 < Real.exp (-(9/2:ℝ)) ∧ Real.exp (-(9/2:ℝ)) < 1/5 := by
  refine ⟨Real.exp_pos _, ?_⟩
  have he : 5 < Real.exp (9/2) := by linarith only [Real.add_one_le_exp (9/2)]
  rw [Real.exp_neg, inv_eq_one_div]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) he

private theorem dualSummablePos {w : ℂ} (hw : (1/2:ℝ) ≤ (1/w).re) :
    Summable (fun n : ℕ => dualGaussian w (n:ℤ)) := by
  obtain ⟨hq₀,hq₅⟩ := dual_ratio_bounds
  have hq₁ : Real.exp (-(9/2:ℝ)) < 1 := by linarith
  have hs := (summable_geometric_of_lt_one hq₀.le hq₁).mul_left ‖dualGaussian w 0‖
  apply Summable.of_norm
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simpa only [Int.natAbs_natCast] using geometric_dual_bound hw (n:ℤ)

private theorem dualSummableNeg {w : ℂ} (hw : (1/2:ℝ) ≤ (1/w).re) :
    Summable (fun n : ℕ => dualGaussian w (-(n:ℤ))) := by
  obtain ⟨hq₀,hq₅⟩ := dual_ratio_bounds
  have hq₁ : Real.exp (-(9/2:ℝ)) < 1 := by linarith
  have hs := (summable_geometric_of_lt_one hq₀.le hq₁).mul_left ‖dualGaussian w 0‖
  apply Summable.of_norm
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simpa only [Int.natAbs_neg, Int.natAbs_natCast] using geometric_dual_bound hw (-(n:ℤ))

private theorem dualSumSplit {w : ℂ} (hw : (1/2:ℝ) ≤ (1/w).re) :
    (∑' n : ℤ, dualGaussian w n) =
      dualGaussian w 0+(∑' n : ℕ, dualGaussian w ((n:ℤ)+1))+
        ∑' n : ℕ, dualGaussian w (-((n:ℤ)+1)) := by
  have hp := dualSummablePos hw
  have hn := dualSummableNeg hw
  have hnp : Summable (fun n : ℕ => dualGaussian w (-((n:ℤ)+1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff (f := fun n : ℕ => dualGaussian w (-(n:ℤ))) 1).2 hn)
  have hf := summable_int_iff_summable_nat_and_neg.2 ⟨hp,hn⟩
  rw [← tsum_nat_add_neg_add_one hf, hp.tsum_add hnp, hp.tsum_eq_zero_add]
  rfl

private theorem dualTailPos {w : ℂ} (hw : (1/2:ℝ) ≤ (1/w).re) :
    ‖∑' n : ℕ, dualGaussian w ((n:ℤ)+1)‖ ≤ ‖dualGaussian w 0‖/4 := by
  obtain ⟨hq₀,hq₅⟩ := dual_ratio_bounds
  apply geometric_complex_tail _ _ (norm_nonneg _) hq₀.le hq₅
  intro n
  change ‖dualGaussian w ((n+1:ℕ):ℤ)‖ ≤
    ‖dualGaussian w 0‖*Real.exp (-(9/2:ℝ))^(n+1)
  simpa only [Int.natAbs_natCast] using geometric_dual_bound hw ((n+1:ℕ):ℤ)

private theorem dualTailNeg {w : ℂ} (hw : (1/2:ℝ) ≤ (1/w).re) :
    ‖∑' n : ℕ, dualGaussian w (-((n:ℤ)+1))‖ ≤ ‖dualGaussian w 0‖/4 := by
  obtain ⟨hq₀,hq₅⟩ := dual_ratio_bounds
  apply geometric_complex_tail _ _ (norm_nonneg _) hq₀.le hq₅
  intro n
  change ‖dualGaussian w (-((n+1:ℕ):ℤ))‖ ≤
    ‖dualGaussian w 0‖*Real.exp (-(9/2:ℝ))^(n+1)
  simpa only [Int.natAbs_neg,Int.natAbs_natCast] using geometric_dual_bound hw (-((n+1:ℕ):ℤ))

theorem dualGaussian_lower {w : ℂ} (hw : (1/2:ℝ) ≤ (1/w).re) :
    ‖dualGaussian w 0‖/2 ≤ ‖∑' n : ℤ, dualGaussian w n‖ := by
  rw [dualSumSplit hw]
  let P := ∑' n : ℕ, dualGaussian w ((n:ℤ)+1)
  let N := ∑' n : ℕ, dualGaussian w (-((n:ℤ)+1))
  change ‖dualGaussian w 0‖/2 ≤ ‖dualGaussian w 0+P+N‖
  have ht := norm_sub_le (dualGaussian w 0+P+N) N
  have hu := norm_sub_le (dualGaussian w 0+P) P
  rw [add_sub_cancel_right] at ht hu
  have hp : ‖P‖ ≤ ‖dualGaussian w 0‖/4 := dualTailPos hw
  have hn : ‖N‖ ≤ ‖dualGaussian w 0‖/4 := dualTailNeg hw
  linarith only [ht,hu,hp,hn]

end TwoColorWindow
