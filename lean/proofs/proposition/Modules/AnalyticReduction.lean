import AnalyticParameters
import FirstRowBound
import RealRows

namespace TwoColorWindow

open Complex
open scoped Real

theorem largeCheck_of_ratio_lower
    (hT : ∀ (m : ℕ) (θ : ℝ), 1000000 ≤ m →
      (∃ k : ℕ, θ=(2*k+1:ℝ)*π/(2*m)) → 0 < θ → θ ≤ 1/700 →
      (99/100:ℝ)*θ^2 ≤ (2:ℝ)/m → (2:ℝ)/m ≤ (101/100:ℝ)*θ^2 →
      let z := -exp (-(((2:ℝ)/m:ℝ):ℂ)+(θ:ℂ)*I)
      (1/10:ℝ)*4^⌊1/(20*θ)⌋₊ ≤ ‖∑' j, ratioProduct m z j‖)
    (m : ℕ) (hm : 1000000 ≤ m) :
    ∃ z : ℂ, (Summable fun n : ℕ => (fastComputed m n : ℝ)*‖z‖^n) ∧
      (∑' n : ℕ, (fastComputed m n : ℝ)*‖z‖^n) <
        ‖∑' n : ℕ, (fastComputed m n : ℂ)*z^n‖ := by
  have hm0 : 0 < m := by omega
  obtain ⟨k,θ,hθ,hθ0,hθu,htl,htu⟩ := resonantAngle m hm
  let t := (2:ℝ)/m
  let z := -exp (-(t:ℂ)+(θ:ℂ)*I)
  have hr : ‖z‖ = Real.exp (-t) := (complexResonance m k hm0 θ hθ).1
  have ht : 0 < t := by unfold t; positivity
  have hz : ‖z‖ < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (neg_neg_of_pos ht)
  have hz0 : z ≠ 0 := neg_ne_zero.2 (exp_ne_zero _)
  have hml : (1000000:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmR : 0 < (m:ℝ) := by positivity
  have htS : t ≤ 1/1000 := (div_le_iff₀ hmR).2 (by linarith)
  have htMul : (2*(m:ℝ))*t = 4 := by dsimp [t]; field_simp; norm_num
  have hreal : (rowSum m (‖z‖:ℂ)).re ≤ 4/t^2 := by
    rw [hr]
    exact resonantRealBound hm0 ht htS htMul
  have hzRewrite : z = -exp (-((t:ℂ)-(θ:ℂ)*I)) := by dsimp [z]; congr 2; ring
  have h0 : 1/(100*t) ≤ ‖seriesAt z (row 0)‖ := by
    rw [hzRewrite]
    exact firstRow_lower hθ0 hθu htl htu
  have hratio := hT m θ hm ⟨k,hθ⟩ hθ0 hθu htl htu
  have hcompare := rowComparison_of_bounds hz ht hθ0 hθu htl hreal h0 hratio
  exact ⟨z, analyticCheck_of_comparison hm0 hz (absAt_row_zero hz) hz0 hcompare⟩

end TwoColorWindow
