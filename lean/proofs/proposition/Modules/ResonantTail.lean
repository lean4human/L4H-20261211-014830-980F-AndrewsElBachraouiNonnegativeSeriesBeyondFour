import AngularTail
import ResonantRatio

namespace TwoColorWindow

open Finset Complex
open scoped Real

noncomputable def resonantStart (θ : ℝ) : ℕ := ⌊(3/10:ℝ)/θ⌋₊

theorem resonantStart_bounds {θ : ℝ} (hθ : 0 < θ) :
    (resonantStart θ:ℝ)*θ ≤ 3/10 ∧
      (3/10:ℝ) < ((resonantStart θ+1:ℕ):ℝ)*θ := by
  refine ⟨?_,?_⟩
  · exact (le_div_iff₀ hθ).1 (Nat.floor_le (by positivity))
  · apply (div_lt_iff₀ hθ).1
    push_cast
    exact Nat.lt_floor_add_one _

private theorem tail_start {θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (d : ℕ) (hd : 1 ≤ d) (hdu : d ≤ 2) :
    (3/10:ℝ) ≤ ((resonantStart θ+d:ℕ):ℝ)*θ ∧
      resonantStart θ+d ≤ angularCut θ 0 := by
  have hJ := resonantStart_bounds hθ
  have h₁ : ((resonantStart θ+1:ℕ):ℝ) ≤ ((resonantStart θ+d:ℕ):ℝ) := by
    exact_mod_cast (Nat.add_le_add_left hd (resonantStart θ))
  have h₂ : ((resonantStart θ+d:ℕ):ℝ) ≤ (resonantStart θ:ℝ)+2 := by
    exact_mod_cast (Nat.add_le_add_left hdu (resonantStart θ))
  refine ⟨hJ.2.le.trans (mul_le_mul_of_nonneg_right h₁ hθ.le), ?_⟩
  have hx : ((resonantStart θ+d:ℕ):ℝ)*θ ≤ π/6 := by
    have h := mul_le_mul_of_nonneg_right h₂ hθ.le
    nlinarith only [h,hJ.1,hθu,Real.pi_gt_d2]
  unfold angularCut
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact_mod_cast ((le_div_iff₀ hθ).mpr hx : (resonantStart θ+d:ℕ) ≤ (π/6)/θ).trans
    (Nat.le_ceil ((π/6)/θ))

theorem resonantTail_norm {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hr : θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ (2:ℝ)/m) (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    let J := resonantStart θ
    let T := ratioProduct m z
    Summable (fun s : ℕ => ‖T (J+s)‖) ∧
      (∑' s : ℕ, ‖T (J+s)‖) ≤ (20/θ)*‖T J‖ := by
  let t := (2:ℝ)/m
  let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
  let J := resonantStart θ
  let T := ratioProduct m z
  let C := ⌈1/t⌉₊
  let N := C-J
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < t := div_pos (by norm_num) hmR
  have hJC : J ≤ C := by
    have hJθ : (J:ℝ)*θ ≤ 3/10 := (resonantStart_bounds hθ).1
    have hjt : (J:ℝ)*t ≤ 1 := by
      calc
        _ ≤ (J:ℝ)*((101/100:ℝ)*θ^2) := mul_le_mul_of_nonneg_left htu (by positivity)
        _ = ((J:ℝ)*θ)*((101/100:ℝ)*θ) := by ring
        _ ≤ (3/10:ℝ)*((101/100:ℝ)*θ) :=
          mul_le_mul_of_nonneg_right hJθ (by positivity)
        _ ≤ 1 := by nlinarith only [hθu]
    have hJ' : (J:ℝ) ≤ (C:ℝ) :=
      ((le_div_iff₀ ht).mpr hjt).trans (Nat.le_ceil ((1:ℝ)/t))
    exact_mod_cast hJ'
  have hCN : J+N = C := by dsimp [N]; omega
  have early (i : ℕ) (hi : i < J+N) :
      ‖ratio m z i‖ ≤ angularFactor t θ (i+1)*angularFactor t θ (i+2) := by
    rw [hCN] at hi
    have ht' : (i:ℝ)*t ≤ 1 := ((lt_div_iff₀ ht).mp (Nat.lt_ceil.mp hi)).le
    exact resonantRatio_angular hm hr i ht'
  have late (i : ℕ) (hi : J+N ≤ i) : ‖ratio m z i‖ ≤ (1/25:ℝ) := by
    rw [hCN] at hi
    have ht' : 1 ≤ (i:ℝ)*t := (div_le_iff₀ ht).mp (Nat.ceil_le.mp hi)
    exact (resonantRatio_late hm hr i ht').le
  let P (s : ℕ) := ∏ i ∈ Ico J (J+s), ‖ratio m z i‖
  have hP := angularTailProducts hθ hθu htl J N
    (fun i => norm_nonneg (ratio m z i)) (tail_start hθ hθu) early late
  have hT (s : ℕ) : ‖T (J+s)‖ = ‖T J‖ * P s := by
    simp only [T, ratioProduct, ← Nat.Ico_zero_eq_range]
    rw [← prod_Ico_consecutive _ (Nat.zero_le J) (Nat.le_add_right J s), norm_mul, norm_prod,
      norm_prod]
  change Summable (fun s : ℕ => ‖T (J+s)‖) ∧
      (∑' s : ℕ, ‖T (J+s)‖) ≤ (20/θ)*‖T J‖
  simp_rw [hT, tsum_mul_left]
  exact ⟨hP.1.mul_left _, by
    rw [mul_comm (20/θ)]
    exact mul_le_mul_of_nonneg_left hP.2 (norm_nonneg _)⟩


end TwoColorWindow
