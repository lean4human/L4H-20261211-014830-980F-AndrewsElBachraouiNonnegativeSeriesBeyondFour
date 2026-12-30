import GaussAt
import ResonantBounds
import GaussianMainTerm

namespace TwoColorWindow

open Complex

theorem firstRow_lower {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) (htu : t ≤ (101/100:ℝ)*θ^2) :
    let z : ℂ := -exp (-((t:ℂ)-(θ:ℂ)*I))
    1/(100*t) ≤ ‖seriesAt z (row 0)‖ := by
  let w : ℂ := (t:ℂ)-(θ:ℂ)*I
  let z := -exp (-w)
  change 1/(100*t) ≤ ‖seriesAt z (row 0)‖
  obtain ⟨hw,hsize,hl,hu,hden⟩ := resonantBounds hθ hθu htl htu
  change 0 < w.re at hw
  change ‖w‖^2 ≤ _ at hsize
  change _ ≤ (1/w).re at hl
  change (1/w).re ≤ _ at hu
  change ‖1-z^2‖ ≤ 4*‖w‖ at hden
  have ht : 0 < t := (by positivity : 0 < (99/100:ℝ)*θ^2).trans_le htl
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_neg, norm_exp, neg_re]
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hw)
  have hp := psi_norm_sq_lower hw hl hu
  let ψ := ∑' n : ℕ, z^(tri n)
  change (3/64:ℝ) ≤ ‖w‖*‖ψ‖^2 at hp
  have hd : 1-z^2 ≠ 0 := by
    intro h
    have hn := congrArg (fun k : ℂ => ‖k‖) (sub_eq_zero.mp h)
    rw [norm_one, norm_pow] at hn
    have hlt := pow_lt_one₀ (norm_nonneg z) hz (by decide : (2:ℕ) ≠ 0)
    linarith
  rw [seriesAt_row_zero hz, norm_div, norm_pow]
  change 1/(100*t) ≤ ‖ψ‖^2/‖1-z^2‖
  apply (div_le_div_iff₀ (by positivity : 0 < 100*t) (norm_pos_iff.mpr hd)).2
  rw [one_mul]
  have hw₀ : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h] at hw)
  apply (mul_le_mul_iff_of_pos_left hw₀).1
  · calc
      _ ≤ ‖w‖*(4*‖w‖) := mul_le_mul_of_nonneg_left hden hw₀.le
      _ = 4*‖w‖^2 := by ring
      _ ≤ (100*t)*(3/64) := by linarith only [hsize, ht]
      _ ≤ _ := by
        rw [show ‖w‖*(‖ψ‖^2*(100*t)) = (100*t)*(‖w‖*‖ψ‖^2) by ring]
        exact mul_le_mul_of_nonneg_left hp (by positivity)


end TwoColorWindow
