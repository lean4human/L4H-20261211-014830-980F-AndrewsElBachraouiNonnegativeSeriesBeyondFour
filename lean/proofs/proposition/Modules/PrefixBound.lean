import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

namespace TwoColorWindow

open Finset

theorem alignedPrefix_lower {T : ℕ → ℂ} (hT : Summable fun j => ‖T j‖) {J b : ℕ}
    (hb : b ≤ J) (hg : ∀ j ≤ J, (1/5:ℝ)*‖T j‖ ≤ (T j).re)
    (htail : (∑' j : ℕ, ‖T (j+(J+1))‖) ≤
      (1/10:ℝ)*(∑ j ∈ range (J+1), ‖T j‖)) :
    (1/10:ℝ)*‖T b‖ ≤ ‖∑' j : ℕ, T j‖ := by
  let P : ℝ := ∑ j ∈ range (J+1), ‖T j‖
  have hP : ‖T b‖ ≤ P := Finset.single_le_sum (fun _ _ => norm_nonneg _)
    (mem_range.mpr (Nat.lt_succ_iff.mpr hb))
  have hgood : (1/5:ℝ)*P ≤ (∑ j ∈ range (J+1), T j).re := by
    dsimp only [P]
    rw [Complex.re_sum, Finset.mul_sum]
    exact sum_le_sum fun j hj => hg j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hs : Summable (fun j => ‖T (j+(J+1))‖) := (summable_nat_add_iff (J+1)).2 hT
  have hbad : -((1/10:ℝ)*P) ≤ (∑' j : ℕ, T (j+(J+1))).re := by
    have hnorm := (norm_tsum_le_tsum_norm hs).trans htail
    have hre := Complex.abs_re_le_norm (∑' j : ℕ, T (j+(J+1)))
    exact (neg_le_neg (hre.trans hnorm)).trans (neg_abs_le _)
  have hsum := hT.of_norm.sum_add_tsum_nat_add (J+1)
  calc
    _ ≤ (1/10:ℝ)*P := mul_le_mul_of_nonneg_left hP (by norm_num)
    _ ≤ (∑' j : ℕ, T j).re := by
      rw [← hsum, Complex.add_re]
      linarith only [hgood,hbad]
    _ ≤ _ := Complex.re_le_norm _


end TwoColorWindow
