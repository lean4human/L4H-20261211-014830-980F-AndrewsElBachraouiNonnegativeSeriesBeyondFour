import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace TwoColorWindow

open Finset

theorem geometricBlocks {L : ℕ} (hL : 0 < L) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (Summable fun j : ℕ => q^(j/L-2)) ∧
      (∑' j : ℕ, q^(j/L-2)) = (L:ℝ)*(2+(1-q)⁻¹) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let f : ℕ × Fin L → ℝ := fun p => q^(p.1-2)
  have hs := summable_geometric_of_lt_one hq₀ hq₁
  have hqTail : Summable (fun j : ℕ => q^(j-2)) := by
    apply (summable_nat_add_iff 2).1
    simpa only [Nat.add_sub_cancel] using hs
  have hF : Summable f := by
    apply (summable_prod_of_nonneg (fun p => pow_nonneg hq₀ _)).2
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [f, tsum_const, Nat.card_fin, nsmul_eq_mul] using hqTail.mul_left (L:ℝ)
  let e := Nat.divModEquiv L
  have he : ∀ j : ℕ, f (e j) = q^(j/L-2) := fun _ => rfl
  have hj : Summable (fun j : ℕ => q^(j/L-2)) := by
    simpa only [Function.comp_def, he] using e.summable_iff.2 hF
  refine ⟨hj, ?_⟩
  calc
    _ = ∑' p : ℕ × Fin L, f p := by simpa only [Function.comp_def, he] using (e.tsum_eq f)
    _ = ∑' j : ℕ, ∑' i : Fin L, q^(j-2) := hF.tsum_prod
    _ = (L:ℝ)*∑' j : ℕ, q^(j-2) := by
      simp only [tsum_const, Nat.card_fin, nsmul_eq_mul, tsum_mul_left]
    _ = _ := by
      rw [← hqTail.sum_add_tsum_nat_add 2]
      simp only [Nat.add_sub_cancel, sum_range_succ, sum_range_zero, zero_add,
        Nat.reduceSub, pow_zero, tsum_geometric_of_lt_one hq₀ hq₁]
      norm_num


end TwoColorWindow
