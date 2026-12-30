import WholeAt
import GaussAt
import FinalEstimate
import PrefixBound

namespace TwoColorWindow

open Finset

noncomputable def ratio (m : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  z^(2*m)*((1-z^(2*j+1))^2/((1-z^(2*j+2))*(1-z^(2*j+4))))

noncomputable def ratioProduct (m : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  ∏ i ∈ range j, ratio m z i

noncomputable def rowWeight (m : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  (z^(2*m))^j * seriesAt z (row j)

theorem rowWeight_eq_ratioProduct (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    rowWeight m z j = seriesAt z (row 0)*ratioProduct m z j := by
  induction j with
  | zero => simp [rowWeight, ratioProduct]
  | succ j ih =>
    have hs := seriesAt_row_succ hz (absAt_row_zero hz) j
    have hp : ratioProduct m z (j+1) = ratioProduct m z j * ratio m z j :=
      Finset.prod_range_succ _ _
    rw [hp, ← mul_assoc, ← ih]
    rw [rowWeight, rowWeight, hs, pow_succ, ratio]
    ring

theorem rowWeight_norm_summable {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j => ‖rowWeight m z j‖) := by
  obtain ⟨C,hC,hbound⟩ := uniformRowMass hz (absAt_row_zero hz)
  have hq : ‖z‖^(2*m) < 1 := pow_lt_one₀ (norm_nonneg _) hz (by omega)
  have hs : Summable (fun j : ℕ => (‖z‖^(2*m))^j*C) :=
    (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg _) _) hq).mul_right C
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  rw [rowWeight,norm_mul,norm_pow,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_tsum_le_tsum_norm (absAt_rows hz (absAt_row_zero hz) j)).trans (hbound j)

theorem rowSum_eq_ratioProduct (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    rowSum m z = seriesAt z (row 0)*∑' j, ratioProduct m z j := by
  change (∑' j, rowWeight m z j) = _
  simp_rw [rowWeight_eq_ratioProduct m hz, tsum_mul_left]

theorem ratioProduct_norm_summable {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1)
    (h0 : seriesAt z (row 0) ≠ 0) :
    Summable (fun j => ‖ratioProduct m z j‖) := by
  have hs := (rowWeight_norm_summable hm hz).mul_left (‖seriesAt z (row 0)‖⁻¹)
  refine hs.congr fun j => ?_
  rw [rowWeight_eq_ratioProduct m hz j, norm_mul, ← mul_assoc,
    inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne', one_mul]

theorem rowComparison_of_bounds {m : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : 99/100*θ^2 ≤ t) (hreal : (rowSum m (‖z‖:ℂ)).re ≤ 4/t^2)
    (h0 : 1/(100*t) ≤ ‖seriesAt z (row 0)‖)
    (hT : (1/10:ℝ)*4^⌊1/(20*θ)⌋₊ ≤ ‖∑' j, ratioProduct m z j‖) :
    (rowSum m (‖z‖:ℂ)).re < ‖rowSum m z‖ := by
  have hcalc := finalComparison hθ hθu htl
  let b : ℕ := ⌊1/(20*θ)⌋₊
  change (5000:ℝ) < t*4^b at hcalc
  have ht₀ : t ≠ 0 := ht.ne'
  have hineq : 4/t^2 < (1/(100*t))*((1/10)*4^b) := by
    field_simp
    nlinarith only [hcalc]
  rw [rowSum_eq_ratioProduct m hz, norm_mul]
  exact hreal.trans_lt (hineq.trans_le
    (mul_le_mul h0 hT (by positivity) (norm_nonneg _)))


end TwoColorWindow
