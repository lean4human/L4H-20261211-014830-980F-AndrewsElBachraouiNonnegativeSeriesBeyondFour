import RowsAt
import FastWindow
import ComplexTest

namespace TwoColorWindow

open Finset PowerSeries

private def shift (m j : ℕ) : ℕ := m*(2*j+1)

private theorem le_shift {m : ℕ} (hm : 0 < m) (j : ℕ) : j ≤ shift m j := by
  have h : 1*(2*j+1) ≤ m*(2*j+1) := Nat.mul_le_mul_right _ hm
  simp only [one_mul] at h
  unfold shift
  omega

private noncomputable def shiftedRow (m j : ℕ) : Series := X^(shift m j)*row j

private theorem actual_eq_shifted_coeff {m : ℕ} (hm : 0 < m) (n : ℕ) :
    actual m n = ∑' j, coeff n (shiftedRow m j) := by
  have hzero : ∀ j ∉ range (n+1), coeff n (shiftedRow m j) = 0 := by
    intro j hj
    rw [shiftedRow, coeff_X_pow_mul', ite_eq_right]
    simp only [mem_range, not_lt] at hj
    have := le_shift hm j
    omega
  rw [tsum_eq_sum hzero, actual, map_sum]
  apply sum_congr rfl
  intro j _
  change coeff n (X^(shift m j)*part j (n+1)) = coeff n (X^(shift m j)*row j)
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split
  · rw [coeff_row j (n-shift m j) (n+1) (by omega)]
  · rfl

private noncomputable def wholeTerm (m : ℕ) (z : ℂ) (j n : ℕ) : ℂ :=
  damped z (shiftedRow m j) n

private theorem wholeTerm_sum_column {m : ℕ} (hm : 0 < m) (z : ℂ) (n : ℕ) :
    (∑' j, wholeTerm m z j n) = (actual m n : ℂ)*z^n := by
  have hzero : ∀ j ∉ range (n+1), coeff n (shiftedRow m j) = 0 := by
    intro j hj
    rw [shiftedRow, coeff_X_pow_mul', ite_eq_right]
    simp only [mem_range, not_lt] at hj
    have := le_shift hm j
    omega
  rw [actual_eq_shifted_coeff hm, tsum_eq_sum hzero, Int.cast_sum, Finset.sum_mul]
  rw [tsum_eq_sum (s := range (n+1))]
  · rfl
  · intro j hj
    simp [wholeTerm, damped, hzero j hj]

private theorem wholeTerm_abs {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1)
    (h0 : AbsAt z (row 0)) :
    Summable (fun p : ℕ × ℕ => ‖wholeTerm m z p.1 p.2‖) := by
  obtain ⟨C, hC, hrow⟩ := uniformRowMass hz h0
  have ha (j : ℕ) : AbsAt z (shiftedRow m j) :=
    absAt_mul (absAt_X_pow z _) (absAt_rows hz h0 j)
  have hmass (j : ℕ) : massAt z (shiftedRow m j) ≤ ‖z‖^j*C := by
    calc
      _ ≤ massAt z (X^(shift m j)) * massAt z (row j) :=
        massAt_mul_le (absAt_X_pow z _) (absAt_rows hz h0 j)
      _ ≤ _ := by
        rw [massAt_X_pow]
        exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg z) hz.le (le_shift hm j))
          (hrow j) (massAt_nonneg _ _) (pow_nonneg (norm_nonneg z) _)
  have hF (p : ℕ × ℕ) : 0 ≤ ‖wholeTerm m z p.1 p.2‖ := norm_nonneg _
  refine (summable_prod_of_nonneg hF).2 ⟨ha, ?_⟩
  change Summable fun j : ℕ => massAt z (shiftedRow m j)
  have hgeom : Summable (fun j : ℕ => ‖z‖^j*C) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right C
  exact hgeom.of_nonneg_of_le (fun j => massAt_nonneg z (shiftedRow m j)) hmass

theorem whole_coeff_abs {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1)
    (h0 : AbsAt z (row 0)) :
    Summable (fun n : ℕ => ‖(actual m n : ℂ)*z^n‖) := by
  have h := (wholeTerm_abs hm hz h0).prod_symm
  apply ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).1 h).2.of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  rw [← wholeTerm_sum_column hm z n]
  exact norm_tsum_le_tsum_norm (h.prod_factor n)

noncomputable def rowSum (m : ℕ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (z^(2*m))^j * seriesAt z (row j)

theorem whole_eq_sum_rows {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1)
    (h0 : AbsAt z (row 0)) :
    (∑' n : ℕ, (actual m n : ℂ)*z^n) =
      z^m * rowSum m z := by
  unfold rowSum
  simp_rw [← wholeTerm_sum_column hm z]
  have hs : Summable (Function.uncurry (wholeTerm m z)) := (wholeTerm_abs hm hz h0).of_norm
  rw [hs.tsum_comm, ← tsum_mul_left]
  apply tsum_congr
  intro j
  change seriesAt z (shiftedRow m j) = z^m*((z^(2*m))^j * seriesAt z (row j))
  rw [shiftedRow, seriesAt_mul (absAt_X_pow z _) (absAt_rows hz h0 j),
    seriesAt_X_pow, ← mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  unfold shift
  ring

theorem analyticCheck_of_comparison {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ‖z‖ < 1) (h0 : AbsAt z (row 0)) (hz0 : z ≠ 0)
    (hcompare : (rowSum m (‖z‖:ℂ)).re < ‖rowSum m z‖) :
    (Summable fun n : ℕ => (fastComputed m n : ℝ)*‖z‖^n) ∧
      (∑' n : ℕ, (fastComputed m n : ℝ)*‖z‖^n) <
        ‖∑' n : ℕ, (fastComputed m n : ℂ)*z^n‖ := by
  simp only [fastComputed_eq, computed_eq_actual]
  have hr : ‖(‖z‖:ℂ)‖ < 1 := by simpa using hz
  have h0r : AbsAt (‖z‖:ℂ) (row 0) := absAt_of_same_norm (by simp) h0
  have hsum := (whole_coeff_abs hm hr h0r).of_norm
  have hterms (n : ℕ) : (actual m n : ℂ)*(‖z‖:ℂ)^n =
      (((actual m n : ℝ)*‖z‖^n : ℝ):ℂ) := by push_cast; rfl
  have hreal : (∑' n : ℕ, (actual m n : ℝ)*‖z‖^n) =
      (∑' n : ℕ, (actual m n : ℂ)*(‖z‖:ℂ)^n).re := by
    simp_rw [hterms, ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine ⟨Complex.summable_ofReal.mp (hsum.congr hterms), ?_⟩
  rw [hreal, whole_eq_sum_rows hm hr h0r, whole_eq_sum_rows hm hz h0, norm_mul, norm_pow,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_lt_mul_of_pos_left hcompare (pow_pos (norm_pos_iff.mpr hz0) _)


end TwoColorWindow
