import SeriesAt
import Mathlib.Analysis.Complex.Exponential

namespace TwoColorWindow

open PowerSeries Finset

noncomputable def rowFactor (j : ℕ) : Series :=
  geom (2*j+2) * geom (2*j+4) * (1-X^(2*j+1))^2

theorem row_eq_mul (j : ℕ) : row (j+1) = rowFactor j * row j := by
  let d : Series := (1-X^(2*j+2)) * (1-X^(2*j+4))
  let g : Series := geom (2*j+2) * geom (2*j+4)
  have h : g*d = 1 := by
    dsimp only [g,d]
    rw [show geom (2*j+2) * geom (2*j+4) * ((1-X^(2*j+2))*(1-X^(2*j+4))) =
      (geom (2*j+2)*(1-X^(2*j+2))) * (geom (2*j+4)*(1-X^(2*j+4))) by ring,
      geom_cancel _ (by omega : 0 < 2*j+2), geom_cancel _ (by omega : 0 < 2*j+4), one_mul]
  calc
    row (j+1) = g * (d*row (j+1)) := by rw [← mul_assoc, h, one_mul]
    _ = g * ((1-X^(2*j+1))^2 * row j) := by rw [show d*row (j+1) = _ from row_ratio j]
    _ = _ := by dsimp [g, rowFactor]; ring

theorem absAt_rowFactor {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) : AbsAt z (rowFactor j) := by
  unfold rowFactor
  rw [pow_two]
  exact absAt_mul (absAt_mul (absAt_geom hz _) (absAt_geom hz _))
    (absAt_mul (absAt_binomial z _) (absAt_binomial z _))

theorem absAt_rows {z : ℂ} (hz : ‖z‖ < 1) (h0 : AbsAt z (row 0)) (j : ℕ) :
    AbsAt z (row j) := by
  induction j with
  | zero => exact h0
  | succ j ih => rw [row_eq_mul]; exact absAt_mul (absAt_rowFactor hz j) ih

theorem seriesAt_row_succ {z : ℂ} (hz : ‖z‖ < 1) (h0 : AbsAt z (row 0)) (j : ℕ) :
    seriesAt z (row (j+1)) =
      (1-z^(2*j+1))^2 / ((1-z^(2*j+2)) * (1-z^(2*j+4))) * seriesAt z (row j) := by
  rw [row_eq_mul, seriesAt_mul (absAt_rowFactor hz _) (absAt_rows hz h0 _)]
  congr 1
  unfold rowFactor
  rw [pow_two, seriesAt_mul
    (absAt_mul (absAt_geom hz _) (absAt_geom hz _))
    (absAt_mul (absAt_binomial z _) (absAt_binomial z _))]
  rw [seriesAt_mul (absAt_geom hz _) (absAt_geom hz _),
    seriesAt_mul (absAt_binomial z _) (absAt_binomial z _)]
  rw [seriesAt_geom hz (by omega : 0 < 2*j+2),
    seriesAt_geom hz (by omega : 0 < 2*j+4), seriesAt_binomial, pow_two]
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

noncomputable def growthCost (r : ℝ) (j : ℕ) : ℝ := (4/(1-r))*r^(j+1)

theorem growthCost_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (j : ℕ) :
    0 ≤ growthCost r j := by
  unfold growthCost
  positivity

theorem growthCost_summable {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (growthCost r) := by
  change Summable (fun j : ℕ => (4/(1-r))*r^(j+1))
  simp_rw [pow_succ]
  exact ((summable_geometric_of_lt_one hr₀ hr₁).mul_right r).mul_left (4/(1-r))

theorem massAt_rowFactor_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (j : ℕ) :
    massAt (r:ℂ) (rowFactor j) ≤ Real.exp (growthCost r j) := by
  have hr : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr₀] using hr₁
  have ha := absAt_binomial (r:ℂ) (2*j+1)
  have hb := absAt_geom hr (2*j+2)
  have hc := absAt_geom hr (2*j+4)
  let s := r^(j+1)
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s < 1 := pow_lt_one₀ hr₀ hr₁ (by omega)
  have hsr : s ≤ r := by
    simpa only [s, pow_one] using pow_le_pow_of_le_one hr₀ hr₁.le (show 1 ≤ j+1 by omega)
  have hminor (d : ℕ) (hd : j+1 ≤ d) : r^d ≤ s :=
    pow_le_pow_of_le_one hr₀ hr₁.le hd
  have hpos : 0 < 1-s := by linarith
  have hgeo (d : ℕ) (hd : j+1 ≤ d) : massAt (r:ℂ) (geom d) ≤ (1-s)⁻¹ := by
    rw [massAt_geom hr₀ hr₁ (by omega : 0 < d)]
    apply inv_anti₀ hpos
    linarith only [hminor d hd]
  have hbin : massAt (r:ℂ) (1-X^(2*j+1)) ≤ 1+s := by
    apply (massAt_binomial_le _ _).trans
    simpa [abs_of_nonneg hr₀] using add_le_add_left (hminor (2*j+1) (by omega)) 1
  have hquad : massAt (r:ℂ) (rowFactor j) ≤ ((1+s)/(1-s))^2 := by
    rw [rowFactor, pow_two]
    calc
      _ ≤ massAt (r:ℂ) (geom (2*j+2) * geom (2*j+4)) *
          massAt (r:ℂ) ((1-X^(2*j+1))*(1-X^(2*j+1))) :=
        massAt_mul_le (absAt_mul hb hc) (absAt_mul ha ha)
      _ ≤ ((1-s)⁻¹ * (1-s)⁻¹) * ((1+s)*(1+s)) := by
        apply mul_le_mul (massAt_mul_le hb hc |>.trans ?_) (massAt_mul_le ha ha |>.trans ?_)
          (massAt_nonneg _ _) (by positivity)
        · exact mul_le_mul (hgeo _ (by omega)) (hgeo _ (by omega)) (massAt_nonneg _ _)
            (by positivity)
        · exact mul_le_mul hbin hbin (massAt_nonneg _ _) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have he : (1+s)/(1-s) ≤ Real.exp (2*s/(1-r)) := by
    have heq : (1+s)/(1-s) = 1 + 2*s/(1-s) := by field_simp; ring
    rw [heq]
    calc
      _ ≤ 1 + 2*s/(1-r) := by
        apply add_le_add_right
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ ≤ Real.exp (2*s/(1-r)) := by linarith only [Real.add_one_le_exp (2*s/(1-r))]
  apply hquad.trans
  calc
    _ ≤ Real.exp (2*s/(1-r))^2 := (sq_le_sq₀ (by positivity) (by positivity)).2 he
    _ = _ := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      unfold growthCost s
      ring

theorem uniformRowMass {z : ℂ} (hz : ‖z‖ < 1) (h0 : AbsAt z (row 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, massAt z (row j) ≤ C := by
  let r := ‖z‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr₁ : r < 1 := hz
  have hs : Summable (growthCost r) := growthCost_summable hr₀ hr₁
  have hNorm : ‖z‖ = ‖(r:ℂ)‖ := by simp [r]
  have hprefix (j : ℕ) :
      massAt z (row j) ≤ massAt z (row 0) * Real.exp (∑ i ∈ range j, growthCost r i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [row_eq_mul, Finset.sum_range_succ, Real.exp_add]
      calc
        _ ≤ massAt z (rowFactor j) * massAt z (row j) :=
          massAt_mul_le (absAt_rowFactor hz j) (absAt_rows hz h0 j)
        _ ≤ Real.exp (growthCost r j) *
              (massAt z (row 0) * Real.exp (∑ i ∈ range j, growthCost r i)) := by
          apply mul_le_mul _ ih (massAt_nonneg _ _) (by positivity)
          rw [massAt_of_same_norm hNorm]
          exact massAt_rowFactor_le hr₀ hr₁ j
        _ = _ := by ring
  refine ⟨massAt z (row 0)*Real.exp (∑' i, growthCost r i),
    mul_nonneg (massAt_nonneg _ _) (Real.exp_pos _).le, fun j => (hprefix j).trans ?_⟩
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (massAt_nonneg _ _)
  exact hs.sum_le_tsum (range j) (fun i _ => growthCost_nonneg hr₀ hr₁ i)


end TwoColorWindow
