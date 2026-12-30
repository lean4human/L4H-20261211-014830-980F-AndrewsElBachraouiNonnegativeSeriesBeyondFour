import SeriesAt
import D5.S3.Combinatorics.TwoColorPartition.AndrewsElBachraouiBounds

namespace TwoColorWindow

open Finset PowerSeries
open D5.S3.Combinatorics.TwoColorPartition

def tri (a : ℕ) := (a+1).choose 2

theorem le_tri (a : ℕ) : a ≤ tri a := by
  induction a with
  | zero => simp [tri]
  | succ a ih =>
    unfold tri at *
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

noncomputable def triPoly (N : ℕ) : Series :=
  ∑ a ∈ range (N+1), X^(tri a)

noncomputable def triSeries : Series := PowerSeries.mk fun n => coeff n (triPoly n)

theorem coeff_triPoly (n N : ℕ) (h : n ≤ N) :
    coeff n (triPoly N) = coeff n triSeries := by
  simp only [triSeries, coeff_mk, triPoly, map_sum, coeff_X_pow]
  symm
  apply sum_subset (range_subset_range.mpr (by omega))
  intro k _ hk
  rw [mem_range, not_lt] at hk
  exact ite_eq_right (by have := le_tri k; omega)

theorem row_zero_coeff_count (n : ℕ) :
    coeff n (row 0) = (((range (n+1)).product (range (n+1))).filter
      (fun p => tri p.1 + tri p.2 ≤ n ∧ (tri p.1 + tri p.2) % 2 = n%2)).card := by
  have hpeer := (AndrewsElBachraouiBounds.gauss_product_coefficient_count_bound n).1
  rw [coeff_row 0 n (n+1) le_rfl]
  have hL : coeff n (part 0 (n+1)) = coeff n (∏ i ∈ range (n+1),
      (1-X^(2+2*i))*(1-X^(4+2*i))*AndrewsElBachraouiDefs.geom (1+2*i)^2) := by
    simp only [part, block, geom, AndrewsElBachraouiDefs.geom]
  rw [hL, hpeer]
  apply congrArg (fun s : Finset (ℕ × ℕ) => (s.card : ℤ))
  apply Finset.ext
  intro p
  simp only [Finset.mem_filter, tri, Finset.product_eq_sprod]
  exact (Finset.mem_filter (s := range (n+1) ×ˢ range (n+1)) (a := p)
    (p := fun a : ℕ × ℕ => (a.1+1).choose 2+(a.2+1).choose 2 ≤ n ∧
      ((a.1+1).choose 2+(a.2+1).choose 2)%2 = n%2)).symm

theorem row_zero_eq : row 0 = (triSeries * triSeries) * geom 2 := by
  ext n
  let pairs : Finset (ℕ × ℕ) := (range (n+1)).product (range (n+1))
  have hcount : coeff n (row 0) =
      ((pairs.filter fun p => tri p.1 + tri p.2 ≤ n ∧ (tri p.1 + tri p.2) % 2 = n%2).card : ℤ) :=
    row_zero_coeff_count n
  have hc (a b : Series) (ha : ∀ t ≤ n, coeff t a = coeff t b) (f : Series) (t : ℕ)
      (ht : t ≤ n) : coeff t (a*f) = coeff t (b*f) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ha p.1 (by omega)]
  have hh : coeff n ((triSeries * triSeries) * geom 2) =
      coeff n ((triPoly n * triPoly n) * geom 2) := by
    apply hc _ _ _ _ _ le_rfl
    intro t ht
    calc
      _ = coeff t (triPoly n*triSeries) :=
        hc _ _ (fun d hd => (coeff_triPoly d n hd).symm) _ _ ht
      _ = _ := by
        rw [mul_comm (triPoly n) triSeries]
        exact hc _ _ (fun d hd => (coeff_triPoly d n hd).symm) _ _ ht
  rw [hh, hcount]
  have hprod : (triPoly n * triPoly n) * geom 2 =
      ∑ p ∈ pairs, X^(tri p.1 + tri p.2) * geom 2 := by
    dsimp only [pairs]
    rw [Finset.product_eq_sprod, Finset.sum_product]
    simp only [triPoly, sum_mul, mul_sum, pow_add]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  rw [hprod, map_sum, Finset.natCast_card_filter]
  apply sum_congr rfl
  intro p _
  rw [coeff_X_pow_mul']
  by_cases hp : tri p.1 + tri p.2 ≤ n
  · rw [ite_eq_left hp]
    have hm : (2 ∣ n - (tri p.1 + tri p.2)) ↔ (tri p.1 + tri p.2) % 2 = n%2 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    simp [geom, coeff_mk, hp, hm]
  · simp [hp]

private noncomputable def gaussianTerm (z : ℂ) (a n : ℕ) : ℂ :=
  if n = tri a then z^n else 0

theorem gaussianTerm_sum_column (z : ℂ) (n : ℕ) :
    (∑' a, gaussianTerm z a n) = damped z triSeries n := by
  have hzero : ∀ a ∉ range (n+1), gaussianTerm z a n = 0 := by
    intro a ha
    unfold gaussianTerm
    exact ite_eq_right (by simp only [mem_range, not_lt] at ha; have := le_tri a; omega)
  rw [tsum_eq_sum hzero]
  simp only [gaussianTerm, damped, triSeries, coeff_mk, triPoly, map_sum, coeff_X_pow, Int.cast_sum]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases h : n=tri a <;> simp [h]

theorem gaussianTerm_sum_row (z : ℂ) (a : ℕ) :
    HasSum (gaussianTerm z a) (z^(tri a)) := by
  convert hasSum_ite_eq (tri a) (z^(tri a)) using 1
  funext n
  by_cases h : n = tri a <;> simp [gaussianTerm, h]

theorem gaussianTerm_norm_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ => ‖gaussianTerm z p.1 p.2‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
  have ha (a : ℕ) : HasSum (fun n => ‖gaussianTerm z a n‖) (‖z‖^tri a) := by
    convert hasSum_ite_eq (tri a) (‖z‖^tri a) using 1
    funext n
    by_cases h : n = tri a <;> simp [gaussianTerm, h, norm_pow]
  refine ⟨fun a => (ha a).summable, ?_⟩
  simp only [fun a => (ha a).tsum_eq]
  apply (summable_geometric_of_lt_one (norm_nonneg _) hz).of_nonneg_of_le
    (fun n => pow_nonneg (norm_nonneg _) _) (fun n => ?_)
  exact pow_le_pow_of_le_one (norm_nonneg _) hz.le (le_tri n)

theorem absAt_triSeries {z : ℂ} (hz : ‖z‖ < 1) : AbsAt z triSeries := by
  unfold AbsAt
  simp_rw [← gaussianTerm_sum_column]
  have h := (gaussianTerm_norm_summable hz).prod_symm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).1 h |>.2 |>.of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  exact norm_tsum_le_tsum_norm (h.prod_factor n)

theorem seriesAt_triSeries {z : ℂ} (hz : ‖z‖ < 1) :
    seriesAt z triSeries = ∑' a : ℕ, z^(tri a) := by
  unfold seriesAt
  simp_rw [← gaussianTerm_sum_column]
  have hs : Summable (Function.uncurry (gaussianTerm z)) :=
    (gaussianTerm_norm_summable hz).of_norm
  calc
    _ = ∑' a : ℕ, ∑' n : ℕ, gaussianTerm z a n := hs.tsum_comm
    _ = _ := tsum_congr fun a => (gaussianTerm_sum_row z a).tsum_eq

theorem absAt_row_zero {z : ℂ} (hz : ‖z‖ < 1) : AbsAt z (row 0) := by
  rw [row_zero_eq]
  have h := absAt_triSeries hz
  exact absAt_mul (absAt_mul h h) (absAt_geom hz _)

theorem seriesAt_row_zero {z : ℂ} (hz : ‖z‖ < 1) :
    seriesAt z (row 0) = (∑' a : ℕ, z^(tri a))^2 / (1-z^2) := by
  rw [row_zero_eq]
  have h := absAt_triSeries hz
  rw [seriesAt_mul (absAt_mul h h) (absAt_geom hz _), seriesAt_mul h h, seriesAt_triSeries hz,
    seriesAt_geom hz (by decide : 0 < (2:ℕ))]
  simp only [pow_two, div_eq_mul_inv]


end TwoColorWindow
