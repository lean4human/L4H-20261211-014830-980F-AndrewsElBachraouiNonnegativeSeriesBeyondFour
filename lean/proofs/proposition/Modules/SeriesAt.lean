import CoefficientRows
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

namespace TwoColorWindow

open Finset PowerSeries
open Finset.HasAntidiagonal

noncomputable def damped (z : ℂ) (f : Series) (n : ℕ) : ℂ :=
  ((coeff n f : ℤ) : ℂ) * z^n

def AbsAt (z : ℂ) (f : Series) : Prop := Summable fun n => ‖damped z f n‖

noncomputable def seriesAt (z : ℂ) (f : Series) : ℂ := ∑' n, damped z f n

noncomputable def massAt (z : ℂ) (f : Series) : ℝ := ∑' n, ‖damped z f n‖

theorem damped_mul (z : ℂ) (f g : Series) (n : ℕ) :
    damped z (f*g) n = ∑ p ∈ antidiagonal n, damped z f p.1 * damped z g p.2 := by
  simp only [damped, coeff_mul, Int.cast_sum, Int.cast_mul, sum_mul]
  apply sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← he, pow_add]
  ring

theorem absAt_mul {z : ℂ} {f g : Series} (hf : AbsAt z f) (hg : AbsAt z g) :
    AbsAt z (f*g) := by
  unfold AbsAt at *
  simpa only [damped_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg

theorem seriesAt_mul {z : ℂ} {f g : Series} (hf : AbsAt z f) (hg : AbsAt z g) :
    seriesAt z (f*g) = seriesAt z f * seriesAt z g := by
  unfold seriesAt
  simp_rw [damped_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm

theorem massAt_mul_le {z : ℂ} {f g : Series} (hf : AbsAt z f) (hg : AbsAt z g) :
    massAt z (f*g) ≤ massAt z f * massAt z g := by
  unfold massAt
  rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg
    (Summable.mul_of_nonneg hf hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))]
  apply (absAt_mul hf hg).tsum_le_tsum _ (summable_sum_mul_antidiagonal_of_summable_mul
    (Summable.mul_of_nonneg hf hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)))
  intro n
  rw [damped_mul]
  simpa only [norm_mul] using norm_sum_le (antidiagonal n)
    (fun p => damped z f p.1 * damped z g p.2)

@[simp] theorem damped_sub (z : ℂ) (f g : Series) (n : ℕ) :
    damped z (f-g) n = damped z f n - damped z g n := by
  simp [damped, sub_mul]

theorem absAt_sub {z : ℂ} {f g : Series} (hf : AbsAt z f) (hg : AbsAt z g) :
    AbsAt z (f-g) := by
  refine (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rw [damped_sub]
  exact norm_sub_le _ _

theorem seriesAt_sub {z : ℂ} {f g : Series} (hf : AbsAt z f) (hg : AbsAt z g) :
    seriesAt z (f-g) = seriesAt z f - seriesAt z g := by
  simpa only [seriesAt, damped_sub] using hf.of_norm.tsum_sub hg.of_norm

theorem massAt_sub_le {z : ℂ} {f g : Series} (hf : AbsAt z f) (hg : AbsAt z g) :
    massAt z (f-g) ≤ massAt z f + massAt z g := by
  unfold massAt
  rw [← hf.tsum_add hg]
  exact (absAt_sub hf hg).tsum_le_tsum
    (fun n => by rw [damped_sub]; exact norm_sub_le _ _) (hf.add hg)

theorem damped_X_pow (z : ℂ) (d n : ℕ) :
    damped z (X^d) n = if n=d then z^d else 0 := by
  unfold damped
  by_cases h : n=d
  · subst n; simp [coeff_X_pow]
  · simp [coeff_X_pow, h]

theorem absAt_X_pow (z : ℂ) (d : ℕ) : AbsAt z (X^d) := by
  unfold AbsAt
  simp_rw [damped_X_pow, apply_ite (fun a : ℂ => ‖a‖), norm_zero]
  exact (hasSum_ite_eq d _).summable

theorem seriesAt_X_pow (z : ℂ) (d : ℕ) : seriesAt z (X^d) = z^d := by
  simp [seriesAt, damped_X_pow]

theorem massAt_X_pow (z : ℂ) (d : ℕ) : massAt z (X^d) = ‖z‖^d := by
  simp [massAt, damped_X_pow, apply_ite (fun a : ℂ => ‖a‖), norm_pow]

theorem absAt_one (z : ℂ) : AbsAt z 1 := by simpa using absAt_X_pow z 0

theorem seriesAt_one (z : ℂ) : seriesAt z 1 = 1 := by simpa using seriesAt_X_pow z 0

theorem massAt_one (z : ℂ) : massAt z 1 = 1 := by simpa using massAt_X_pow z 0

theorem absAt_binomial (z : ℂ) (d : ℕ) : AbsAt z (1-X^d) :=
  absAt_sub (absAt_one z) (absAt_X_pow z d)

theorem seriesAt_binomial (z : ℂ) (d : ℕ) : seriesAt z (1-X^d) = 1-z^d := by
  rw [seriesAt_sub (absAt_one _) (absAt_X_pow _ _), seriesAt_one, seriesAt_X_pow]

theorem massAt_binomial_le (z : ℂ) (d : ℕ) : massAt z (1-X^d) ≤ 1+‖z‖^d := by
  convert massAt_sub_le (absAt_one z) (absAt_X_pow z d) using 1
  rw [massAt_one, massAt_X_pow]

theorem absAt_geom {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) : AbsAt z (geom d) := by
  refine (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => ?_)
  by_cases h : d ∣ n
  · simp [damped, geom, coeff_mk, h, norm_pow]
  · simp [damped, geom, coeff_mk, h, pow_nonneg (norm_nonneg _) _]

theorem seriesAt_geom {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ} (hd : 0 < d) :
    seriesAt z (geom d) = (1-z^d)⁻¹ := by
  have hn : 1-z^d ≠ 0 := by
    have h := pow_lt_one₀ (norm_nonneg z) hz hd.ne'
    intro he
    have hnorm := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp he)
    simp only [norm_one, norm_pow] at hnorm
    linarith
  have h := seriesAt_mul (absAt_geom hz d) (absAt_binomial z d)
  rw [geom_cancel d hd, seriesAt_one, seriesAt_binomial] at h
  exact (eq_div_iff hn).2 h.symm |>.trans (one_div _)

theorem massAt_geom {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {d : ℕ} (hd : 0 < d) :
    massAt (r:ℂ) (geom d) = (1-r^d)⁻¹ := by
  have hz : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr₀] using hr₁
  have hs := (absAt_geom hz d).of_norm
  have hh : massAt (r:ℂ) (geom d) = (seriesAt (r:ℂ) (geom d)).re := by
    rw [massAt, seriesAt, Complex.re_tsum hs]
    apply tsum_congr
    intro n
    by_cases h : d ∣ n
    · simp [damped, geom, coeff_mk, h, norm_pow, abs_of_nonneg hr₀,
        ← Complex.ofReal_pow]
    · simp [damped, geom, coeff_mk, h]
  rw [hh, seriesAt_geom hz hd]
  norm_cast

theorem massAt_nonneg (z : ℂ) (f : Series) : 0 ≤ massAt z f :=
  tsum_nonneg fun _ => norm_nonneg _

theorem absAt_of_same_norm {z w : ℂ} {f : Series} (hw : ‖w‖ = ‖z‖)
    (hf : AbsAt w f) : AbsAt z f := by
  simpa only [AbsAt, damped, norm_mul, norm_pow, hw] using hf

theorem massAt_of_same_norm {z w : ℂ} (hw : ‖w‖ = ‖z‖) (f : Series) :
    massAt w f = massAt z f := by
  simp only [massAt, damped, norm_mul, norm_pow, hw]


end TwoColorWindow
