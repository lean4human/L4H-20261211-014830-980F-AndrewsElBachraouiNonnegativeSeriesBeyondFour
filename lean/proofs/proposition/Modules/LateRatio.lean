import HyperbolicNorms
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TwoColorWindow

open Complex

private theorem cosh_le_four_thirds_sinh {x : ℝ} (hx : 1 ≤ x) :
    Real.cosh x ≤ (4/3)*Real.sinh x := by
  have he : (7:ℝ) ≤ Real.exp (2*x) := by
    have he₁ : (27/10:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 27/10) (Real.exp_pos 1).le).2 he₁
    calc
      _ ≤ Real.exp 1 ^ 2 := (by norm_num : (7:ℝ) ≤ (27/10)^2).trans hsq
      _ = Real.exp (2:ℝ) := by rw [pow_two, ← Real.exp_add]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show 2*x + -x = x by ring] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

private theorem exp_late_ratio {t : ℝ} (ht : t ≤ 1/1000) :
    Real.exp (-4+2*t) ≤ 1/50 := by
  have h1 : (27/10:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h4 : 53 ≤ Real.exp (4:ℝ) := by
    calc
      _ ≤ (27/10:ℝ)^4 := by norm_num
      _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) h1 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hsmall : Real.exp (1/500) ≤ 500/499 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/500) (by norm_num : (1/500:ℝ) < 1) using 1
    norm_num
  rw [Real.exp_add, Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have he := (Real.exp_le_exp.2 (show 2*t ≤ 1/500 by linarith)).trans hsmall
  linarith only [h4,he]

theorem lateHyperbolicRatio {t θ : ℝ} (ht : 0 < t) (hts : t ≤ 1/1000) (j : ℕ)
    (hj : 1 ≤ (j:ℝ)*t) :
    let w : ℂ := (t:ℂ)-(θ:ℂ)*I
    ‖exp (-4+2*w)*cosh (((j:ℂ)+1/2)*w)^2 /
      (sinh (((j:ℂ)+1)*w)*sinh (((j:ℂ)+2)*w))‖ < 1/25 := by
  let w : ℂ := (t:ℂ)-(θ:ℂ)*I
  let a : ℝ := ((j:ℝ)+1/2)*t
  let b : ℝ := ((j:ℝ)+1)*t
  let c : ℝ := ((j:ℝ)+2)*t
  let Z (x : ℝ) : ℂ := (x:ℂ)*w
  have hZ₁ : Z ((j:ℝ)+1/2) = ((j:ℂ)+1/2)*w := by unfold Z; push_cast; rfl
  have hZ₂ : Z ((j:ℝ)+1) = ((j:ℂ)+1)*w := by unfold Z; push_cast; rfl
  have hZ₃ : Z ((j:ℝ)+2) = ((j:ℂ)+2)*w := by unfold Z; push_cast; rfl
  dsimp only
  rw [← hZ₁, ← hZ₂, ← hZ₃]
  have hZ (x : ℝ) : Z x = ((x*t:ℝ):ℂ)+((-(x*θ):ℝ):ℂ)*I := by
    dsimp [Z,w]
    push_cast
    ring
  have hA : ‖cosh (Z ((j:ℝ)+1/2))‖ ≤ Real.cosh a := by
    rw [hZ]
    exact cosh_norm_upper _ _
  have hB : Real.sinh b ≤ ‖sinh (Z ((j:ℝ)+1))‖ := by
    rw [hZ]
    exact (le_max_right _ _).trans (sinh_norm_lower _ _)
  have hC : Real.sinh c ≤ ‖sinh (Z ((j:ℝ)+2))‖ := by
    rw [hZ]
    exact (le_max_right _ _).trans (sinh_norm_lower _ _)
  have hba : a ≤ b := by dsimp [a,b]; nlinarith only [ht]
  have hbc : b ≤ c := by dsimp [b,c]; nlinarith only [ht]
  have h1b : 1 ≤ b := by dsimp [b]; linarith only [ht,hj]
  have hb : 0 < Real.sinh b := Real.sinh_pos_iff.2 (by linarith)
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have hb₀ : 0 ≤ b := by linarith
  have hAc : ‖cosh (Z ((j:ℝ)+1/2))‖ ≤ (4/3)*Real.sinh b := by
    have hl := Real.cosh_le_cosh.2
      (show |a| ≤ |b| by rwa [abs_of_nonneg ha₀, abs_of_nonneg hb₀])
    exact hA.trans (hl.trans (cosh_le_four_thirds_sinh h1b))
  have hDs : Real.sinh b^2 ≤ ‖sinh (Z ((j:ℝ)+1))‖ * ‖sinh (Z ((j:ℝ)+2))‖ := by
    rw [pow_two]
    exact mul_le_mul hB ((Real.sinh_le_sinh.2 hbc).trans hC) hb.le (norm_nonneg _)
  have hexp : ‖exp (-4+2*w)‖ = Real.exp (-4+2*t) := by rw [norm_exp]; simp [w]
  rw [norm_div, norm_mul, norm_pow, norm_mul, hexp]
  have hD₀ := (sq_pos_of_pos hb).trans_le hDs
  apply (div_lt_iff₀ hD₀).2
  have hAsq := (sq_le_sq₀ (norm_nonneg _) (by positivity :
    (0:ℝ) ≤ (4/3)*Real.sinh b)).2 hAc
  calc
    _ ≤ (1/50:ℝ)*((4/3)*Real.sinh b)^2 :=
      mul_le_mul (exp_late_ratio hts) hAsq (sq_nonneg _) (by norm_num)
    _ < (1/25:ℝ)*Real.sinh b^2 := by
      nlinarith only [sq_pos_of_pos hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left hDs (by norm_num)


end TwoColorWindow
