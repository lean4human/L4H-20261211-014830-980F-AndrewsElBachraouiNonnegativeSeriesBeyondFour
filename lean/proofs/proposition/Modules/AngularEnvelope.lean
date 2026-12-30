import AngularFactors
import HyperbolicNorms
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TwoColorWindow

open Complex

private theorem exp_tiny_upper {u : ℝ} (hu' : u ≤ 1/500) :
    Real.exp u ≤ 500/499 := by
  have h : Real.exp (1/500:ℝ) ≤ 500/499 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/500) (by norm_num : (1/500:ℝ) < 1) using 1
    norm_num
  exact (Real.exp_le_exp.2 hu').trans h

private theorem exp_ratio_upper {t : ℝ} (hts : t ≤ 1/1000) :
    Real.exp (-4+2*t) ≤ 1/54 := by
  have h : (2717/1000:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h4 : (543/10:ℝ) ≤ Real.exp 4 := by
    calc
      _ ≤ (2717/1000:ℝ)^4 := by norm_num
      _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) h _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_add, Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have he := exp_tiny_upper (u := 2*t) (by linarith)
  linarith only [h4,he]

private theorem cosh_small_upper {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1001/1000) :
    Real.cosh x ≤ 31/20 := by
  have hc : Real.cosh x ≤ Real.cosh (1001/1000) := Real.cosh_le_cosh.2 (by
    rwa [abs_of_nonneg hx, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1001/1000)])
  apply hc.trans
  have hep : Real.exp (1001/1000) ≤ (68/25)*(500/499) := by
    rw [show (1001/1000:ℝ)=1+1/1000 by norm_num, Real.exp_add]
    exact mul_le_mul (by linarith only [Real.exp_one_lt_d9])
      (exp_tiny_upper (by norm_num)) (Real.exp_pos _).le (by norm_num)
  have hen : Real.exp (-(1001/1000)) ≤ 10/27 := by
    apply (Real.exp_le_exp.2 (by norm_num : -(1001/1000:ℝ) ≤ -1)).trans
    rw [Real.exp_neg, inv_eq_one_div, show (10/27:ℝ)=1/(27/10) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith only [Real.exp_one_gt_d9])
  rw [Real.cosh_eq]
  linarith only [hep,hen]

theorem angularEnvelope {t θ : ℝ} (ht : 0 < t) (hts : t ≤ 1/1000) (j : ℕ)
    (hj : (j:ℝ)*t ≤ 1) :
    let w : ℂ := (t:ℂ)-(θ:ℂ)*I
    ‖exp (-4+2*w)*cosh (((j:ℂ)+1/2)*w)^2 /
      (sinh (((j:ℂ)+1)*w)*sinh (((j:ℂ)+2)*w))‖ ≤
        angularFactor t θ (j+1)*angularFactor t θ (j+2) := by
  let w : ℂ := (t:ℂ)-(θ:ℂ)*I
  let a : ℝ := ((j:ℝ)+1/2)*t
  let Z (x : ℝ) : ℂ := (x:ℂ)*w
  let D (l : ℕ) : ℝ := max |Real.sin ((l:ℝ)*θ)| (Real.sinh ((l:ℝ)*t))
  have hZ (x : ℝ) : Z x = ((x*t:ℝ):ℂ)+((-(x*θ):ℝ):ℂ)*I := by
    dsimp [Z,w]
    push_cast
    ring
  have hZ₁ : Z ((j:ℝ)+1/2) = ((j:ℂ)+1/2)*w := by unfold Z; push_cast; rfl
  have hZ₂ : Z ((j+1:ℕ):ℝ) = ((j:ℂ)+1)*w := by unfold Z; push_cast; rfl
  have hZ₃ : Z ((j+2:ℕ):ℝ) = ((j:ℂ)+2)*w := by unfold Z; push_cast; rfl
  have hD (l : ℕ) (hl : 0 < l) : 0 < D l := by
    have hpos : 0 < Real.sinh ((l:ℝ)*t) := Real.sinh_pos_iff.2 (by positivity)
    exact hpos.trans_le (le_max_right _ _)
  have hDnorm (l : ℕ) : D l ≤ ‖sinh (Z (l:ℝ))‖ := by
    rw [hZ]
    simpa only [D, Real.sin_neg, abs_neg] using sinh_norm_lower ((l:ℝ)*t) (-((l:ℝ)*θ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1001/1000 := by dsimp [a]; linarith
  have hcos : ‖cosh (Z ((j:ℝ)+1/2))‖ ≤ 31/20 := by
    rw [hZ]
    exact (cosh_norm_upper _ _).trans (cosh_small_upper ha ha')
  have hne : 0 < D (j+1)*D (j+2) := mul_pos (hD _ (by omega)) (hD _ (by omega))
  have hNormDen : D (j+1)*D (j+2) ≤ ‖sinh (Z ((j+1:ℕ):ℝ))‖*‖sinh (Z ((j+2:ℕ):ℝ))‖ :=
    mul_le_mul (hDnorm _) (hDnorm _) (hD _ (by omega)).le (norm_nonneg _)
  have hNum : ‖exp (-4+2*w)‖*‖cosh (Z ((j:ℝ)+1/2))‖^2 ≤ (213/1000:ℝ)^2 := by
    rw [norm_exp, show (-4+2*w).re = -4+2*t by simp [w]]
    exact (mul_le_mul (exp_ratio_upper hts)
      ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hcos) (sq_nonneg _) (by norm_num)).trans
      (by norm_num)
  dsimp only
  rw [← hZ₁, ← hZ₂, ← hZ₃, norm_div, norm_mul, norm_pow, norm_mul]
  change _ ≤ ((213/1000:ℝ)/D (j+1))*((213/1000:ℝ)/D (j+2))
  rw [div_mul_div_comm, ← pow_two]
  exact (div_le_div_of_nonneg_right hNum (hne.trans_le hNormDen).le).trans
    (div_le_div_of_nonneg_left (by positivity) hne hNormDen)


end TwoColorWindow
