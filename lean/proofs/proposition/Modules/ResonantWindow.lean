import ResonantTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace TwoColorWindow

open Complex Finset
open scoped Real

noncomputable def resonantShrinkStart (θ : ℝ) : ℕ := ⌈(23/100:ℝ)/θ⌉₊
noncomputable def resonantGainEnd (θ : ℝ) : ℕ := ⌊(1/20:ℝ)/θ⌋₊

private theorem exp_four_lower : (53:ℝ) ≤ Real.exp 4 := by
  have h : (27/10:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  calc
    _ ≤ (27/10:ℝ)^4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem exp_four_upper : Real.exp 4 ≤ (55:ℝ) := by
  calc
    _ = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (68/25:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

theorem cosh_le_exp_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have h := Real.exp_le_exp.2 (show -x ≤ x by linarith)
  linarith

theorem sinh_small {x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ 1/1000) :
    Real.sinh x ≤ (101/100:ℝ)*x := by
  have hpos : 0 < 1-x := by linarith
  have hex := Real.exp_bound_div_one_sub_of_interval hx (by linarith)
  have hen := Real.add_one_le_exp (-x)
  have hsmall : 1/(1-x) - (1-x) ≤ (202/100:ℝ)*x := by
    have h : 1-(1-x)*(1-x) ≤ ((202/100:ℝ)*x)*(1-x) := by
      have hxs : x^2 ≤ x/1000 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hxu)]
      nlinarith only [hx,hxs]
    calc
      _ = (1-(1-x)*(1-x))/(1-x) := by field_simp
      _ ≤ _ := (div_le_iff₀ hpos).2 h
  rw [Real.sinh_eq]
  linarith only [hex,hen,hsmall]

/-- Bounds in the short angular interval where the first ratios dominate the
remaining resonant blocks. -/
theorem resonantRatio_shrink {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hr : θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2) {j : ℕ}
    (hK : resonantShrinkStart θ ≤ j) (hJ : j < resonantStart θ) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    ‖ratio m z j‖ ≤ 1/2 := by
  let t := (2:ℝ)/m
  let w : ℂ := (t:ℂ)-(θ:ℂ)*I
  let z := -exp (-w)
  let a := (j:ℝ)+1/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hts : t ≤ 1/1000 := by
    have hθsq : θ^2 ≤ (1/700:ℝ)^2 := (sq_le_sq₀ hθ.le (by norm_num)).2 hθu
    nlinarith only [htu,hθsq]
  have hju : ((j+1:ℕ):ℝ)*θ ≤ 3/10 := by
    have hnext : j+1 ≤ resonantStart θ := Nat.succ_le_of_lt hJ
    have hnext' : ((j+1:ℕ):ℝ) ≤ (resonantStart θ:ℝ) := by exact_mod_cast hnext
    exact (mul_le_mul_of_nonneg_right hnext' hθ.le).trans (resonantStart_bounds hθ).1
  have hjl : (23/100:ℝ) ≤ (j:ℝ)*θ :=
    (div_le_iff₀ hθ).mp (Nat.ceil_le.mp hK)
  have hat : a*t ≤ 1/1000 := by
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have haθ : a*θ ≤ 3/10 := by
      push_cast at hju
      dsimp [a]
      nlinarith only [hju,hθ]
    calc
      _ ≤ a*((101/100:ℝ)*θ^2) := mul_le_mul_of_nonneg_left htu ha
      _ = (a*θ)*((101/100:ℝ)*θ) := by ring
      _ ≤ (3/10:ℝ)*((101/100:ℝ)*θ) :=
        mul_le_mul_of_nonneg_right haθ (by positivity)
      _ ≤ _ := by nlinarith only [hθu]
  have pair (x : ℝ) : (x:ℂ)*w = ((x*t:ℝ):ℂ)+((-(x*θ):ℝ):ℂ)*I := by
    dsimp [w]
    push_cast
    ring
  have hsin (d : ℝ) (hd : 1 ≤ d) (hdu : d ≤ 2) :
      (22/100:ℝ) ≤ ‖sinh (((j:ℝ)+d:ℝ)*w)‖ := by
    have hyL : (23/100:ℝ) ≤ ((j:ℝ)+d)*θ := by nlinarith only [hjl,hθ,hd]
    have hyU : ((j:ℝ)+d)*θ ≤ Real.pi/2 := by
      push_cast at hju
      nlinarith only [hju,hθu,hdu,hθ,Real.pi_gt_d2, mul_nonneg hθ.le (sub_nonneg.mpr hdu)]
    have hsin : (22/100:ℝ) ≤ Real.sin (23/100) := by
      have h := Real.sin_ge_sub_cube (show (0:ℝ) ≤ 23/100 by norm_num)
      linarith only [h]
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ (23/100:ℝ) by linarith [Real.pi_pos]) hyU hyL
    rw [pair]
    exact (hsin.trans (hmono.trans (le_abs_self _))).trans (by
      simpa [Real.sin_neg] using
        (le_max_left |Real.sin (-(((j:ℝ)+d)*θ))| (Real.sinh (((j:ℝ)+d)*t))).trans
          (sinh_norm_lower (((j:ℝ)+d)*t) (-(((j:ℝ)+d)*θ))))
  have hA : ‖cosh ((a:ℂ)*w)‖ ≤ Real.exp (a*t) := by
    rw [pair]
    exact (cosh_norm_upper _ _).trans (cosh_le_exp_nonneg (by dsimp [a]; positivity))
  have hAB : (22/100:ℝ)^2 ≤
      ‖sinh (((j:ℂ)+1)*w)‖*‖sinh (((j:ℂ)+2)*w)‖ := by
    have hb : (22/100:ℝ) ≤ ‖sinh (((j:ℂ)+1)*w)‖ := by simpa using hsin 1 (by norm_num) (by norm_num)
    have hc : (22/100:ℝ) ≤ ‖sinh (((j:ℂ)+2)*w)‖ := by simpa using hsin 2 (by norm_num) (by norm_num)
    rw [pow_two]
    exact mul_le_mul hb hc (by norm_num) (by positivity)
  have hnum :
      ‖exp (-4+2*w)‖*‖cosh ((a:ℂ)*w)‖^2 ≤ (1/50:ℝ) := calc
    _ ≤ Real.exp (-4+2*t) * Real.exp (a*t)^2 := by
      rw [norm_exp, show (-4+2*w).re = -4+2*t by simp [w]]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hA) (by positivity)
    _ = Real.exp (-4+(2*t+2*(a*t))) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-4+1/100) := Real.exp_le_exp.2 (by linarith only [hat,hts])
    _ ≤ _ := by
      rw [Real.exp_add, Real.exp_neg, inv_mul_eq_div]
      apply (div_le_iff₀ (Real.exp_pos _)).2
      have h := Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num : (1/100:ℝ) < 1)
      linarith only [h,exp_four_lower]
  change ‖ratio m z j‖ ≤ _
  rw [resonantRatio (by omega : 0 < m) hr, norm_div, norm_mul, norm_neg, norm_pow, norm_mul]
  have hab : (0:ℝ) < ‖sinh (((j:ℂ)+1)*w)‖*‖sinh (((j:ℂ)+2)*w)‖ :=
    (by norm_num : (0:ℝ) < (22/100)^2).trans_le hAB
  apply (div_le_iff₀ hab).2
  have he : (a:ℂ) = (j:ℂ)+1/2 := by simp [a]
  rw [he] at hnum
  linarith only [hnum,hAB]


theorem resonantRatio_gain {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hr : θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2) {j : ℕ} (hj : j < resonantGainEnd θ) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    (4:ℝ) ≤ ‖ratio m z j‖ := by
  let t := (2:ℝ)/m
  let w : ℂ := (t:ℂ)-(θ:ℂ)*I
  let z := -exp (-w)
  let a := (j:ℝ)+1/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hju : ((j+1:ℕ):ℝ)*θ ≤ 1/20 := by
    have hnext : j+1 ≤ resonantGainEnd θ := Nat.succ_le_of_lt hj
    have hnext' : ((j+1:ℕ):ℝ) ≤ (resonantGainEnd θ:ℝ) := by exact_mod_cast hnext
    have hb : (resonantGainEnd θ:ℝ)*θ ≤ 1/20 :=
      (le_div_iff₀ hθ).mp (Nat.floor_le (by positivity))
    exact (mul_le_mul_of_nonneg_right hnext' hθ.le).trans hb
  have pair (x : ℝ) : (x:ℂ)*w = ((x*t:ℝ):ℂ)+((-(x*θ):ℝ):ℂ)*I := by
    dsimp [w]
    push_cast
    ring
  have bounds (d : ℝ) (hd : 0 ≤ d) (hd₂ : d ≤ 2) :
      0 ≤ ((j:ℝ)+d)*θ ∧ ((j:ℝ)+d)*θ ≤ 52/1000 ∧
        0 ≤ ((j:ℝ)+d)*t ∧ ((j:ℝ)+d)*t ≤ 1/10000 := by
    have hsum : 0 ≤ (j:ℝ)+d := by positivity
    have hy : ((j:ℝ)+d)*θ ≤ 1/20+θ := by
      push_cast at hju
      nlinarith only [hju, mul_le_mul_of_nonneg_right hd₂ hθ.le]
    have hx : ((j:ℝ)+d)*t ≤ ((j:ℝ)+d)*θ*((101/100:ℝ)*θ) := by
      convert mul_le_mul_of_nonneg_left htu hsum using 1
      ring
    have hxx : ((j:ℝ)+d)*θ*((101/100:ℝ)*θ) ≤
        (1/20+1/700:ℝ)*((101/100:ℝ)*(1/700)) := by
      exact mul_le_mul (by linarith only [hy,hθu]) (by linarith only [hθu])
        (by positivity) (by norm_num)
    exact ⟨by positivity, by linarith only [hy,hθu], by positivity,
      hx.trans (hxx.trans (by norm_num))⟩
  have hs (d : ℝ) (hd : 0 ≤ d) (hd₂ : d ≤ 2) :
      ‖sinh ((((j:ℝ)+d:ℝ):ℂ)*w)‖ ≤ 53/1000 := by
    obtain ⟨hy,hy', hx,hx'⟩ := bounds d hd hd₂
    have hsin : |Real.sin (((j:ℝ)+d)*θ)| ≤ (52/1000:ℝ) := by
      have hs : |Real.sin (((j:ℝ)+d)*θ)| ≤ |((j:ℝ)+d)*θ| := Real.abs_sin_le_abs
      rw [abs_of_nonneg hy] at hs
      exact hs.trans hy'
    have hsinh : (0:ℝ) ≤ Real.sinh (((j:ℝ)+d)*t) := Real.sinh_nonneg_iff.2 hx
    have hsinh' : Real.sinh (((j:ℝ)+d)*t) ≤ (1/1000:ℝ) :=
      (sinh_small hx (by linarith only [hx'])).trans (by linarith only [hx'])
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
    rw [pair, norm_sinh_add_I_sq, Real.sin_neg, neg_sq]
    have hss := (sq_le_sq₀ hsinh (by norm_num)).2 hsinh'
    have hst := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hsin
    rw [sq_abs] at hst
    linarith only [hss,hst]
  have hc : (99/100:ℝ) ≤ ‖cosh ((a:ℂ)*w)‖ := by
    obtain ⟨hy,hy',_,_⟩ := bounds (1/2) (by norm_num) (by norm_num)
    have hsq := (sq_le_sq₀ hy (by norm_num)).2 hy'
    have hcos : (99/100:ℝ) ≤ Real.cos (a*θ) := by
      dsimp [a]
      linarith only [hsq,Real.one_sub_sq_div_two_le_cos (x := ((j:ℝ)+1/2)*θ)]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1
    rw [pair, norm_cosh_add_I_sq, Real.cos_neg]
    have hc' := (sq_le_sq₀ (by norm_num) ((by norm_num : (0:ℝ) ≤ 99/100).trans hcos)).2 hcos
    linarith only [hc', sq_nonneg (Real.sinh (a*t))]
  have hExp : (1/55:ℝ) ≤ ‖exp (-4+2*w)‖ := by
    rw [norm_exp, show (-4+2*w).re = -4+2*t by simp [w]]
    calc
      _ ≤ Real.exp (-4) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) exp_four_upper
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hnum : (1/55:ℝ)*(99/100:ℝ)^2 ≤
      ‖exp (-4+2*w)‖*‖cosh ((a:ℂ)*w)‖^2 :=
    mul_le_mul hExp ((sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 hc) (by norm_num) (norm_nonneg _)
  have h₁ : ‖sinh (((j:ℂ)+1)*w)‖ ≤ 53/1000 := by simpa using hs 1 (by norm_num) (by norm_num)
  have h₂ : ‖sinh (((j:ℂ)+2)*w)‖ ≤ 53/1000 := by simpa using hs 2 (by norm_num) (by norm_num)
  have hden : ‖sinh (((j:ℂ)+1)*w)‖*‖sinh (((j:ℂ)+2)*w)‖ ≤ (53/1000:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)
  have hnorm (d : ℝ) (hd : 0 < d) : 0 < ‖sinh ((((j:ℝ)+d:ℝ):ℂ)*w)‖ := by
    have h : 0 < ((j:ℝ)+d)*t := by positivity
    rw [pair]
    exact (Real.sinh_pos_iff.2 h).trans_le
      ((le_max_right _ _).trans (sinh_norm_lower _ _))
  change (4:ℝ) ≤ ‖ratio m z j‖
  rw [resonantRatio (by omega : 0 < m) hr, norm_div, norm_mul, norm_neg, norm_pow, norm_mul]
  have hb : 0 < ‖sinh (((j:ℂ)+1)*w)‖ := by simpa using hnorm 1 (by norm_num)
  have hd : 0 < ‖sinh (((j:ℂ)+2)*w)‖ := by simpa using hnorm 2 (by norm_num)
  apply (le_div_iff₀ (mul_pos hb hd)).2
  have he : (a:ℂ) = (j:ℂ)+1/2 := by simp [a]
  rw [he] at hnum
  linarith only [hnum,hden]


end TwoColorWindow
