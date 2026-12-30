import ResonantWindow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace TwoColorWindow

open Complex
open scoped Real

theorem arg_bound_right {z : ℂ} {h : ℝ} (hre : 0 < z.re) (him : |z.im| ≤ h*z.re) :
    |arg z| ≤ h := by
  have low := (neg_pi_div_two_lt_arg_iff (z := z)).mpr (Or.inl hre)
  have high := (arg_lt_pi_div_two_iff (z := z)).mpr (Or.inl hre)
  have he : Real.arctan (z.im/z.re) = arg z := by
    rw [← tan_arg z, Real.arctan_tan low high]
  rw [← he]
  exact Real.abs_arctan_le_abs.trans (by
    rw [abs_div, abs_of_pos hre]
    exact (div_le_iff₀ hre).2 him)

private theorem cosh_short {x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ 1/1000) :
    Real.cosh x ≤ 1002/1000 := by
  apply (cosh_le_exp_nonneg hx).trans
  apply (Real.exp_le_exp.2 hxu).trans
  exact (Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num)).trans (by norm_num)

private theorem cos_short {y : ℝ} (hy : 0 ≤ y) (hyu : y ≤ 303/1000) :
    (95/100:ℝ) ≤ Real.cos y := by
  have hsq := (sq_le_sq₀ hy (by norm_num)).2 hyu
  linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := y)]

private theorem sin_short {y : ℝ} (hy : 0 ≤ y) (hyu : y ≤ 303/1000) :
    (98/100:ℝ)*y ≤ Real.sin y := by
  have hsq := (sq_le_sq₀ hy (by norm_num)).2 hyu
  have hc := mul_le_mul_of_nonneg_right hsq hy
  nlinarith only [hc,hy,Real.sin_ge_sub_cube hy]

theorem short_cosh_arg {θ x y : ℝ} (hx : 0 ≤ x) (hxs : x ≤ 1/1000)
    (hxθ : x ≤ (307/1000:ℝ)*θ) (hy : 0 ≤ y) (hyu : y ≤ 303/1000) :
    |arg (cosh ((x:ℂ)-(y:ℂ)*I))| ≤ (11/100:ℝ)*θ := by
  let z := cosh ((x:ℂ)-(y:ℂ)*I)
  have hθ : 0 ≤ θ := by linarith only [hx,hxθ]
  have hcoords : z.re = Real.cosh x * Real.cos y ∧
      z.im = -(Real.sinh x * Real.sin y) := by
    dsimp only [z]
    rw [sub_eq_add_neg, ← neg_mul, ← ofReal_neg, cosh_add, cosh_mul_I, sinh_mul_I,
      ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    constructor <;> simp [mul_re, mul_im, cos_ofReal_re, sin_ofReal_re, sinh_ofReal_re, cosh_ofReal_re]
  have hcos := cos_short hy hyu
  have hre : (95/100:ℝ) ≤ z.re := by
    rw [hcoords.1]
    simpa using mul_le_mul (Real.one_le_cosh x) hcos (by norm_num) (Real.cosh_pos _).le
  have hs := Real.sinh_nonneg_iff.2 hx
  have hs' : (0:ℝ) ≤ Real.sin y :=
    (mul_nonneg (by norm_num) hy).trans (sin_short hy hyu)
  have him : |z.im| ≤ (1/10:ℝ)*θ := by
    rw [hcoords.2, abs_neg, abs_of_nonneg (mul_nonneg hs hs')]
    have hu : Real.sinh x ≤ (101/100:ℝ)*((307/1000:ℝ)*θ) :=
      (sinh_small hx hxs).trans (mul_le_mul_of_nonneg_left hxθ (by norm_num))
    have hv : Real.sin y ≤ 303/1000 := (Real.sin_le hy).trans hyu
    exact (mul_le_mul hu hv hs' (by positivity)).trans (by nlinarith only [hθ])
  apply arg_bound_right (by linarith only [hre])
  have hscaled := mul_le_mul_of_nonneg_left hre
    (show (0:ℝ) ≤ (11/100:ℝ)*θ by positivity)
  exact him.trans (by linarith only [hscaled,hθ])

noncomputable def scaledSinh (x y : ℝ) : ℂ :=
  sinh ((x:ℂ)-(y:ℂ)*I) / ((x:ℂ)-(y:ℂ)*I)

theorem short_scaledSinh_arg {θ x y : ℝ} (hx : 0 ≤ x) (hxs : x ≤ 1/1000)
    (hy : 0 < y) (hyu : y ≤ 303/1000) (hxy : x ≤ ((101/100:ℝ)*θ)*y) :
    |arg (scaledSinh x y)| ≤ (11/100:ℝ)*θ := by
  let w : ℂ := (x:ℂ)-(y:ℂ)*I
  let z := scaledSinh x y
  let denom := x*x+y*y
  have hθ : 0 ≤ θ := by
    by_contra! hn
    have h := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 101/100) hn) hy
    linarith only [hx,h,hxy]
  have hd : 0 < denom := by dsimp [denom]; positivity
  have hw : w.re = x ∧ w.im = -y ∧ normSq w = denom := by
    simp [w,denom,sub_re,sub_im,mul_re,mul_im,normSq_apply]
  have hsh : (sinh w).re = Real.sinh x*Real.cos y ∧
      (sinh w).im = -(Real.cosh x*Real.sin y) := by
    dsimp only [w]
    rw [sub_eq_add_neg, ← neg_mul, ← ofReal_neg, sinh_add, cosh_mul_I, sinh_mul_I,
      ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    constructor <;> simp [mul_re, mul_im, cos_ofReal_re, sin_ofReal_re, sinh_ofReal_re, cosh_ofReal_re]
  have hcoords :
      z.re = (x*(Real.sinh x*Real.cos y)+y*(Real.cosh x*Real.sin y))/denom ∧
      z.im = (y*(Real.sinh x*Real.cos y)-x*(Real.cosh x*Real.sin y))/denom := by
    change (sinh w / w).re = _ ∧ (sinh w / w).im = _
    constructor
    · rw [div_re,hw.1,hw.2.1,hw.2.2,hsh.1,hsh.2]; ring
    · rw [div_im,hw.1,hw.2.1,hw.2.2,hsh.1,hsh.2]; ring
  have hcos := cos_short hy.le hyu
  have hsin := sin_short hy.le hyu
  have hs₀ : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx
  have hc₀ : (1:ℝ) ≤ Real.cosh x := Real.one_le_cosh x
  have hra : (95/100:ℝ)*x ≤ Real.sinh x*Real.cos y := by
    simpa only [mul_comm x (95/100:ℝ)] using
      mul_le_mul hs₀ hcos (by norm_num) (hx.trans hs₀)
  have hrb : (98/100:ℝ)*y ≤ Real.cosh x*Real.sin y := by
    simpa using mul_le_mul hc₀ hsin (by positivity) (Real.cosh_pos x).le
  have hre : (95/100:ℝ) ≤ z.re := by
    rw [hcoords.1]
    apply (le_div_iff₀ hd).2
    have ha := mul_le_mul_of_nonneg_left hra hx
    have hb := mul_le_mul_of_nonneg_left hrb hy.le
    dsimp [denom]
    nlinarith only [ha,hb,sq_nonneg y]
  have hua : Real.sinh x*Real.cos y ≤ (101/100:ℝ)*x := by
    exact (mul_le_mul_of_nonneg_left (Real.cos_le_one y) (hx.trans hs₀)).trans
      (by simpa using sinh_small hx hxs)
  have hub : Real.cosh x*Real.sin y ≤ (1002/1000:ℝ)*y :=
    mul_le_mul (cosh_short hx hxs) (Real.sin_le hy.le)
      ((by positivity : (0:ℝ) ≤ 98/100*y).trans hsin) (by norm_num)
  have him : |z.im| ≤ (1/10:ℝ)*θ := by
    rw [hcoords.2, abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    have hu₁ := mul_le_mul_of_nonneg_left hua hy.le
    have hu₂ := mul_le_mul_of_nonneg_left hub hx
    have hl₁ := mul_le_mul_of_nonneg_left hra hy.le
    have hl₂ := mul_le_mul_of_nonneg_left hrb hx
    have hxy' := mul_le_mul_of_nonneg_right hxy hy.le
    have hxx := mul_nonneg hθ (mul_self_nonneg x)
    have h0 := mul_nonneg hx hy.le
    dsimp [denom]
    rw [abs_le]
    constructor <;> nlinarith only [hu₁,hu₂,hl₁,hl₂,hxy',hxx,h0]
  apply arg_bound_right (by linarith only [hre])
  have hscaled := mul_le_mul_of_nonneg_left hre
    (show (0:ℝ) ≤ (11/100:ℝ)*θ by positivity)
  exact him.trans (by linarith only [hscaled,hθ])


end TwoColorWindow
