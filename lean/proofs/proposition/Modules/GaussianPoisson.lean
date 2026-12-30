import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TwoColorWindow

open scoped Real
open Complex

noncomputable def halfGaussian (w : ℂ) (n : ℤ) : ℂ :=
  exp (-w/2*((n:ℂ)+1/2)^2+((π:ℂ)*I/2)*((n:ℂ)+1/2))

noncomputable def dualGaussian (w : ℂ) (n : ℤ) : ℂ :=
  exp ((n:ℂ)*(π:ℂ)*I) * exp (-2*(π:ℂ)^2/w*((n:ℂ)-1/4)^2)

theorem halfGaussian_transform {w : ℂ} (hw : 0 < w.re) :
    (∑' n : ℤ, halfGaussian w n) =
      1 / (w/(2*(π:ℂ)))^(1/2:ℂ) * ∑' n : ℤ, dualGaussian w n := by
  let a : ℂ := w/(2*(π:ℂ))
  let b : ℂ := -w/(4*(π:ℂ))+I/4
  let c : ℂ := -w/8+(π:ℂ)*I/4
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  have ha : 0 < a.re := by
    have he : a = ((1/(2*π):ℝ):ℂ)*w := by
      dsimp [a]
      push_cast
      ring
    rw [he, re_ofReal_mul]
    exact mul_pos (by positivity) hw
  have hp (n : ℤ) : halfGaussian w n =
      exp c * exp (-(π:ℂ)*a*(n:ℂ)^2+2*(π:ℂ)*b*(n:ℂ)) := by
    rw [halfGaussian, ← exp_add]
    congr 1
    dsimp [a,b,c]
    field_simp
    ring
  have hd (n : ℤ) : exp (-(π:ℂ)/a*((n:ℂ)+I*b)^2) =
      exp (w/8-(π:ℂ)*I/4) * dualGaussian w n := by
    rw [dualGaussian, ← mul_assoc, ← exp_add, ← exp_add]
    congr 1
    dsimp [a,b]
    field_simp
    ring_nf
    rw [show I^3 = -I by rw [pow_succ, I_sq, neg_one_mul],
      show I^4 = 1 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, I_sq]; norm_num, I_sq]
    ring
  simp_rw [hp, tsum_mul_left, Complex.tsum_exp_neg_quadratic ha, hd, tsum_mul_left]
  have hc : exp c * exp (w/8-(π:ℂ)*I/4) = 1 := by
    rw [← exp_add, show c+(w/8-(π:ℂ)*I/4) = 0 by dsimp [c]; ring, exp_zero]
  calc
    _ = (exp c * exp (w/8-(π:ℂ)*I/4)) * (1/a^(1/2:ℂ)) *
        (∑' n : ℤ, dualGaussian w n) := by ring
    _ = _ := by rw [hc, one_mul]


end TwoColorWindow
