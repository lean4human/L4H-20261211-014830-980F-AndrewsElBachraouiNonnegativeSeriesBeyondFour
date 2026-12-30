import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TwoColorWindow

open Complex

private theorem one_sub_even_pow (w : ℂ) (a : ℕ) :
    1-(-exp (-w))^(2*a) = 2*exp (-(a:ℂ)*w)*sinh ((a:ℂ)*w) := by
  have he : Even (2*a) := ⟨a, by omega⟩
  rw [he.neg_pow, ← exp_nat_mul, sinh]
  have hsum : exp (-(a:ℂ)*w) * exp ((a:ℂ)*w) = 1 := by
    rw [← exp_add, show (-(a:ℂ)*w+(a:ℂ)*w) = 0 by ring, exp_zero]
  have hd : exp (-(a:ℂ)*w) * exp (-((a:ℂ)*w)) =
      exp (((2*a:ℕ):ℂ)*(-w)) := by
    rw [← exp_add]
    push_cast
    congr 1
    ring
  linear_combination -hsum + hd

private theorem one_sub_odd_pow (w : ℂ) (a : ℕ) :
    1-(-exp (-w))^(2*a+1) =
      2*exp (-((a:ℂ)+1/2)*w)*cosh (((a:ℂ)+1/2)*w) := by
  have he : Even (2*a) := ⟨a, by omega⟩
  rw [pow_succ, he.neg_pow, ← exp_nat_mul, mul_neg, sub_neg_eq_add, cosh]
  have hsum : exp (-((a:ℂ)+1/2)*w) * exp (((a:ℂ)+1/2)*w) = 1 := by
    rw [← exp_add, show (-((a:ℂ)+1/2)*w+((a:ℂ)+1/2)*w) = 0 by ring, exp_zero]
  have hd : exp (-((a:ℂ)+1/2)*w) * exp (-(((a:ℂ)+1/2)*w)) =
      exp (((2*a:ℕ):ℂ)*(-w)) * exp (-w) := by
    rw [← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  linear_combination -hsum - hd

theorem hyperbolicRatio (w : ℂ) (j : ℕ) :
    let z := -exp (-w)
    (1-z^(2*j+1))^2 / ((1-z^(2*j+2))*(1-z^(2*j+4))) =
      exp (2*w) * (cosh (((j:ℂ)+1/2)*w))^2 /
        (sinh (((j:ℂ)+1)*w)*sinh (((j:ℂ)+2)*w)) := by
  dsimp only
  rw [show 2*j+2 = 2*(j+1) by omega, show 2*j+4 = 2*(j+2) by omega]
  rw [one_sub_odd_pow w j, one_sub_even_pow w (j+1), one_sub_even_pow w (j+2)]
  push_cast
  let a := -((j:ℂ)+1)*w
  let b := -((j:ℂ)+2)*w
  let u := -((j:ℂ)+1/2)*w
  let S := sinh (((j:ℂ)+1)*w)*sinh (((j:ℂ)+2)*w)
  let C := (cosh (((j:ℂ)+1/2)*w))^2
  have hdouble : exp u ^ 2 = exp (a+b)*exp (2*w) := by
    rw [pow_two, ← exp_add, ← exp_add]
    congr 1
    dsimp [a,b,u]
    ring
  have hn : (2*exp u*cosh (((j:ℂ)+1/2)*w))^2 = 4*exp (a+b)*(exp (2*w)*C) := by
    rw [mul_pow, mul_pow, hdouble]
    unfold C
    ring
  have hd : (2*exp a*sinh (((j:ℂ)+1)*w))*(2*exp b*sinh (((j:ℂ)+2)*w)) =
      4*exp (a+b)*S := by
    rw [exp_add]
    unfold S
    ring
  change (2*exp u*cosh (((j:ℂ)+1/2)*w))^2 /
    ((2*exp a*sinh (((j:ℂ)+1)*w))*(2*exp b*sinh (((j:ℂ)+2)*w))) =
    exp (2*w)*C/S
  rw [hn, hd, mul_div_mul_left]
  exact mul_ne_zero (by norm_num) (exp_ne_zero _)


end TwoColorWindow
