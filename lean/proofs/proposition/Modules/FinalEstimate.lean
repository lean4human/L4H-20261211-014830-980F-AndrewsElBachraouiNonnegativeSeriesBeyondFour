import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TwoColorWindow

private theorem four_pow_large (b : ℕ) (hb : 35 ≤ b) :
    4000000*(b+1)^2 ≤ 4^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b _ ih =>
    have hs : (b+1+1)^2 ≤ (2*(b+1))^2 := Nat.pow_le_pow_left (by omega) 2
    calc
      4000000*(b+1+1)^2 ≤ 4000000*(2*(b+1))^2 := Nat.mul_le_mul_left _ hs
      _ = (4000000*(b+1)^2)*4 := by ring
      _ ≤ 4^b*4 := Nat.mul_le_mul_right _ ih
      _ = 4^(b+1) := (pow_succ _ _).symm

theorem finalComparison {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (ht : (99/100:ℝ)*θ^2 ≤ t) :
    5000 < t * (4:ℝ)^⌊1/(20*θ)⌋₊ := by
  let b : ℕ := ⌊1/(20*θ)⌋₊
  have hθp : 0 < 20*θ := by positivity
  have hb : 35 ≤ b := (Nat.le_floor_iff (by positivity)).2
    ((le_div_iff₀ hθp).2 (by norm_num; linarith only [hθu]))
  have hnext : 1/20 < (b+1:ℝ)*θ := by
    have h := (div_lt_iff₀ hθp).1 (Nat.lt_floor_add_one (1/(20*θ)))
    nlinarith only [h]
  have hs := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1/20)
    (by positivity : 0 ≤ (b+1:ℝ)*θ)).2 hnext
  have hbnd : (4000000:ℝ)*(b+1)^2 ≤ 4^b := by exact_mod_cast four_pow_large b hb
  have htp : 0 ≤ t := (by positivity : 0 ≤ (99/100:ℝ)*θ^2).trans ht
  change 5000 < t * 4^b
  calc
    _ < (99/100:ℝ) * ((b+1)*θ)^2 * 4000000 := by linarith only [hs]
    _ = ((99/100:ℝ)*θ^2) * (4000000*(b+1)^2) := by ring
    _ ≤ t * (4000000*(b+1)^2) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ t * 4^b := mul_le_mul_of_nonneg_left hbnd htp


end TwoColorWindow
