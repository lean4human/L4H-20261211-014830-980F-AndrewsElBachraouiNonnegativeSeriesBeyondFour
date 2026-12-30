import GaussianPoisson
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

namespace TwoColorWindow

open Complex
open scoped Real

private def triangular (n : ℕ) : ℕ := (n+1).choose 2

private theorem triangular_succ (n : ℕ) : triangular (n+1) = triangular n+(n+1) := by
  unfold triangular
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  exact Nat.add_comm _ _

private theorem triangular_cast (n : ℕ) : (triangular n : ℂ) = (n:ℂ)*((n:ℂ)+1)/2 := by
  induction n with
  | zero => norm_num [triangular]
  | succ n ih =>
    rw [triangular_succ, Nat.cast_add, ih]
    push_cast
    ring

private theorem cos_triangular (n : ℕ) :
    Real.cos (π*((n:ℝ)+1/2)/2) = (-1:ℝ)^triangular n * (√2/2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, show π*(0+1/2)/2 = π/4 by ring, Real.cos_pi_div_four,
      show triangular 0 = 0 by decide, pow_zero, one_mul]
  | one =>
    have h : π*((1:ℝ)+1/2)/2 = -(π/4)+π := by ring
    rw [Nat.cast_one, h, Real.cos_add_pi, Real.cos_neg, Real.cos_pi_div_four,
      show triangular 1 = 1 by decide]
    ring
  | more n ih _ =>
    have hc : π*((n+2:ℕ)+1/2)/2 = π*((n:ℝ)+1/2)/2+π := by push_cast; ring
    have ht : triangular (n+2) = triangular n + (2*(n+1)+1) := by
      rw [show n+2 = (n+1)+1 by omega, triangular_succ, triangular_succ n]
      omega
    rw [hc, Real.cos_add_pi, ih, ht, pow_add, pow_succ (-1:ℝ) (2*(n+1)), pow_mul]
    norm_num

private theorem halfGaussian_pair (w : ℂ) (n : ℕ) :
    halfGaussian w n + halfGaussian w (-((n:ℤ)+1)) =
      ((√2:ℝ):ℂ)*exp (-w/8)*(-exp (-w))^triangular n := by
  let x : ℂ := (n:ℂ)+1/2
  let u := -w/2*x^2
  let v := (π:ℂ)*x/2
  have hcos : cos v = (-1:ℂ)^triangular n * ((√2/2:ℝ):ℂ) := by
    have h := congrArg (fun j : ℝ => (j:ℂ)) (cos_triangular n)
    push_cast at h
    push_cast
    exact h
  have hu : u = -w/8 + ((triangular n : ℕ):ℂ)*(-w) := by
    rw [triangular_cast]
    dsimp [u,x]
    ring
  have hp : halfGaussian w n = exp u*exp (v*I) := by
    rw [halfGaussian, ← exp_add]
    push_cast
    congr 1
    dsimp [u,x,v]
    ring
  have hn : halfGaussian w (-((n:ℤ)+1)) = exp u*exp (-(v*I)) := by
    rw [halfGaussian, ← exp_add]
    push_cast
    congr 1
    dsimp [u,x,v]
    ring
  rw [hp, hn, ← mul_add, show exp (v*I)+exp (-(v*I))=2*cos v by rw [cos]; ring,
    hcos, hu, exp_add, exp_nat_mul, ← neg_one_mul (exp (-w)), mul_pow]
  push_cast
  ring

private theorem halfGaussian_norm (w : ℂ) (n : ℤ) :
    ‖halfGaussian w n‖ = Real.exp (-w.re/2*((n:ℝ)+1/2)^2) := by
  rw [halfGaussian, norm_exp]
  have he : -w/2*((n:ℂ)+1/2)^2 + ((π:ℂ)*I/2)*((n:ℂ)+1/2) =
      ((-((n:ℝ)+1/2)^2/2:ℝ):ℂ)*w + ((π*((n:ℝ)+1/2)/2:ℝ):ℂ)*I := by
    push_cast
    ring
  rw [he, add_re, re_ofReal_mul, mul_I_re, ofReal_im, neg_zero, add_zero]
  congr 1
  ring

private theorem halfGaussian_nat_norm_le {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ‖halfGaussian w (n:ℤ)‖ ≤ Real.exp (-w.re/2)^n := by
  rw [halfGaussian_norm, ← Real.exp_nat_mul, Int.cast_natCast]
  apply Real.exp_le_exp.2
  have h : (n:ℝ) ≤ ((n:ℝ)+1/2)^2 := by nlinarith only [sq_nonneg (n:ℝ)]
  have k := mul_le_mul_of_nonpos_left h (show -w.re/2 ≤ 0 by linarith)
  exact k.trans_eq (mul_comm _ _)

private theorem halfGaussian_norm_reflect (w : ℂ) (n : ℕ) :
    ‖halfGaussian w (n:ℤ)‖ = ‖halfGaussian w (-((n:ℤ)+1))‖ := by
  rw [halfGaussian_norm,halfGaussian_norm,Int.cast_neg,Int.cast_add,Int.cast_one]
  congr 1
  ring

private theorem halfGaussian_norm_pos {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ => ‖halfGaussian w (n:ℤ)‖) := by
  have hq : Real.exp (-w.re/2) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hs : Summable (fun n : ℕ => Real.exp (-w.re/2)^n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) (halfGaussian_nat_norm_le hw)

private theorem halfGaussian_norm_neg {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ => ‖halfGaussian w (-(n:ℤ))‖) := by
  let f := fun n : ℕ => ‖halfGaussian w (-(n:ℤ))‖
  have hnShift : Summable (fun n : ℕ => ‖halfGaussian w (-((n:ℤ)+1))‖) :=
    (halfGaussian_norm_pos hw).congr (halfGaussian_norm_reflect w)
  have h : Summable (fun n : ℕ => f (n+1)) := by
    simpa only [f,Nat.cast_add,Nat.cast_one] using hnShift
  exact (summable_nat_add_iff (f := f) 1).mp h

private theorem halfGaussian_summable {w : ℂ} (hw : 0 < w.re) :
    Summable (halfGaussian w) := by
  have h : Summable (fun n : ℤ => ‖halfGaussian w n‖) :=
    summable_int_iff_summable_nat_and_neg.2 ⟨halfGaussian_norm_pos hw,halfGaussian_norm_neg hw⟩
  exact h.of_norm

theorem halfGaussian_eq_tri_sum {w : ℂ} (hw : 0 < w.re) :
    (∑' n : ℤ, halfGaussian w n) =
      ((√2:ℝ):ℂ)*exp (-w/8)*
        ∑' n : ℕ, (-exp (-w))^((n+1).choose 2) := by
  rw [← tsum_nat_add_neg_add_one (halfGaussian_summable hw)]
  simp_rw [halfGaussian_pair, tsum_mul_left, triangular]


end TwoColorWindow
