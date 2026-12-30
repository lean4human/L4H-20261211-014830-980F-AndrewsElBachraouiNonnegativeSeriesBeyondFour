import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.ModEq

namespace TwoColorWindow

open Polynomial Finset

private theorem eval_decompose (base : ℕ) (p : Polynomial ℕ) :
    p.eval base = base*p.divX.eval base+p.coeff 0 := by
  have h := congrArg (eval base) (X_mul_divX_add p)
  simpa using h.symm

def packedDigit (base i value : ℕ) : ℕ := (value/base^i)%base

theorem packedDigit_eq_coeff (base : ℕ) (hb : 0 < base) (p : Polynomial ℕ)
    (h : ∀ j, p.coeff j < base) (i : ℕ) :
    packedDigit base i (p.eval base) = p.coeff i := by
  induction i generalizing p with
  | zero =>
    rw [packedDigit,pow_zero,Nat.div_one,eval_decompose,Nat.mul_add_mod,Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have hh : p.eval base / base = p.divX.eval base := by
      rw [eval_decompose,Nat.mul_add_div hb,Nat.div_eq_of_lt (h 0),add_zero]
    have hd : ∀ j : ℕ, p.divX.coeff j < base := by
      intro j
      rw [coeff_divX]
      exact h (j+1)
    rw [packedDigit, pow_succ', ← Nat.div_div_eq_div_mul, hh]
    exact (ih p.divX hd).trans coeff_divX

theorem packedDigit_reduce (base i value : ℕ) (hb : 0 < base) :
    packedDigit base i (value%base^(i+1)) = packedDigit base i value := by
  unfold packedDigit
  have hpow : 0 < base^i := pow_pos hb _
  have hh : (value%base^(i+1))/base^i = (value/base^i)%base := by
    rw [pow_succ]
    exact Nat.mod_mul_right_div_self value (base^i) base
  rw [hh,Nat.mod_mod]

theorem coeff_nat_le_eval_one (p : Polynomial ℕ) (j : ℕ) :
    p.coeff j ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  by_cases hj : j < p.natDegree+1
  · simpa using (Finset.single_le_sum (fun (i : ℕ) (_ : i ∈ range (p.natDegree+1)) =>
      (Nat.zero_le (p.coeff i*(1:ℕ)^i))) (mem_range.mpr hj))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]
    exact Nat.zero_le _

theorem packedDigit_of_small_eval (base : ℕ) (p : Polynomial ℕ) (i : ℕ)
    (h : p.eval 1 < base) : packedDigit base i (p.eval base) = p.coeff i :=
  packedDigit_eq_coeff base (Nat.zero_lt_of_lt h) p (fun j => (coeff_nat_le_eval_one p j).trans_lt h) i

theorem coeff_eq_of_eval_mod (base i N : ℕ) (p q : Polynomial ℕ)
    (hp : p.eval 1 < base) (hq : q.eval 1 < base) (hi : i ≤ N)
    (h : p.eval base % base^(N+1) = q.eval base % base^(N+1)) : p.coeff i = q.coeff i := by
  have hb : 0 < base := Nat.zero_lt_of_lt hp
  have hdiv : base^(i+1) ∣ base^(N+1) := pow_dvd_pow base (by omega)
  have he : p.eval base % base^(i+1) = q.eval base % base^(i+1) := by
    exact Nat.ModEq.of_dvd hdiv h
  rw [← packedDigit_of_small_eval base p i hp, ← packedDigit_of_small_eval base q i hq,
    ← packedDigit_reduce base i (p.eval base) hb, ← packedDigit_reduce base i (q.eval base) hb, he]


end TwoColorWindow
