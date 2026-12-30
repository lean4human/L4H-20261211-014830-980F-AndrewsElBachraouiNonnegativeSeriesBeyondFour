import FinitePackedPolynomial
import Mathlib.Algebra.Ring.GeomSum

namespace TwoColorWindow

open Polynomial Finset

noncomputable def digitPolynomial (base data count : ℕ) : Polynomial ℕ :=
  ∑ j ∈ range count, C (packedDigit base j data)*X^j

theorem digitPolynomial_coeff (base data count j : ℕ) :
    (digitPolynomial base data count).coeff j = if j<count then packedDigit base j data else 0 := by
  simp only [digitPolynomial,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h : j<count
  · rw [ite_eq_left h,sum_eq_single_of_mem j (mem_range.mpr h)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro k hk
    exact ite_eq_right (by have := mem_range.mp hk; omega)

theorem digitPolynomial_eval (base data count : ℕ) :
    (digitPolynomial base data count).eval base = data%base^count := by
  induction count with
  | zero => simp [digitPolynomial,Nat.mod_one]
  | succ count ih =>
    have hh : (digitPolynomial base data (count+1)).eval base =
        (digitPolynomial base data count).eval base+packedDigit base count data*base^count := by
      simp only [digitPolynomial,sum_range_succ,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    rw [hh,ih]
    let r := data%base^(count+1)
    have hsmall : r%base^count = data%base^count :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
    have hquot : r/base^count = packedDigit base count data := by
      simp only [r,packedDigit,pow_succ,Nat.mod_mul_right_div_self]
    rw [← hsmall,← hquot,Nat.mul_comm (r/base^count),Nat.mod_add_div]

noncomputable def maskPolynomial (length : ℕ) : Polynomial ℕ :=
  ∑ j ∈ range length, C ((2^112-1)<<<16)*X^j

private theorem maskPolynomial_coeff (length j : ℕ) :
    (maskPolynomial length).coeff j = if j<length then (2^112-1)<<<16 else 0 := by
  simp only [maskPolynomial,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h : j<length
  · rw [ite_eq_left h,sum_eq_single_of_mem j (mem_range.mpr h)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro k hk
    exact ite_eq_right (by have := mem_range.mp hk; omega)

def highMask (length : ℕ) : ℕ := ((2^112-1)<<<16)*(((2^128)^length-1)/(2^128-1))

private theorem highMask_eval (length : ℕ) :
    highMask length = (maskPolynomial length).eval (2^128) := by
  simp only [maskPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,← mul_sum]
  rw [Nat.geomSum_eq (by decide : 2 ≤ 2^128) _]
  rfl

private theorem packedDigit_bit (data j k : ℕ) :
    (packedDigit (2^128) j data).testBit k =
      (decide (k<128) && data.testBit (k+128*j)) := by
  simp only [packedDigit, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem small_digits_of_mask (data length : ℕ) (h : data &&& highMask length = 0)
    (j : ℕ) (hj : j < length) : packedDigit (2^128) j data < 2^16 := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [packedDigit_bit]
  by_cases hku : k < 128
  · have hm := packedDigit_eq_coeff (2^128) (by decide) (maskPolynomial length)
      (fun i => by rw [maskPolynomial_coeff]; split <;> decide) j
    rw [← highMask_eval,maskPolynomial_coeff,ite_eq_left hj] at hm
    have hs : (highMask length).testBit (k+128*j) = true := by
      have hg := congrArg (fun z : ℕ => z.testBit k) hm
      have hmask : Nat.testBit (((2^112:ℕ)-1)<<<16) k = true := by
        rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
        simp [hk,show k-16 < 112 by omega]
      rw [packedDigit_bit, decide_eq_true hku, Bool.true_and,hmask] at hg
      exact hg
    have ht := congrArg (fun z : ℕ => z.testBit (k+128*j)) h
    rw [Nat.testBit_and,hs,Bool.and_true] at ht
    simpa [hku] using ht
  · simp [hku]


end TwoColorWindow
