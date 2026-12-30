import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace TwoColorWindow

open Finset

theorem prod_max_div_le_exp {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    (∏ i ∈ range N, max 1 (A/((i:ℝ)+1))) ≤ Real.exp A := by
  let M := min N ⌊A⌋₊
  have hMN : M ≤ N := min_le_left _ _
  have hMfloor : M ≤ ⌊A⌋₊ := min_le_right _ _
  have hcut : (∏ i ∈ range M, max 1 (A/((i:ℝ)+1))) =
      ∏ i ∈ range N, max 1 (A/((i:ℝ)+1)) := by
    apply prod_subset (range_subset_range.mpr hMN)
    intro i hi hnot
    have hiN := mem_range.mp hi
    have hiM : M ≤ i := Nat.le_of_not_gt (fun h => hnot (mem_range.mpr h))
    have hfloor : ⌊A⌋₊ ≤ i := by
      by_contra h
      have : i < min N ⌊A⌋₊ := lt_min hiN (Nat.lt_of_not_ge h)
      omega
    have hlt : A < (i:ℝ)+1 := (Nat.lt_floor_add_one A).trans_le
      (by exact_mod_cast Nat.succ_le_succ hfloor)
    exact max_eq_left ((div_le_iff₀ (by positivity)).2 (by linarith only [hlt]))
  rw [← hcut]
  have hset : (∏ i ∈ range M, max 1 (A/((i:ℝ)+1))) =
      ∏ i ∈ range M, A/((i:ℝ)+1) := by
    apply prod_congr rfl
    intro i hi
    have h : i+1 ≤ ⌊A⌋₊ := (mem_range.mp hi).trans_le hMfloor
    have ha : (i:ℝ)+1 ≤ A := by exact_mod_cast (Nat.le_floor_iff hA).1 h
    exact max_eq_right ((le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using ha))
  rw [hset, prod_div_distrib]
  have hfact : (∏ i ∈ range M, ((i:ℝ)+1)) = (M.factorial:ℝ) := by
    exact_mod_cast prod_range_add_one_eq_factorial M
  rw [hfact, prod_const, card_range]
  exact Real.pow_div_factorial_le_exp A hA M

theorem resonanceGain {θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700) (N : ℕ)
    (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hhead : s 0 ≤ (107/1000:ℝ)/θ)
    (htail : ∀ i < N, s (i+1) ≤ ((68/100:ℝ)/θ)/((i:ℝ)+1)) :
    (∏ i ∈ range (N+1), s i) ≤ Real.exp ((70/100:ℝ)/θ) := by
  let A : ℝ := (68/100:ℝ)/θ
  let x : ℝ := (2/100:ℝ)/θ
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hheadBound : (107/1000:ℝ)/θ ≤ Real.exp x := by
    have ht : (107/1000:ℝ)/θ ≤ x^2/2 := by
      dsimp [x]
      field_simp
      nlinarith only [hθu]
    exact ht.trans (by simpa using Real.pow_div_factorial_le_exp x hx 2)
  have hprod : (∏ i ∈ range N, s (i+1)) ≤ Real.exp A := by
    calc
      _ ≤ ∏ i ∈ range N, max 1 (A/((i:ℝ)+1)) := by
        apply prod_le_prod₀ (fun i _ => hs (i+1))
        intro i hi
        exact (htail i (mem_range.mp hi)).trans (le_max_right _ _)
      _ ≤ _ := prod_max_div_le_exp (show 0 ≤ A by dsimp [A]; positivity) N
  rw [prod_range_succ']
  calc
    _ ≤ Real.exp A * Real.exp x :=
      mul_le_mul hprod (hhead.trans hheadBound) (hs 0) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [A,x]; ring


end TwoColorWindow
