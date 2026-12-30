import FastWindow

namespace TwoColorWindow

open PowerSeries Finset
open scoped BigOperators

noncomputable def row (j : ℕ) : Series :=
  PowerSeries.mk (fun n => coeff n (part j (n+1)))

theorem coeff_row (j n h : ℕ) (hn : n+1 ≤ h) :
    coeff n (row j) = coeff n (part j h) := by
  rw [row, coeff_mk, coeff_part_trailing n j h hn]

private theorem block_shift (j i : ℕ) : block (j+1) i = block j (i+1) := by
  unfold block
  rw [show 2*(j+1)+2+2*i = 2*j+2+2*(i+1) by omega,
    show 2*(j+1)+4+2*i = 2*j+4+2*(i+1) by omega,
    show 2*(j+1)+1+2*i = 2*j+1+2*(i+1) by omega]

theorem row_step (j : ℕ) : row j = block j 0 * row (j+1) := by
  ext n
  rw [coeff_row j n (n+2) (by omega)]
  have hp : part j (n+2) = block j 0 * part (j+1) (n+1) := by
    unfold part
    rw [Finset.prod_range_succ']
    rw [mul_comm (block j 0)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (block_shift j i).symm
  rw [hp, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpn : p.2 ≤ n := by
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  rw [coeff_row (j+1) p.2 (n+1) (by omega)]

theorem row_ratio (j : ℕ) :
    (1 - X ^ (2*j+2)) * (1 - X ^ (2*j+4)) * row (j+1) =
      (1 - X ^ (2*j+1)) ^ 2 * row j := by
  nth_rw 1 [row_step j]
  unfold block
  simp only [Nat.mul_zero, Nat.add_zero]
  have hc : geom (2*j+1) ^ 2 * (1 - X ^ (2*j+1)) ^ 2 = 1 := by
    rw [← mul_pow, geom_cancel _ (by omega : 0 < 2*j+1), one_pow]
  calc
    _ = (1 - X ^ (2*j+2)) * (1 - X ^ (2*j+4)) * row (j+1) *
        (geom (2*j+1)^2 * (1 - X ^ (2*j+1))^2) := by rw [hc, mul_one]
    _ = _ := by ring

theorem actual_eq_three (m c : ℕ) (_hm : 0 < m) (hc : c < 2*m) :
    actual m (5*m+c) = coeff (4*m+c) (row 0) +
      coeff (2*m+c) (row 1) + coeff c (row 2) := by
  unfold actual
  rw [map_sum]
  have hsub : range 3 ⊆ range (5*m+c+1) := by
    intro i hi
    simp only [mem_range] at *
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [coeff_X_pow_mul', Nat.reduceMul, Nat.reduceAdd]
    rw [ite_eq_left (by omega : m*1 ≤ 5*m+c),
      ite_eq_left (by omega : m*3 ≤ 5*m+c),
      ite_eq_left (by omega : m*5 ≤ 5*m+c)]
    rw [show 5*m+c-m*1 = 4*m+c by omega, show 5*m+c-m*3 = 2*m+c by omega,
      show 5*m+c-m*5 = c by omega]
    rw [coeff_row 0 _ (5*m+c+1) (by omega), coeff_row 1 _ (5*m+c+1) (by omega),
      coeff_row 2 _ (5*m+c+1) (by omega)]
  · intro j hIn hOut
    simp only [mem_range, not_lt] at hOut
    rw [coeff_X_pow_mul', ite_eq_right]
    intro bad
    have greater : m*7 ≤ m*(2*j+1) := Nat.mul_le_mul_left _ (by omega)
    omega


end TwoColorWindow
