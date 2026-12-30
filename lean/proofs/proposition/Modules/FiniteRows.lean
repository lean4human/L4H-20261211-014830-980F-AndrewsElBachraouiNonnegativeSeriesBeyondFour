import FiniteBaseBinary
import RowRecurrence

namespace TwoColorWindow

open Finset PowerSeries

def rowTransition (rows : ℕ → ℕ → ℤ) (j n : ℕ) : ℤ :=
  rows j n - 2*back (rows j) (2*j+1) n + back (rows j) (2*j+1+(2*j+1)) n
    + back (rows (j+1)) (2*j+2) n + back (rows (j+1)) (2*j+4) n
    - back (rows (j+1)) (2*j+2+(2*j+4)) n

theorem coefficientTable_eq
    (rows : ℕ → ℕ → ℤ) (caps : ℕ → ℕ) (J : ℕ)
    (hbase : ∀ n ≤ caps 0, rows 0 n = binaryBase n)
    (hcap : ∀ j < J, caps (j+1) ≤ caps j)
    (hrows : ∀ j < J, ∀ n ≤ caps (j+1), rows (j+1) n = rowTransition rows j n) :
    ∀ j ≤ J, ∀ n ≤ caps j, rows j n = coeff n (row j) := by
  intro j
  induction j with
  | zero => exact fun _ n hn => (hbase n hn).trans (binaryBase_eq n)
  | succ j ih =>
    intro hj
    have hj' : j < J := by omega
    exact row_recurrence_unique j (caps (j+1)) (rows j) (rows (j+1))
      (fun n hn => ih (by omega) n (hn.trans (hcap j hj')))
      (hrows j hj')

def activeRows (m n : ℕ) : ℕ := (n/m+1)/2

private theorem activeRows_iff {m n j : ℕ} (hm : 0 < m) :
    j < activeRows m n ↔ m*(2*j+1) ≤ n := by
  have h : 2*j+1 ≤ n/m ↔ (2*j+1)*m ≤ n := Nat.le_div_iff_mul_le hm
  rw [Nat.mul_comm (2*j+1) m] at h
  unfold activeRows
  omega

def sumInitial (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => sumInitial f k + f k

private theorem sumInitial_eq (f : ℕ → ℤ) (k : ℕ) :
    sumInitial f k = ∑ j ∈ range k, f j := by
  induction k with
  | zero => simp [sumInitial]
  | succ k ih => rw [sumInitial, sum_range_succ, ih]

def checkedCoefficient (rows : ℕ → ℕ → ℤ) (m n : ℕ) : ℤ :=
  sumInitial (fun j => rows j (n-m*(2*j+1))) (activeRows m n)

theorem checkedCoefficient_eq (rows : ℕ → ℕ → ℤ) (m n : ℕ) (hm : 0 < m)
    (hrows : ∀ j < activeRows m n, rows j (n-m*(2*j+1)) = coeff (n-m*(2*j+1)) (row j)) :
    checkedCoefficient rows m n = actual m n := by
  rw [checkedCoefficient, sumInitial_eq, actual, map_sum]
  have hl : activeRows m n ≤ n+1 := by
    have hdiv := Nat.div_le_self n m
    unfold activeRows
    omega
  rw [← sum_subset (range_subset_range.mpr hl)]
  · apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hshift := (activeRows_iff hm).mp hj'
    rw [coeff_X_pow_mul', ite_eq_left hshift, hrows j hj']
    exact coeff_row j (n-m*(2*j+1)) (n+1) (by omega)
  · intro j _ hj
    rw [coeff_X_pow_mul', ite_eq_right]
    exact mt (activeRows_iff hm).mpr (mt mem_range.mpr hj)

def rangeCheck (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | len+1 => p start && rangeCheck p (start+1) len

theorem rangeCheck_at {p : ℕ → Bool} {start len n : ℕ}
    (h : rangeCheck p start len = true) (hl : start ≤ n) (hr : n < start+len) :
    p n = true := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    rw [rangeCheck, Bool.and_eq_true] at h
    by_cases hn : n = start
    · simpa [hn] using h.1
    · exact ih h.2 (by omega) (by omega)


end TwoColorWindow
