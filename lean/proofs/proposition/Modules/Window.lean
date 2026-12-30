import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace TwoColorWindow

open Finset PowerSeries
open scoped BigOperators

abbrev Series := PowerSeries ℤ

def geom (d : ℕ) : Series := PowerSeries.mk fun t => if d ∣ t then 1 else 0

noncomputable def block (j i : ℕ) : Series :=
  (1 - X ^ (2*j+2+2*i)) * (1 - X ^ (2*j+4+2*i)) * geom (2*j+1+2*i) ^ 2

noncomputable def part (j h : ℕ) : Series := ∏ i ∈ range h, block j i

noncomputable def actual (m n : ℕ) : ℤ :=
  coeff n (∑ j ∈ range (n+1), (X : Series) ^ (m*(2*j+1)) * part j (n+1))

abbrev Window (n : ℕ) := Vector ℤ (n+1)

def get {n : ℕ} (v : Window n) (i : ℕ) : ℤ := v.toArray.getD i 0

def tabulate (n : ℕ) (f : ℕ → ℤ) : Window n := Vector.ofFn fun i => f i

@[simp] theorem get_tabulate (n : ℕ) (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) :
    get (tabulate n f) i = f i := by
  simp [get, tabulate, Array.getD, Nat.not_lt.mpr hi]

def agrees {n : ℕ} (v : Window n) (f : Series) : Prop :=
  ∀ i ≤ n, get v i = coeff i f

def subShift {n : ℕ} (d : ℕ) (v : Window n) : Window n :=
  if d > n then v else
  tabulate n fun k => get v k - if d ≤ k then get v (k - d) else 0

theorem subShift_correct {n d : ℕ} {v : Window n} {f : Series}
    (hv : agrees v f) : agrees (subShift d v) (f * (1 - X ^ d)) := by
  intro k hk
  rw [mul_sub, map_sub, mul_one, coeff_mul_X_pow']
  unfold subShift
  split
  next h =>
    rw [ite_eq_right (by omega : ¬d ≤ k), sub_zero]
    exact hv k hk
  next h =>
    rw [get_tabulate _ _ hk, hv k hk]
    split
    · rw [hv (k-d) (by omega)]
    · rfl

def multiplyGeom {n : ℕ} (d : ℕ) (v : Window n) : Window n :=
  if d > n then v else
  tabulate n fun k => ((List.range (k + 1)).map
    fun i => if d ∣ i then get v (k-i) else 0).sum

theorem multiplyGeom_correct {n d : ℕ} {v : Window n} {f : Series}
    (hv : agrees v f) : agrees (multiplyGeom d v) (geom d * f) := by
  intro k hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => coeff ij.1 (geom d) * coeff ij.2 f) k]
  simp only [geom, coeff_mk, ite_mul, one_mul, zero_mul]
  unfold multiplyGeom
  split
  next h =>
    rw [sum_eq_single 0]
    · simpa using hv k hk
    · intro i hi hi0
      have hid : ¬ d ∣ i := fun hdi => by
        have iU := mem_range.mp hi
        exact (not_le_of_gt (by omega : i < d)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdi)
      simp [hid]
    · simp
  next h =>
    rw [get_tabulate _ _ hk, ← List.sum_toFinset _ (List.nodup_range)]
    simp only [List.toFinset_range]
    apply sum_congr rfl
    intro i hi
    simp only [hv (k-i) (by omega)]

def initial (n : ℕ) : Window n := tabulate n fun i => if i = 0 then 1 else 0

theorem initial_correct (n : ℕ) : agrees (initial n) 1 := by
  intro i hi
  rw [initial, get_tabulate _ _ hi, coeff_one]

def vectorPart (n j : ℕ) : ℕ → Window n
  | 0 => initial n
  | t+1 => multiplyGeom (2*j+1+2*t) (multiplyGeom (2*j+1+2*t)
      (subShift (2*j+4+2*t) (subShift (2*j+2+2*t) (vectorPart n j t))))

theorem vectorPart_correct (n j t : ℕ) : agrees (vectorPart n j t) (part j t) := by
  induction t with
  | zero => simpa [vectorPart, part] using initial_correct n
  | succ t ih =>
    have h := multiplyGeom_correct (d:=2*j+1+2*t) (multiplyGeom_correct (d:=2*j+1+2*t)
      (subShift_correct (d:=2*j+4+2*t) (subShift_correct (d:=2*j+2+2*t) ih)))
    simpa [vectorPart, part, prod_range_succ, block, pow_two, mul_assoc, mul_left_comm, mul_comm]
      using h

def residue (m n j : ℕ) : ℤ :=
  if m*(2*j+1) ≤ n then
    let t := n - m*(2*j+1)
    get (vectorPart t j (t+1)) t
  else 0

theorem vectorPart_trailing (n j t : ℕ) (h : n+1 ≤ t) :
    vectorPart n j t = vectorPart n j (n+1) := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [vectorPart, multiplyGeom, ite_eq_left (by omega),
      multiplyGeom, ite_eq_left (by omega), subShift, ite_eq_left (by omega),
      subShift, ite_eq_left (by omega), ih]

theorem coeff_part_trailing (n j t : ℕ) (h : n+1 ≤ t) :
    coeff n (part j t) = coeff n (part j (n+1)) := by
  rw [← vectorPart_correct n j t n le_rfl,
    ← vectorPart_correct n j (n+1) n le_rfl, vectorPart_trailing n j t h]

def computed (m n : ℕ) : ℤ := ((List.range (n+1)).map (residue m n)).sum

theorem computed_eq_actual (m n : ℕ) : computed m n = actual m n := by
  unfold computed actual
  rw [map_sum, ← List.sum_toFinset _ (List.nodup_range)]
  simp only [List.toFinset_range]
  apply sum_congr rfl
  intro j hj
  rw [residue, coeff_X_pow_mul']
  split
  next h =>
    rw [vectorPart_correct _ _ _ _ le_rfl,
      coeff_part_trailing (n-m*(2*j+1)) j (n+1) (by omega)]
  next h => rfl

end TwoColorWindow

