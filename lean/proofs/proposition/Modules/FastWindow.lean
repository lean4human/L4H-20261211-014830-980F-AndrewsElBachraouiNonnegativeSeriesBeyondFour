import Window

namespace TwoColorWindow

open PowerSeries

theorem geom_cancel (d : ℕ) (hd : 0 < d) :
    geom d * (1 - X ^ d) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', geom, coeff_mk, coeff_one]
  by_cases hk : d ≤ k
  · have hn : k ≠ 0 := by omega
    have he : d ∣ k - d ↔ d ∣ k := by
      nth_rw 2 [← Nat.sub_add_cancel hk]
      exact Nat.dvd_add_iff_left (dvd_refl d)
    simp [hk, coeff_mk, he, hn]
  · rw [ite_eq_right hk, sub_zero]
    by_cases h0 : k = 0
    · simp [h0]
    · have hn : ¬ d ∣ k := fun h => hk (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
      simp [h0, hn]

private theorem geom_recurrence (d k : ℕ) (hd : 0 < d) (f : Series) :
    coeff k (geom d * f) = coeff k f +
      (if d ≤ k then coeff (k-d) (geom d * f) else 0) := by
  have h : (geom d * f) * (1 - X ^ d) = f := by
    rw [mul_comm (geom d) f, mul_assoc, geom_cancel d hd, mul_one]
  have hc := congrArg (coeff k) h
  rw [mul_sub, map_sub, mul_one, coeff_mul_X_pow'] at hc
  omega

private def scan (d : ℕ) (a : Array ℤ) : ℕ → Array ℤ
  | 0 => (List.toArray [])
  | k+1 =>
    let prior := scan d a k
    prior.push (a.getD k 0 + if d ≤ k then prior.getD (k-d) 0 else 0)

private theorem scan_size (d : ℕ) (a : Array ℤ) (k : ℕ) : (scan d a k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan, ih]

private theorem scan_correct {n d : ℕ} (hd : 0 < d) {v : Window n} {f : Series}
    (hv : agrees v f) (k : ℕ) (hk : k ≤ n+1) (i : ℕ) (hi : i < k) :
    (scan d v.toArray k).getD i 0 = coeff i (geom d * f) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases h : i < k
    · simp only [scan, Array.getD_eq_getD_getElem?, Array.getElem?_push,
        scan_size, ite_eq_right (show i ≠ k by omega)]
      simpa only [Array.getD_eq_getD_getElem?] using ih (by omega) i h
    · have e : i = k := by omega
      subst i
      have vv : v.toArray.getD k 0 = coeff k f := hv k (by omega)
      have hpush (arr : Array ℤ) (value : ℤ) (hs : arr.size = k) :
          (arr.push value).getD k 0 = value := by
        subst k
        simp [Array.getD]
      rw [scan, hpush _ _ (scan_size _ _ _), vv, geom_recurrence d k hd f]
      split
      · rw [ih (by omega) (k-d) (by omega)]
      · rfl

def fastMultiplyGeom {n : ℕ} (d : ℕ) (v : Window n) : Window n :=
  if d = 0 ∨ d > n then v else ⟨scan d v.toArray (n+1), scan_size _ _ _⟩

theorem fastMultiplyGeom_eq {n : ℕ} (d : ℕ) (v : Window n) (hd : 0 < d) :
    fastMultiplyGeom d v = multiplyGeom d v := by
  have hv : agrees v (PowerSeries.mk (get v)) := fun i _ => by simp [coeff_mk]
  apply Vector.ext
  intro i hi
  have hh : i ≤ n := by omega
  have hget (a : Window n) : get a i = a[i] := by
    simp [get, Array.getD, hh]
  rw [← hget, ← hget, (multiplyGeom_correct hv) i hh]
  unfold fastMultiplyGeom
  split
  next h =>
    have hdn : d > n := by omega
    rw [← (multiplyGeom_correct hv) i hh, multiplyGeom, ite_eq_left hdn]
  next h =>
    exact scan_correct hd hv (n+1) le_rfl i hi

def fastPart (n j : ℕ) : ℕ → Window n
  | 0 => initial n
  | t+1 => fastMultiplyGeom (2*j+1+2*t) (fastMultiplyGeom (2*j+1+2*t)
      (subShift (2*j+4+2*t) (subShift (2*j+2+2*t) (fastPart n j t))))

theorem fastPart_eq (n j t : ℕ) : fastPart n j t = vectorPart n j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [fastPart, vectorPart, ih]
    rw [fastMultiplyGeom_eq _ _ (by omega), fastMultiplyGeom_eq _ _ (by omega)]

def fastResidue (m n j : ℕ) : ℤ :=
  if m*(2*j+1) ≤ n then
    let t := n - m*(2*j+1)
    get (fastPart t j (t+1)) t
  else 0

theorem fastResidue_eq (m n j : ℕ) : fastResidue m n j = residue m n j := by
  simp only [fastResidue, residue, fastPart_eq]

def fastComputed (m n : ℕ) : ℤ := ((List.range (n+1)).map (fastResidue m n)).sum

theorem fastComputed_eq (m n : ℕ) : fastComputed m n = computed m n := by
  simp [fastComputed, computed, funext (fastResidue_eq m n)]


end TwoColorWindow
