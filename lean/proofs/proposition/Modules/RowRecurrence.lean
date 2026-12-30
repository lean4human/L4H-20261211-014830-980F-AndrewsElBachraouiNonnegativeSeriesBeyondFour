import CoefficientRows

namespace TwoColorWindow

open PowerSeries

def back (a : ℕ → ℤ) (d n : ℕ) : ℤ :=
  if d ≤ n then a (n-d) else 0

theorem row_coeff_recurrence (j n : ℕ) :
    let a : ℕ → ℤ := fun n => coeff n (row j)
    let b : ℕ → ℤ := fun n => coeff n (row (j+1))
    b n = a n - 2*back a (2*j+1) n + back a (2*j+1+(2*j+1)) n
      + back b (2*j+2) n + back b (2*j+4) n - back b (2*j+2+(2*j+4)) n := by
  dsimp only
  let u := 2*j+2
  let v := 2*j+4
  let d := 2*j+1
  let f := row (j+1)
  let g := row j
  have h := row_ratio j
  change ((1-X^u)*(1-X^v))*f = (1-X^d)^2*g at h
  rw [show ((1-X^u)*(1-X^v))*f = f - X^u*f - X^v*f + X^(u+v)*f by rw [pow_add]; ring,
    show (1-X^d)^2*g = g - X^d*g - X^d*g + X^(d+d)*g by rw [pow_add]; ring] at h
  have hc := congrArg (coeff n : Series → ℤ) h
  simp only [map_add, map_sub, coeff_X_pow_mul'] at hc
  change coeff n f = coeff n g - 2*back (fun n => coeff n g) d n +
    back (fun n => coeff n g) (d+d) n + back (fun n => coeff n f) u n +
    back (fun n => coeff n f) v n - back (fun n => coeff n f) (u+v) n
  unfold back
  linarith

theorem row_recurrence_unique (j N : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ n ≤ N, a n = coeff n (row j))
    (hb : ∀ n ≤ N,
      b n = a n - 2*back a (2*j+1) n + back a (2*j+1+(2*j+1)) n
        + back b (2*j+2) n + back b (2*j+4) n - back b (2*j+2+(2*j+4)) n) :
    ∀ n ≤ N, b n = coeff n (row (j+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hbackA (d : ℕ) : back a d n = back (fun k => coeff k (row j)) d n := by
      unfold back
      split
      · rw [ha (n-d) (by omega)]
      · rfl
    have hbackB (d : ℕ) (hd : 0 < d) :
        back b d n = back (fun k => coeff k (row (j+1))) d n := by
      unfold back
      split
      · rw [ih (n-d) (by omega) (by omega)]
      · rfl
    rw [hb n hn, ha n hn, hbackA, hbackA, hbackB _ (by omega),
      hbackB _ (by omega), hbackB _ (by omega)]
    exact (row_coeff_recurrence j n).symm


end TwoColorWindow
