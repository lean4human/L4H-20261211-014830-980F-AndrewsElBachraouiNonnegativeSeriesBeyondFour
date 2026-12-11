import Mathlib

def wishpool_target_prop : Prop :=
  let q : PowerSeries ℤ := PowerSeries.X
  let geom (d : ℕ) : PowerSeries ℤ :=
    PowerSeries.mk fun t => if d ∣ t then 1 else 0
  let cTrunc (k m n : ℕ) : PowerSeries ℤ :=
    Finset.sum (Finset.range (n + 1)) (fun j =>
      q ^ (m * (2 * j + 1)) *
        Finset.prod (Finset.range (n + 1)) (fun i =>
          (1 - q ^ (2 * j + 2 + 2 * i)) *
          (1 - q ^ (2 * j + 2 * k + 2 * i)) *
          geom (2 * j + 1 + 2 * i) ^ 2))
  ∃ m : ℕ, 4 < m ∧ ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (cTrunc 2 m n)
