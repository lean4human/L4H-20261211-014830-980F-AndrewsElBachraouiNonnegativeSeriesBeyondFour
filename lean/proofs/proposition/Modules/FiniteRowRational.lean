import GaussAt

namespace TwoColorWindow

open PowerSeries

theorem row_one_denominator :
    ((1+X)^2*(1-X^4))*row 1 = triSeries*triSeries := by
  let q : Series := X
  let A := 1-q
  let B := 1+q
  let C := 1-q^4
  let U := triSeries*triSeries
  have hab : A*B = 1-q^2 := by dsimp [A,B]; ring
  have hc : (A*B)*geom 2 = 1 := by
    rw [hab, mul_comm]
    exact geom_cancel 2 (by decide)
  have h := row_ratio 0
  simp only [Nat.mul_zero, Nat.zero_add, pow_one] at h
  change (1-q^2)*C*row 1 = A^2*row 0 at h
  rw [row_zero_eq, ← hab] at h
  have he : A*((B^2*C)*row 1) = A*U := by
    calc
      _ = B*((A*B)*C*row 1) := by ring
      _ = B*(A^2*(U*geom 2)) := by rw [h]
      _ = A*U*((A*B)*geom 2) := by ring
      _ = _ := by rw [hc, mul_one]
  have hA : A ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_mul] at hc
    exact zero_ne_one hc
  exact mul_left_cancel₀ hA he

theorem row_two_denominator :
    ((1+X)^2*(1-X^4)^2*(1+X^3))*row 2 =
      (1-X^3)*(triSeries*triSeries) := by
  let q : Series := X
  let A := 1-q^3
  let B := 1+q^3
  let C := 1-q^4
  let E := (1+q)^2*C
  let U := triSeries*triSeries
  have hab : A*B = 1-q^6 := by dsimp [A,B]; ring
  have h1 := row_one_denominator
  change E*row 1 = U at h1
  have h := row_ratio 1
  change C*(1-q^6)*row 2 = A^2*row 1 at h
  rw [← hab] at h
  have he : A*((E*C*B)*row 2) = A*(A*U) := by
    calc
      _ = E*(C*(A*B)*row 2) := by ring
      _ = E*(A^2*row 1) := by rw [h]
      _ = A*(A*(E*row 1)) := by ring
      _ = _ := by rw [h1]
  have hA : A ≠ 0 := by
    have hh : (A*B)*geom 6 = 1 := by
      rw [hab, mul_comm]
      exact geom_cancel 6 (by decide)
    intro hz
    rw [hz, zero_mul, zero_mul] at hh
    exact zero_ne_one hh
  have hf := mul_left_cancel₀ hA he
  simpa [E,C,B,A,q,pow_two,mul_assoc] using hf


end TwoColorWindow
