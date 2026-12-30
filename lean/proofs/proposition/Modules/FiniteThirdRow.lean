import FiniteRowRational

namespace TwoColorWindow

open Finset PowerSeries

private noncomputable def divisorLinear : Series :=
  1-X+X^2-X^3+X^4-X^5+X^6-X^7+X^8-X^9+X^10-X^11

private noncomputable def divisorQuartic : Series := 1+X^4+X^8

private noncomputable def divisorCubic : Series := 1-X^3+X^6-X^9

private noncomputable def rowTwoFactor : Series :=
  divisorLinear^2 * divisorQuartic^2 * divisorCubic

noncomputable def rowTwoNumerator : Series := (1-X^3)*rowTwoFactor

theorem row_two_eq_kernel :
    row 2 = (triSeries*triSeries)*(rowTwoNumerator*geom 12^5) := by
  let A : Series := 1+X
  let B : Series := 1-X^4
  let C : Series := 1+X^3
  let E : Series := 1-X^12
  have hA : A*divisorLinear = E := by dsimp [A,E,divisorLinear]; ring
  have hB : B*divisorQuartic = E := by dsimp [B,E,divisorQuartic]; ring
  have hC : C*divisorCubic = E := by dsimp [C,E,divisorCubic]; ring
  have hD : (A^2*B^2*C)*rowTwoFactor = E^5 := by
    calc
      _ = (A*divisorLinear)^2*(B*divisorQuartic)^2*(C*divisorCubic) := by
          unfold rowTwoFactor
          ring
      _ = _ := by rw [hA,hB,hC]; ring
  have hD' : (A^2*B^2*C)*rowTwoFactor*geom 12^5 = 1 := by
    rw [hD, ← mul_pow, mul_comm E]
    have hh := geom_cancel 12 (by decide)
    change geom 12 * E = 1 at hh
    rw [hh, one_pow]
  have hrow : (A^2*B^2*C)*row 2 = (1-X^3)*(triSeries*triSeries) := row_two_denominator
  calc
    row 2 = ((A^2*B^2*C)*rowTwoFactor*geom 12^5)*row 2 := by rw [hD', one_mul]
    _ = ((A^2*B^2*C)*row 2)*rowTwoFactor*geom 12^5 := by ring
    _ = _ := by rw [hrow]; unfold rowTwoNumerator; ring

private noncomputable def sparseBinomial (p : ℕ) : Series :=
  PowerSeries.mk (fun n => if 12 ∣ n then ((n/12+p).choose p : ℤ) else 0)

private theorem sparseBinomial_step (p : ℕ) :
    sparseBinomial (p+1)*(1-X^12) = sparseBinomial p := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  simp only [sparseBinomial, coeff_mk]
  by_cases hn : 12 ≤ n
  · have hdiv : 12 ∣ n-12 ↔ 12 ∣ n := by
      nth_rw 2 [← Nat.sub_add_cancel hn]
      exact Nat.dvd_add_iff_left (dvd_refl 12)
    rw [ite_eq_left hn]
    simp only [hdiv]
    by_cases hd : 12 ∣ n
    · simp only [hd, ↓reduceIte]
      have hq : (n-12)/12+(p+1) = n/12+p := by omega
      rw [hq]
      have he : n/12+(p+1) = (n/12+p)+1 := by omega
      rw [he, Nat.choose_succ_succ]
      push_cast
      change ((n/12+p).choose p : ℤ) + ((n/12+p).choose (p+1) : ℤ) -
        ((n/12+p).choose (p+1) : ℤ) = ((n/12+p).choose p : ℤ)
      abel
    · simp [hd]
  · rw [ite_eq_right hn, sub_zero]
    by_cases hd : 12 ∣ n
    · have h0 : n = 0 := by
        by_contra h
        exact hn (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
      simp [h0]
    · simp [hd]

theorem geom_twelve_pow_coeff (p n : ℕ) :
    coeff n (geom 12^(p+1)) = if 12 ∣ n then ((n/12+p).choose p : ℤ) else 0 := by
  have heq (p : ℕ) : sparseBinomial p = geom 12^(p+1) := by
    induction p with
    | zero =>
      ext k
      simp [sparseBinomial, geom]
    | succ p ih =>
      have he : (1-X^12)*geom 12 = 1 := by rw [mul_comm]; exact geom_cancel 12 (by decide)
      calc
        sparseBinomial (p+1) = sparseBinomial (p+1)*((1-X^12)*geom 12) := by rw [he, mul_one]
        _ = (sparseBinomial (p+1)*(1-X^12))*geom 12 := by rw [mul_assoc]
        _ = _ := by rw [sparseBinomial_step, ih]; exact (pow_succ _ _).symm
  rw [← heq p, sparseBinomial, coeff_mk]

def numeratorCoefficient (d : ℕ) : ℤ :=
  ((List.toArray [1, -2, 3, -6, 11, -16, 23, -34, 48, -64, 84, -110, 137, -168, 205, -242, 278, -320, 362, -398, 431, -464, 491, -506, 518, -524, 518, -506, 491, -464, 431, -398, 362, -320, 278, -242, 205, -168, 137, -110, 84, -64, 48, -34, 23, -16, 11, -6, 3, -2, 1]) : Array ℤ).getD d 0

theorem rowTwoNumerator_sum :
    rowTwoNumerator = ∑ d ∈ range 51, C (numeratorCoefficient d)*X^d := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change rowTwoNumerator = C (1:ℤ)*X^0 + C (-2:ℤ)*X^1 + C (3:ℤ)*X^2 + C (-6:ℤ)*X^3 +
      C (11:ℤ)*X^4 + C (-16:ℤ)*X^5 + C (23:ℤ)*X^6 + C (-34:ℤ)*X^7 +
      C (48:ℤ)*X^8 + C (-64:ℤ)*X^9 + C (84:ℤ)*X^10 + C (-110:ℤ)*X^11 +
      C (137:ℤ)*X^12 + C (-168:ℤ)*X^13 + C (205:ℤ)*X^14 + C (-242:ℤ)*X^15 +
      C (278:ℤ)*X^16 + C (-320:ℤ)*X^17 + C (362:ℤ)*X^18 + C (-398:ℤ)*X^19 +
      C (431:ℤ)*X^20 + C (-464:ℤ)*X^21 + C (491:ℤ)*X^22 + C (-506:ℤ)*X^23 +
      C (518:ℤ)*X^24 + C (-524:ℤ)*X^25 + C (518:ℤ)*X^26 + C (-506:ℤ)*X^27 +
      C (491:ℤ)*X^28 + C (-464:ℤ)*X^29 + C (431:ℤ)*X^30 + C (-398:ℤ)*X^31 +
      C (362:ℤ)*X^32 + C (-320:ℤ)*X^33 + C (278:ℤ)*X^34 + C (-242:ℤ)*X^35 +
      C (205:ℤ)*X^36 + C (-168:ℤ)*X^37 + C (137:ℤ)*X^38 + C (-110:ℤ)*X^39 +
      C (84:ℤ)*X^40 + C (-64:ℤ)*X^41 + C (48:ℤ)*X^42 + C (-34:ℤ)*X^43 +
      C (23:ℤ)*X^44 + C (-16:ℤ)*X^45 + C (11:ℤ)*X^46 + C (-6:ℤ)*X^47 +
      C (3:ℤ)*X^48 + C (-2:ℤ)*X^49 + C (1:ℤ)*X^50
  unfold rowTwoNumerator rowTwoFactor divisorLinear divisorQuartic divisorCubic
  norm_num
  ring

def kernelTwoCoefficient (n d : ℕ) : ℤ :=
  if d ≤ n ∧ 12 ∣ n-d then numeratorCoefficient d*(((n-d)/12+4).choose 4:ℤ) else 0

theorem coeff_rowTwoKernel (n : ℕ) :
    coeff n (rowTwoNumerator*geom 12^5) = ∑ d ∈ range 51, kernelTwoCoefficient n d := by
  rw [rowTwoNumerator_sum,sum_mul,map_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  unfold kernelTwoCoefficient
  by_cases h : d ≤ n
  · rw [ite_eq_left h, geom_twelve_pow_coeff 4]
    by_cases hd : 12 ∣ n-d <;> simp [h,hd]
  · simp [h]


end TwoColorWindow
