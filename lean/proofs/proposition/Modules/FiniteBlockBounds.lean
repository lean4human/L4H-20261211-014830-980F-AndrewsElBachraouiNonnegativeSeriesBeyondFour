import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwoColorWindow

def positivePart (a : ℤ) : ℤ := max a 0

private theorem positivePart_bounds (a s : ℤ) (hs : 0 ≤ s) :
    0 ≤ positivePart (a-s) ∧ positivePart (a-s) ≤ positivePart a ∧
      positivePart a-positivePart (a-s) ≤ s := by
  unfold positivePart
  omega

private theorem positivePart_step (a d : ℤ) (hd : 0 ≤ d) :
    positivePart (a-d) = positivePart (positivePart a-d) := by
  unfold positivePart
  omega

private def squareGap (a d : ℤ) : ℤ :=
  positivePart a ^ 2 - positivePart (a-d) ^ 2

theorem squareGap_control (a d s : ℤ) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    0 ≤ squareGap a d - squareGap (a-s) d ∧
      squareGap a d - squareGap (a-s) d ≤ 2*d*s := by
  unfold squareGap
  rw [positivePart_step a d hd, positivePart_step (a-s) d hd]
  obtain ⟨hc,hca,hstep⟩ := positivePart_bounds a s hs
  let A := positivePart a
  let C := positivePart (a-s)
  change 0 ≤ (A^2-(positivePart (A-d))^2) - (C^2-(positivePart (C-d))^2) ∧
    (A^2-(positivePart (A-d))^2) - (C^2-(positivePart (C-d))^2) ≤ 2*d*s
  change 0 ≤ C at hc
  change C ≤ A at hca
  change A-C ≤ s at hstep
  have hA : 0 ≤ A := hc.trans hca
  have hstep' := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2*d by omega)
  by_cases ha : A ≤ d
  · have hcd : C ≤ d := hca.trans ha
    have hgap := mul_nonneg (show 0 ≤ A-C by omega) (show 0 ≤ A+C by omega)
    have hcap := mul_nonneg (show 0 ≤ A-C by omega) (show 0 ≤ 2*d-A-C by omega)
    simp only [positivePart, max_eq_right (show A-d ≤ 0 by omega),
      max_eq_right (show C-d ≤ 0 by omega)]
    constructor <;> nlinarith only [hgap,hcap,hstep']
  · by_cases hdc : d ≤ C
    · have hgap := mul_nonneg hd (show 0 ≤ A-C by omega)
      simp only [positivePart, max_eq_left (show 0 ≤ A-d by omega),
        max_eq_left (show 0 ≤ C-d by omega)]
      constructor <;> nlinarith only [hgap,hstep']
    · have h₁ := mul_nonneg hd (show 0 ≤ A-d by omega)
      have h₂ := mul_nonneg (show 0 ≤ d-C by omega) (show 0 ≤ d+C by omega)
      have h₃ := sq_nonneg (d-C)
      simp only [positivePart, max_eq_left (show 0 ≤ A-d by omega),
        max_eq_right (show C-d ≤ 0 by omega)]
      constructor <;> nlinarith only [h₁,h₂,h₃,hstep']

theorem squareGap_short (a d R : ℤ) (ha : a ≤ R) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    0 ≤ squareGap a d ∧ squareGap a d ≤ 2*d*R := by
  let A := positivePart a
  let B := positivePart (a-d)
  have hB : 0 ≤ B := le_max_right _ _
  have hBA : B ≤ A := (positivePart_bounds a d hd).2.1
  have hAB : A-B ≤ d := (positivePart_bounds a d hd).2.2
  have hAR : A ≤ R := max_le ha hR
  have hABR : A+B ≤ 2*R := by omega
  have hABS : 0 ≤ A+B := by omega
  have hgap : 0 ≤ A-B := by omega
  have hup := mul_le_mul hAB hABR hABS hd
  have hlo := mul_nonneg hgap hABS
  change 0 ≤ A^2-B^2 ∧ A^2-B^2 ≤ 2*d*R
  constructor <;> nlinarith only [hup,hlo]

private def linearGap (a d : ℤ) : ℤ :=
  positivePart a - positivePart (a-d)

private theorem linearGap_eq (a d : ℤ) (hd : 0 ≤ d) :
    linearGap a d = min (positivePart a) d := by
  unfold linearGap positivePart
  omega

private theorem linearGap_control (a d s : ℤ) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    0 ≤ linearGap a d - linearGap (a-s) d ∧ linearGap a d - linearGap (a-s) d ≤ d := by
  rw [linearGap_eq a d hd,linearGap_eq (a-s) d hd]
  obtain ⟨h₀,h₁,_⟩ := positivePart_bounds a s hs
  omega

private theorem linearGap_short (a d : ℤ) (hd : 0 ≤ d) :
    0 ≤ linearGap a d ∧ linearGap a d ≤ d := by
  rw [linearGap_eq a d hd]
  have ha : 0 ≤ positivePart a := le_max_right _ _
  omega

def blockLane (f : ℤ → ℤ) (a d s : ℤ) : ℤ :=
  f a-f (a-d)-f (a-s)+f (a-s-d-2)

theorem squareLane_bound (a d s R : ℤ) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hR : 0 ≤ R) (ha : a ≤ R) :
    |blockLane (fun k => positivePart k^2) a d s| ≤ max (2*d*s) (4*R) := by
  have he : blockLane (fun k => positivePart k^2) a d s =
      squareGap a d-squareGap (a-s) d-squareGap (a-s-d) 2 := by
    unfold blockLane squareGap
    ring
  obtain ⟨h₁,h₂⟩ := squareGap_control a d s hd hs
  obtain ⟨h₃,h₄⟩ := squareGap_short (a-s-d) 2 R (by omega) (by decide) hR
  rw [he,abs_le]
  omega

theorem linearLane_bound (a d s : ℤ) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    |blockLane positivePart a d s| ≤ max d 2 := by
  have he : blockLane positivePart a d s =
      linearGap a d-linearGap (a-s) d-linearGap (a-s-d) 2 := by
    unfold blockLane linearGap
    ring
  obtain ⟨h₁,h₂⟩ := linearGap_control a d s hd hs
  obtain ⟨h₃,h₄⟩ := linearGap_short (a-s-d) 2 (by decide)
  rw [he,abs_le]
  omega


end TwoColorWindow
