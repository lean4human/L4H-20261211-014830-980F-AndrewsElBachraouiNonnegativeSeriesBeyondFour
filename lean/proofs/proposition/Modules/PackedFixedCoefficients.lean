import PackedThirdPolynomial

namespace TwoColorWindow

open PowerSeries

theorem packedValue1995 : coeff 1995 (row 2) = (-167524:ℤ) := by
  rw [← packedThirdCoefficient_eq 1995 (by decide)]
  decide +kernel

theorem packedValue7163 : coeff 7163 (row 2) = (-2857174:ℤ) := by
  rw [← packedThirdCoefficient_eq 7163 (by decide)]
  decide +kernel

theorem packedValue7177 : coeff 7177 (row 2) = (-2977152:ℤ) := by
  rw [← packedThirdCoefficient_eq 7177 (by decide)]
  decide +kernel

theorem packedValue7696 : coeff 7696 (row 2) = (-3419038:ℤ) := by
  rw [← packedThirdCoefficient_eq 7696 (by decide)]
  decide +kernel

theorem packedValue8599 : coeff 8599 (row 2) = (-4434298:ℤ) := by
  rw [← packedThirdCoefficient_eq 8599 (by decide)]
  decide +kernel

theorem packedValue10963 : coeff 10963 (row 2) = (-7620176:ℤ) := by
  rw [← packedThirdCoefficient_eq 10963 (by decide)]
  decide +kernel

theorem packedValue17085 : coeff 17085 (row 2) = (-20461370:ℤ) := by
  rw [← packedThirdCoefficient_eq 17085 (by decide)]
  decide +kernel

theorem packedValue37925 : coeff 37925 (row 2) = (-125692464:ℤ) := by
  rw [← packedThirdCoefficient_eq 37925 (by decide)]
  decide +kernel

theorem packedValue150336 : coeff 150336 (row 2) = (-2778992410:ℤ) := by
  rw [← packedThirdCoefficient_eq 150336 (by decide)]
  decide +kernel

theorem packedValue194223 : coeff 194223 (row 2) = (-4915552616:ℤ) := by
  rw [← packedThirdCoefficient_eq 194223 (by decide)]
  decide +kernel


end TwoColorWindow
