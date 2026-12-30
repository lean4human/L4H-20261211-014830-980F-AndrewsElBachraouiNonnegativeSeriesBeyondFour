import FiniteRows
import FiniteRowOneBound

namespace TwoColorWindow

open PowerSeries

theorem negative_from_three_rows (m c lowerBound : ℕ) (hm : 0 < m) (hc : c < 2*m)
    (h1 : coeff (2*m+c) (row 1) ≤ ((lowerBound:ℕ):ℤ))
    (h2 : coeff c (row 2) < -((3*(4*m+c)+1+lowerBound:ℕ):ℤ)) :
    actual m (5*m+c) < 0 := by
  rw [actual_eq_three m c hm hc]
  have h0 := row_zero_coeff_upper (4*m+c)
  push_cast at h0 h2
  linarith only [h0,h1,h2]

theorem compactWindow3582 (m : ℕ) (hl : 3582 ≤ m) (hu : m ≤ 3618)
    (hcoeff : coeff 7163 (row 2) = (-2857174:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+7163, negative_from_three_rows m 7163 2749183 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+7163) 120 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow3619 (m : ℕ) (hl : 3619 ≤ m) (hu : m ≤ 3853)
    (hcoeff : coeff 7177 (row 2) = (-2977152:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+7177, negative_from_three_rows m 7177 2838727 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+7177) 122 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow3854 (m : ℕ) (hl : 3854 ≤ m) (hu : m ≤ 4344)
    (hcoeff : coeff 7696 (row 2) = (-3419038:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+7696, negative_from_three_rows m 7696 3324316 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+7696) 128 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow4345 (m : ℕ) (hl : 4345 ≤ m) (hu : m ≤ 5500)
    (hcoeff : coeff 8599 (row 2) = (-4434298:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+8599, negative_from_three_rows m 8599 4287916 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+8599) 140 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow5501 (m : ℕ) (hl : 5501 ≤ m) (hu : m ≤ 8630)
    (hcoeff : coeff 10963 (row 2) = (-7620176:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+10963, negative_from_three_rows m 10963 7418551 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+10963) 168 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow8631 (m : ℕ) (hl : 8631 ≤ m) (hu : m ≤ 19070)
    (hcoeff : coeff 17085 (row 2) = (-20461370:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+17085, negative_from_three_rows m 17085 20034502 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+17085) 235 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow19071 (m : ℕ) (hl : 19071 ≤ m) (hu : m ≤ 75215)
    (hcoeff : coeff 37925 (row 2) = (-125692464:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+37925, negative_from_three_rows m 37925 124067536 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+37925) 434 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow75216 (m : ℕ) (hl : 75216 ≤ m) (hu : m ≤ 673920)
    (hcoeff : coeff 150336 (row 2) = (-2778992410:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+150336, negative_from_three_rows m 150336 2766675007 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+150336) 1224 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactWindow673921 (m : ℕ) (hl : 673921 ≤ m) (hu : m ≤ 999999)
    (hcoeff : coeff 194223 (row 2) = (-4915552616:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+194223, negative_from_three_rows m 194223 4899287527 (by omega) (by omega) ?_ ?_⟩
  · have h := row_one_coeff_upper (2*m+194223) 1482 (by omega) (by decide)
    simpa [rowOneUpperMagnitude] using h
  · rw [hcoeff]
    omega

theorem compactIntervalNegative
    (h7163 : coeff 7163 (row 2) = (-2857174:ℤ))
    (h7177 : coeff 7177 (row 2) = (-2977152:ℤ))
    (h7696 : coeff 7696 (row 2) = (-3419038:ℤ))
    (h8599 : coeff 8599 (row 2) = (-4434298:ℤ))
    (h10963 : coeff 10963 (row 2) = (-7620176:ℤ))
    (h17085 : coeff 17085 (row 2) = (-20461370:ℤ))
    (h37925 : coeff 37925 (row 2) = (-125692464:ℤ))
    (h150336 : coeff 150336 (row 2) = (-2778992410:ℤ))
    (h194223 : coeff 194223 (row 2) = (-4915552616:ℤ))
    (m : ℕ) (hl : 3582 ≤ m) (hu : m < 1000000) : ∃ n : ℕ, actual m n < 0 := by
  by_cases hb3618 : m ≤ 3618
  · exact compactWindow3582 m (by omega) hb3618 h7163
  by_cases hb3853 : m ≤ 3853
  · exact compactWindow3619 m (by omega) hb3853 h7177
  by_cases hb4344 : m ≤ 4344
  · exact compactWindow3854 m (by omega) hb4344 h7696
  by_cases hb5500 : m ≤ 5500
  · exact compactWindow4345 m (by omega) hb5500 h8599
  by_cases hb8630 : m ≤ 8630
  · exact compactWindow5501 m (by omega) hb8630 h10963
  by_cases hb19070 : m ≤ 19070
  · exact compactWindow8631 m (by omega) hb19070 h17085
  by_cases hb75215 : m ≤ 75215
  · exact compactWindow19071 m (by omega) hb75215 h37925
  by_cases hb673920 : m ≤ 673920
  · exact compactWindow75216 m (by omega) hb673920 h150336
  exact compactWindow673921 m (by omega) (by omega) h194223


end TwoColorWindow
