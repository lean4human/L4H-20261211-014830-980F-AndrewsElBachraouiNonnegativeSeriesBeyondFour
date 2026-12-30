-- trureturing-ref: 55d36ff2296d60ddbc0f469e4987920015f5d1a3
import Target
import ResonantPhase
import Finite501To1000
import FiniteDenseCertificate
import FiniteUniformWindows
import PackedFixedCoefficients

open TwoColorWindow

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have htarget : wishpool_target_prop ↔ ∃ m : ℕ, 4 < m ∧ ∀ n : ℕ, 0 ≤ actual m n := by rfl
  rw [htarget]
  rintro ⟨m,hm,h⟩
  have hw : ∃ n : ℕ, actual m n < 0 := by
    by_cases hmLarge : 1000000 ≤ m
    · simpa only [fastComputed_eq, computed_eq_actual] using allLargeMultiplicitiesNegative m hmLarge
    by_cases hmCompact : 3582 ≤ m
    · exact compactIntervalNegative
        packedValue7163 packedValue7177 packedValue7696
        packedValue8599 packedValue10963 packedValue17085
        packedValue37925 packedValue150336 packedValue194223
        m hmCompact (by omega)
    by_cases hmFixed : 1001 ≤ m
    · exact denseIntervalNegative m hmFixed (by omega) packedValue1995
    · exact Finite501To1000.through m (by omega) (by omega)
  obtain ⟨n,hn⟩ := hw
  exact (not_lt_of_ge (h n)) hn
