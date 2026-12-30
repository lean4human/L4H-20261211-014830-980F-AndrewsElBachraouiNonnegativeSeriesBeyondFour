import AngularGrid
import AngularFactors
import ResonanceGain

namespace TwoColorWindow

open Finset
open scoped Real

theorem neighborhoodProduct {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) {k N : ℕ} (hk : 1 ≤ k)
    (u : Fin (N+1) → ℕ) (hu : Function.Injective u)
    (hδ : ∀ i, |(u i:ℝ)*θ-(k:ℝ)*π| ≤ π/6)
    (hmono : Monotone (fun i => |(u i:ℝ)*θ-(k:ℝ)*π|)) :
    (∏ i : Fin (N+1), angularFactor t θ (u i)) ≤ Real.exp ((70/100:ℝ)/θ) := by
  let v : ℕ → ℕ := fun i => if h : i < N+1 then u ⟨i,h⟩ else 0
  let s : ℕ → ℝ := fun i => angularFactor t θ (v i)
  have hv (i : ℕ) (hi : i < N+1) : v i = u ⟨i,hi⟩ := dite_eq_left hi
  have hs (i : ℕ) : 0 ≤ s i := div_nonneg (by norm_num)
    ((abs_nonneg _).trans (le_max_left _ _))
  have hhead : s 0 ≤ (107/1000:ℝ)/θ := by
    dsimp only [s]
    rw [hv 0 (by omega)]
    exact angularFactor_near_head hθ htl (u 0) k hk (hδ 0)
  have htail (i : ℕ) (hi : i < N) : s (i+1) ≤ ((68/100:ℝ)/θ)/((i:ℝ)+1) := by
    let x : Fin (N+1) := ⟨i+1, by omega⟩
    have hv' : v (i+1) = u x := hv (i+1) x.isLt
    have hiθ : 0 < ((i:ℝ)+1)*θ/2 := by positivity
    have h' := orderedDistance_lower (fun r => (u r:ℤ)) (by
      intro a b hab
      exact hu (Int.ofNat_inj.mp hab)) hθ hmono x
    have hdist : ((i:ℝ)+1)*θ/2 ≤ |(u x:ℝ)*θ-(k:ℝ)*π| := by
      simpa only [x, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using h'
    dsimp only [s]
    rw [hv']
    apply (angularFactor_near_distance (u x) k (hδ x) (abs_pos.mp (hiθ.trans_le hdist))).trans
    calc
      _ ≤ (34/100:ℝ)/(((i:ℝ)+1)*θ/2) :=
        div_le_div_of_nonneg_left (by norm_num) hiθ hdist
      _ = _ := by
        have hi1 : ((i:ℝ)+1) ≠ 0 := by positivity
        field_simp
        ring
  have he : (∏ i : Fin (N+1), angularFactor t θ (u i)) = ∏ i : Fin (N+1), s i := by
    apply prod_congr rfl
    intro i _
    dsimp only [s]
    rw [hv _ i.isLt]
  rw [he, Fin.prod_univ_eq_prod_range]
  exact resonanceGain hθ hθu N s hs hhead htail


end TwoColorWindow
