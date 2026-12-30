import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

namespace TwoColorWindow

open Finset

theorem orderedDistance_lower {N : ℕ} (points : Fin N → ℤ)
    (hinj : Function.Injective points) {θ center : ℝ} (hθ : 0 < θ)
    (hmono : Monotone fun i : Fin N => |(points i:ℝ)*θ-center|)
    (i : Fin N) : (i.val:ℝ)*θ/2 ≤ |(points i:ℝ)*θ-center| := by
  let d := |(points i:ℝ)*θ-center|
  let a := (center-d)/θ
  let b := (center+d)/θ
  let f : Fin (i.val+1) → ℤ := fun k => points ⟨k.val, k.isLt.trans_le i.isLt⟩
  have hf : Function.Injective f := by
    intro k l e
    exact Fin.ext (congrArg (@Fin.val N) (hinj e))
  have hmem (k : Fin (i.val+1)) : f k ∈ Icc ⌈a⌉ ⌊b⌋ := by
    have hk := hmono (show ((⟨k.val,k.isLt.trans_le i.isLt⟩ : Fin N)) ≤ i by
      exact Nat.lt_succ_iff.mp k.isLt)
    change |(f k:ℝ)*θ-center| ≤ d at hk
    obtain ⟨hl,hr⟩ := abs_le.mp hk
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    refine ⟨(div_le_iff₀ hθ).2 ?_, (le_div_iff₀ hθ).2 ?_⟩
    · linarith
    · linarith
  have hsub : (univ.image f) ⊆ Icc ⌈a⌉ ⌊b⌋ := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact hmem k
  have hn : ⌈a⌉ ≤ ⌊b⌋ := (mem_Icc.mp (hmem ⟨i.val, Nat.lt_succ_self _⟩)).1.trans
    (mem_Icc.mp (hmem ⟨i.val, Nat.lt_succ_self _⟩)).2
  have hc : i.val+1 ≤ (Icc ⌈a⌉ ⌊b⌋).card := by
    simpa only [card_image_of_injective _ hf, card_univ, Fintype.card_fin] using card_le_card hsub
  have hcZ : (i.val:ℤ)+1 ≤ ((Icc ⌈a⌉ ⌊b⌋).card:ℤ) := by exact_mod_cast hc
  rw [Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ (show ⌈a⌉ ≤ ⌊b⌋+1 by omega)] at hcZ
  have hcR : (i.val:ℝ)+1 ≤ ((⌊b⌋:ℤ):ℝ)+1-((⌈a⌉:ℤ):ℝ) := by exact_mod_cast hcZ
  have ha : a ≤ ((⌈a⌉:ℤ):ℝ) := Int.le_ceil a
  have hb : ((⌊b⌋:ℤ):ℝ) ≤ b := Int.floor_le b
  have hl : (i.val:ℝ) ≤ b-a := by linarith only [hcR,ha,hb]
  have heq : b-a = 2*d/θ := by dsimp [a,b]; ring
  rw [heq] at hl
  have hx := (le_div_iff₀ hθ).1 hl
  change (i.val:ℝ)*θ/2 ≤ d
  linarith only [hx]


end TwoColorWindow
