import GoodIntervalProduct
import NeighborhoodProduct
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

namespace TwoColorWindow

open Finset
open scoped Real

private theorem angularFactor_nonneg (t θ : ℝ) (l : ℕ) :
    0 ≤ angularFactor t θ l :=
  div_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))

/-- Order a finite collection of angles by distance to the resonance, with
the original index breaking ties, before applying the neighborhood bound. -/
theorem neighborhoodProduct_finset {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) {k : ℕ} (hk : 1 ≤ k)
    (indices : Finset ℕ) (hδ : ∀ l ∈ indices, |(l:ℝ)*θ-(k:ℝ)*π| ≤ π/6) :
    (∏ l ∈ indices, angularFactor t θ l) ≤ Real.exp ((70/100:ℝ)/θ) := by
  classical
  let distance (l : ℕ) := |(l:ℝ)*θ-(k:ℝ)*π|
  let key : ℕ ↪ Lex (ℝ × ℕ) :=
    ⟨fun l => toLex (distance l,l), by
      intro u v huv
      exact congrArg (fun e => (ofLex e).2) huv⟩
  let sorted := indices.map key
  by_cases empty : indices = ∅
  · simp [empty, Real.one_le_exp (by positivity : 0 ≤ (70/100:ℝ)/θ)]
  have hc : 0 < sorted.card := by
    dsimp only [sorted]
    rw [card_map, card_pos]
    exact nonempty_iff_ne_empty.mpr empty
  let N := sorted.card - 1
  have hcard : sorted.card = N+1 := by dsimp [N]; omega
  let enumerate := sorted.orderEmbOfFin hcard
  let u (i : Fin (N+1)) : ℕ := (ofLex (enumerate i)).2
  have listed (i : Fin (N+1)) :
      u i ∈ indices ∧ enumerate i = key (u i) := by
    have h : enumerate i ∈ sorted := sorted.orderEmbOfFin_mem hcard i
    obtain ⟨l,hl,he⟩ := mem_map.mp h
    have he' : u i = l := (congrArg (fun e => (ofLex e).2) he).symm
    exact ⟨he' ▸ hl, he'.symm ▸ he.symm⟩
  have hi : Function.Injective u := by
    intro a b hab
    apply enumerate.injective
    rw [(listed a).2, (listed b).2, hab]
  have hmono : Monotone (fun i => distance (u i)) := by
    intro a b hab
    have ho := enumerate.monotone hab
    rw [(listed a).2, (listed b).2] at ho
    change toLex (distance (u a),u a) ≤ toLex (distance (u b),u b) at ho
    rcases Prod.Lex.toLex_le_toLex.mp ho with h | ⟨h,_⟩
    · exact h.le
    · exact h.le
  have hcover {l : ℕ} (hl : l ∈ indices) : ∃ i : Fin (N+1), u i = l := by
    have hm : key l ∈ sorted := mem_map.mpr ⟨l,hl,rfl⟩
    have hr := sorted.range_orderEmbOfFin hcard
    have hh : key l ∈ Set.range enumerate := by
      change key l ∈ Set.range (sorted.orderEmbOfFin hcard)
      rw [hr]
      exact hm
    obtain ⟨i,hi⟩ := hh
    exact ⟨i, congrArg (fun e => (ofLex e).2) hi⟩
  have heq : (∏ i : Fin (N+1), angularFactor t θ (u i)) =
      ∏ l ∈ indices, angularFactor t θ l := by
    refine prod_bij (fun i _ => u i) (fun i _ => (listed i).1)
      (fun _ _ _ _ h => hi h) ?_ (fun _ _ => rfl)
    intro l hl
    obtain ⟨i,hi⟩ := hcover hl
    exact ⟨i, mem_univ _,hi⟩
  rw [← heq]
  exact neighborhoodProduct hθ hθu htl hk u hi
    (fun i => hδ (u i) (listed i).1) hmono

open scoped Classical in
/-- A set of indices between two successive zeros contracts once it
contains the entire interior of the interval away from the zeros. -/
theorem angularBlockProduct {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) (k : ℕ) (indices : Finset ℕ)
    (hinterval : ∀ l ∈ indices,
      (k:ℝ)*π+π/6 ≤ (l:ℝ)*θ ∧ (l:ℝ)*θ ≤ ((k:ℝ)+1)*π+π/6)
    (hfull : innerGrid θ ((k:ℝ)*π+π/6) ((k:ℝ)*π+5*π/6) ⊆ indices) :
    (∏ l ∈ indices, angularFactor t θ l) ≤ Real.exp (-(97/100:ℝ)/θ) := by
  let middle := innerGrid θ ((k:ℝ)*π+π/6) ((k:ℝ)*π+5*π/6)
  let near := (indices \ middle).filter (fun l : ℕ =>
    (k:ℝ)*π+5*π/6 ≤ (l:ℝ)*θ)
  have hpart : near ⊆ indices \ middle := filter_subset _ _
  have hgood (l : ℕ) (hl : l ∈ (indices \ middle) \ near) :
      angularFactor t θ l ≤ 1 := by
    have hM := (mem_sdiff.mp hl).1
    have ha := (hinterval l (mem_sdiff.mp hM).1).1
    have hb : (l:ℝ)*θ < (k:ℝ)*π+5*π/6 := by
      refine lt_of_not_ge ?_
      intro hg
      exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨hM,hg⟩)
    exact (angularFactor_between t θ l k (by linarith) (by linarith)).trans (by norm_num)
  have hleft : (∏ l ∈ (indices \ middle) \ near, angularFactor t θ l) ≤ 1 := by
    simpa using
      (prod_le_prod₀ (s := (indices \ middle) \ near) (g := fun _ => (1 : ℝ))
        (fun l _ => angularFactor_nonneg _ _ _) hgood)
  have hnear : (∏ l ∈ near, angularFactor t θ l) ≤ Real.exp ((70/100:ℝ)/θ) := by
    apply neighborhoodProduct_finset hθ hθu htl (k := k+1) (by omega) near
    intro l hl
    obtain ⟨hs,hb⟩ := mem_filter.mp hl
    have ha := (hinterval l (mem_sdiff.mp hs).1).2
    rw [abs_le]
    push_cast
    constructor <;> linarith
  have hmiddle :
      (∏ l ∈ middle, angularFactor t θ l) ≤ Real.exp (-(167/100:ℝ)/θ) :=
    goodIntervalProduct t θ hθ hθu k
  rw [← prod_sdiff hfull, ← prod_sdiff hpart]
  calc
    _ ≤ (1*Real.exp ((70/100:ℝ)/θ))*Real.exp (-(167/100:ℝ)/θ) :=
      mul_le_mul (mul_le_mul hleft hnear (prod_nonneg fun l _ => angularFactor_nonneg _ _ _)
        zero_le_one) hmiddle (prod_nonneg fun l _ => angularFactor_nonneg _ _ _) (by positivity)
    _ = _ := by rw [one_mul, ← Real.exp_add]; congr 1; ring


end TwoColorWindow
