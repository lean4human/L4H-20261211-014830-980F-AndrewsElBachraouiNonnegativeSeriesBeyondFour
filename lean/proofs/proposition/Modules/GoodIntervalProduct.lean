import AngularFactors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace TwoColorWindow

open Finset
open scoped Real

private theorem contraction_factor : (426/1000:ℝ) ≤ Real.exp (-(4/5)) := by
  have hE : Real.exp (4/5) ≤ (68/25)/(6/5) := by
    have hx : Real.exp (4/5) * (6/5) ≤ Real.exp 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/5)) (Real.exp_pos (4/5)).le
      rw [← Real.exp_add, show (4/5:ℝ)+1/5 = 1 by norm_num] at h
      linarith only [h]
    exact (le_div_iff₀ (by norm_num)).2 (hx.trans (by linarith only [Real.exp_one_lt_d9]))
  rw [Real.exp_neg, inv_eq_one_div]
  apply (le_div_iff₀ (Real.exp_pos _)).2
  linarith only [hE]

noncomputable def innerGrid (θ a b : ℝ) : Finset ℕ :=
  Ico (⌊a/θ⌋₊+1) ⌊b/θ⌋₊

theorem innerGrid_mem {θ a b : ℝ} (hθ : 0 < θ) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    {l : ℕ} (hl : l ∈ innerGrid θ a b) : a < (l:ℝ)*θ ∧ (l:ℝ)*θ < b := by
  obtain ⟨hlL,hlR⟩ := mem_Ico.mp hl
  have hfloor := Nat.lt_floor_add_one (a/θ)
  have hL : a/θ < (l:ℝ) := hfloor.trans_le (by exact_mod_cast hlL)
  have hR : (l:ℝ) < b/θ := by
    exact (show (l:ℝ) < (⌊b/θ⌋₊:ℝ) by exact_mod_cast hlR).trans_le
      (Nat.floor_le (div_nonneg hb hθ.le))
  exact ⟨(div_lt_iff₀ hθ).1 hL, (lt_div_iff₀ hθ).1 hR⟩

theorem innerGrid_card_lower {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) :
    (b-a)/θ-2 ≤ ((innerGrid θ a b).card:ℝ) := by
  have hu : (⌊a/θ⌋₊:ℝ) ≤ a/θ := Nat.floor_le (div_nonneg ha hθ.le)
  have hl : b/θ < (⌊b/θ⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  unfold innerGrid
  rw [Nat.card_Ico]
  have hc : (⌊b/θ⌋₊:ℝ) ≤ ((⌊b/θ⌋₊ - (⌊a/θ⌋₊+1):ℕ):ℝ)+(⌊a/θ⌋₊:ℝ)+1 := by
    exact_mod_cast (show ⌊b/θ⌋₊ ≤
      ⌊b/θ⌋₊-(⌊a/θ⌋₊+1)+⌊a/θ⌋₊+1 by omega)
  rw [sub_div]
  linarith only [hu,hl,hc]

theorem goodIntervalProduct (t θ : ℝ) (hθ : 0 < θ) (hθu : θ ≤ 1/700) (k : ℕ) :
    (∏ l ∈ innerGrid θ ((k:ℝ)*π+π/6) ((k:ℝ)*π+5*π/6), angularFactor t θ l) ≤
      Real.exp (- (167/100:ℝ)/θ) := by
  let a := (k:ℝ)*π+π/6
  let b := (k:ℝ)*π+5*π/6
  let G := innerGrid θ a b
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hv (l : ℕ) : 0 ≤ angularFactor t θ l :=
    div_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))
  have hpoint (l : ℕ) (hl : l ∈ G) : angularFactor t θ l ≤ Real.exp (-(4/5)) := by
    obtain ⟨hL,hR⟩ := innerGrid_mem hθ ha hb hl
    apply (angularFactor_between t θ l k ?_ ?_).trans contraction_factor
    · dsimp [a] at hL; linarith
    · dsimp [b] at hR; linarith
  have hc := innerGrid_card_lower (b:=b) hθ ha
  have hlen : b-a = (2*π/3) := by dsimp [a,b]; ring
  rw [hlen] at hc
  have hscaled : 2*π/3 - 2*θ ≤ (G.card:ℝ)*θ := by
    apply (div_le_iff₀ hθ).1
    rwa [sub_div, mul_div_cancel_right₀ _ hθ.ne']
  have hdecay : (167/100:ℝ)/θ ≤ (4/5)*(G.card:ℝ) := by
    apply (div_le_iff₀ hθ).2
    nlinarith only [hscaled,hθu,Real.pi_gt_d2]
  change (∏ l ∈ G, angularFactor t θ l) ≤ _
  calc
    _ ≤ ∏ l ∈ G, Real.exp (-(4/5)) := prod_le_prod₀ (fun l _ => hv l) hpoint
    _ = Real.exp ((G.card:ℝ)*(-(4/5))) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.2
      rw [neg_div]
      linarith only [hdecay]


end TwoColorWindow
