import AngularBlocks
import Mathlib.Algebra.BigOperators.Intervals

namespace TwoColorWindow

open Finset
open scoped Real

noncomputable def angularCut (θ : ℝ) (k : ℕ) : ℕ :=
  ⌈((k:ℝ)*π+π/6)/θ⌉₊

private theorem angularCut_le {θ : ℝ} (hθ : 0 < θ) {k l : ℕ} :
    angularCut θ k ≤ l ↔ (k:ℝ)*π+π/6 ≤ (l:ℝ)*θ := by
  rw [angularCut, Nat.ceil_le, div_le_iff₀ hθ]

private theorem lt_angularCut {θ : ℝ} (hθ : 0 < θ) {k l : ℕ} :
    l < angularCut θ k ↔ (l:ℝ)*θ < (k:ℝ)*π+π/6 := by
  rw [angularCut, Nat.lt_ceil, lt_div_iff₀ hθ]

private theorem cut_mono {θ : ℝ} (hθ : 0 < θ) : Monotone (angularCut θ) := by
  intro a b hab
  have h := (angularCut_le hθ).mp (le_rfl : angularCut θ b ≤ angularCut θ b)
  have hab' : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  apply (angularCut_le hθ).mpr
  linarith [mul_le_mul_of_nonneg_right hab' Real.pi_pos.le]

private theorem factor_nonneg (t θ : ℝ) (i : ℕ) : 0 ≤ angularFactor t θ i :=
  div_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))

private theorem angular_bounds {θ : ℝ} (hθ : 0 < θ) {k u l : ℕ}
    (hu : u ≤ angularCut θ (k+1)) (hl : l ∈ Ico (angularCut θ k) u) :
    (k:ℝ)*π+π/6 ≤ (l:ℝ)*θ ∧ (l:ℝ)*θ ≤ ((k:ℝ)+1)*π+π/6 := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hl
  refine ⟨(angularCut_le hθ).mp ha, ?_⟩
  have h := (lt_angularCut hθ).mp (hb.trans_le hu)
  exact_mod_cast h.le

private theorem middle_into_full {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    innerGrid θ ((k:ℝ)*π+π/6) ((k:ℝ)*π+5*π/6) ⊆
      Ico (angularCut θ k) (angularCut θ (k+1)) := by
  intro l hl
  obtain ⟨ha,hb⟩ := innerGrid_mem hθ (by positivity) (by positivity) hl
  refine mem_Ico.mpr ⟨(angularCut_le hθ).mpr ha.le, (lt_angularCut hθ).mpr ?_⟩
  push_cast
  linarith [Real.pi_pos]

theorem angularBlockPrefix {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) (k u : ℕ) (hu : u ≤ angularCut θ (k+1)) :
    (∏ l ∈ Ico (angularCut θ k) u, angularFactor t θ l) ≤ 1 := by
  let s := Ico (angularCut θ k) u
  let middle := innerGrid θ ((k:ℝ)*π+π/6) ((k:ℝ)*π+5*π/6)
  by_cases hfull : middle ⊆ s
  · exact (angularBlockProduct hθ hθu htl k s
      (fun _ hl => angular_bounds hθ hu hl) hfull).trans
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le))
  · have hpoint (l : ℕ) (hl : l ∈ s) : angularFactor t θ l ≤ 1 := by
      have ha := (angular_bounds hθ hu hl).1
      have hb : (l:ℝ)*θ < (k:ℝ)*π+5*π/6 := by
        by_contra! hc
        apply hfull
        intro j hj
        obtain ⟨hja,hjb⟩ := innerGrid_mem hθ (by positivity) (by positivity) hj
        have hjl : j < l := by
          have hjl' := lt_of_mul_lt_mul_right (hjb.trans_le hc) hθ.le
          exact_mod_cast hjl'
        exact mem_Ico.mpr ⟨(angularCut_le hθ).mpr hja.le,
          hjl.trans (mem_Ico.mp hl).2⟩
      exact (angularFactor_between t θ l k (by linarith) (by linarith)).trans (by norm_num)
    simpa using (prod_le_prod₀ (s := s) (g := fun _ => (1:ℝ))
      (fun l _ => factor_nonneg _ _ l) hpoint)

theorem angularCompletedBlocks {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) (k : ℕ) :
    (∏ l ∈ Ico (angularCut θ 0) (angularCut θ k), angularFactor t θ l) ≤
      (Real.exp (-(97/100:ℝ)/θ))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← prod_Ico_consecutive _ (cut_mono hθ k.zero_le) (cut_mono hθ (Nat.le_succ k)),
      pow_succ]
    exact mul_le_mul ih
      (angularBlockProduct hθ hθu htl k _
        (fun _ hl => angular_bounds hθ le_rfl hl) (middle_into_full hθ k))
      (prod_nonneg fun l _ => factor_nonneg _ _ l) (by positivity)

private theorem angular_factor_initial {t θ : ℝ} {l : ℕ}
    (hl : (3/10:ℝ) ≤ (l:ℝ)*θ) (hu : (l:ℝ)*θ ≤ π/6) :
    angularFactor t θ l ≤ 1 := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ (3/10:ℝ) by linarith [Real.pi_pos])
    (hu.trans (by linarith [Real.pi_pos])) hl
  have hs : (213/1000:ℝ) ≤ Real.sin (3/10) := by
    have hh := Real.sin_ge_sub_cube (show (0:ℝ) ≤ 3/10 by norm_num)
    linarith only [hh]
  have hd : (213/1000:ℝ) ≤ max |Real.sin ((l:ℝ)*θ)| (Real.sinh ((l:ℝ)*t)) :=
    le_max_of_le_left (hs.trans (h.trans (le_abs_self _)))
  have hdpos : 0 < max |Real.sin ((l:ℝ)*θ)| (Real.sinh ((l:ℝ)*t)) :=
    (by norm_num : (0:ℝ) < 213/1000).trans_le hd
  unfold angularFactor
  exact (div_le_one hdpos).mpr hd

private theorem angular_prefix_low {θ t : ℝ} (hθ : 0 < θ) {a v : ℕ}
    (ha : (3/10:ℝ) ≤ (a:ℝ)*θ) (hv : v ≤ angularCut θ 0) :
    (∏ l ∈ Ico a v, angularFactor t θ l) ≤ 1 := by
  have hp (l : ℕ) (hl : l ∈ Ico a v) : angularFactor t θ l ≤ 1 := by
    obtain ⟨hla,hlb⟩ := mem_Ico.mp hl
    have hla' : (a:ℝ) ≤ (l:ℝ) := by exact_mod_cast hla
    exact angular_factor_initial
      (ha.trans (mul_le_mul_of_nonneg_right hla' hθ.le))
      (by
        have h := (lt_angularCut hθ).mp (hlb.trans_le hv)
        simp only [Nat.cast_zero, zero_mul, zero_add] at h
        exact h.le)
  simpa using (prod_le_prod₀ (s := Ico a v) (g := fun _ => (1:ℝ))
      (fun l _ => factor_nonneg _ _ l) hp)

/-- Starting before the first cut, every complete block contracts, and the
remaining initial and terminal pieces each have product at most one. -/
theorem angularPrefix_of_range {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) {a v k : ℕ}
    (ha : (3/10:ℝ) ≤ (a:ℝ)*θ) (haf : a ≤ angularCut θ 0)
    (hk : angularCut θ k ≤ v) (hvk : v < angularCut θ (k+1)) :
    (∏ l ∈ Ico a v, angularFactor t θ l) ≤ (Real.exp (-(97/100:ℝ)/θ))^k := by
  have hf := cut_mono hθ k.zero_le
  rw [← prod_Ico_consecutive _ (haf.trans hf) hk, ← prod_Ico_consecutive _ haf hf]
  have hp := angularBlockPrefix hθ hθu htl k v hvk.le
  have hc := angularCompletedBlocks hθ hθu htl k
  calc
    _ ≤ (1 * Real.exp (-(97/100:ℝ)/θ)^k) * 1 := by
      exact mul_le_mul
        (mul_le_mul (angular_prefix_low hθ ha le_rfl) hc (prod_nonneg fun l _ => factor_nonneg _ _ l) zero_le_one)
        hp (prod_nonneg fun l _ => factor_nonneg _ _ l) (by positivity)
    _ = _ := by ring


/-- A coarse block length avoids floor arithmetic in infinite sums. -/
noncomputable def angularBlockLength (θ : ℝ) : ℕ := ⌈π/θ⌉₊+1

theorem angularBlockLength_le {θ : ℝ} (hθ : 0 < θ) :
    (angularBlockLength θ:ℝ) ≤ π/θ+2 := by
  have h := Nat.ceil_lt_add_one (div_nonneg Real.pi_pos.le hθ.le : 0 ≤ π/θ)
  dsimp [angularBlockLength]
  push_cast
  linarith

private theorem cut_le_length {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    angularCut θ k ≤ (k+1)*angularBlockLength θ := by
  have hceil := Nat.le_ceil (π/θ)
  have hL : π ≤ (angularBlockLength θ:ℝ)*θ := by
    apply (div_le_iff₀ hθ).mp
    exact hceil.trans (by simp [angularBlockLength])
  apply (angularCut_le hθ).mpr
  push_cast
  calc
    _ ≤ ((k:ℝ)+1)*π := by linarith [Real.pi_pos]
    _ ≤ ((k:ℝ)+1)*((angularBlockLength θ:ℝ)*θ) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ = _ := by ring

theorem angularPrefix_geometric {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) {a : ℕ}
    (ha : (3/10:ℝ) ≤ (a:ℝ)*θ) (haf : a ≤ angularCut θ 0) (count : ℕ) :
    (∏ l ∈ Ico a (a+count), angularFactor t θ l) ≤
      (Real.exp (-(97/100:ℝ)/θ))^(count/angularBlockLength θ-2) := by
  let L := angularBlockLength θ
  let v := a+count
  let q := Real.exp (-(97/100:ℝ)/θ)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hqone : q ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
  change (∏ l ∈ Ico a v, angularFactor t θ l) ≤ q^(count/L-2)
  by_cases hl : v < angularCut θ 0
  · have hcount : count < L := by
      have hb := cut_le_length hθ 0
      simp only [zero_add, one_mul] at hb
      exact (Nat.le_add_left count a).trans_lt (hl.trans_le hb)
    rw [Nat.div_eq_of_lt hcount, Nat.zero_sub, pow_zero]
    exact angular_prefix_low hθ ha hl.le
  · have hl' := (angularCut_le hθ).mp (Nat.le_of_not_gt hl)
    have hn : 0 ≤ ((v:ℝ)*θ-π/6)/π := by
      simp only [Nat.cast_zero, zero_mul, zero_add] at hl'
      exact div_nonneg (by linarith) Real.pi_pos.le
    let k := ⌊((v:ℝ)*θ-π/6)/π⌋₊
    have hk : angularCut θ k ≤ v := by
      apply (angularCut_le hθ).mpr
      have h := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le hn)
      linarith
    have hvk : v < angularCut θ (k+1) := by
      apply (lt_angularCut hθ).mpr
      have h := (div_lt_iff₀ Real.pi_pos).mp
        (Nat.lt_floor_add_one (((v:ℝ)*θ-π/6)/π))
      push_cast
      linarith
    have he : count/L-2 ≤ k := by
      by_contra! hc
      have hc' : k+2 ≤ count/L := by omega
      have hcut := cut_le_length hθ (k+1)
      have hmul : (k+1+1)*L ≤ count :=
        (Nat.mul_le_mul_right L hc').trans (Nat.div_mul_le_self _ _)
      exact (not_le_of_gt hvk) (hcut.trans (hmul.trans (Nat.le_add_left count a)))
    exact (angularPrefix_of_range hθ hθu htl ha haf hk hvk).trans
      (pow_le_pow_of_le_one hq hqone he)


end TwoColorWindow
