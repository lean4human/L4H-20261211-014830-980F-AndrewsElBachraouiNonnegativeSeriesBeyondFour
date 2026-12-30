import AngularPrefixes
import GeometricBlocks

namespace TwoColorWindow

open Finset
open scoped Real

private theorem exp_block_half {θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700) :
    Real.exp (-(97/100:ℝ)/θ) ≤ 1/2 := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.2 ((div_le_iff₀ hθ).mpr (by linarith))
    _ = (Real.exp 1)⁻¹ := Real.exp_neg _
    _ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he

private theorem angular_nonneg (t θ : ℝ) (i : ℕ) : 0 ≤ angularFactor t θ i :=
  div_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))

/-- Summing the normalized tails costs only one angular block length,
up to a fixed factor, followed by a geometric series for late ratios. -/
theorem angularTailProducts {t θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ t) (J N : ℕ) {Q : ℕ → ℝ} (hQ : ∀ i, 0 ≤ Q i)
    (hstart : ∀ d : ℕ, 1 ≤ d → d ≤ 2 →
      (3/10:ℝ) ≤ ((J+d:ℕ):ℝ)*θ ∧ J+d ≤ angularCut θ 0)
    (hearly : ∀ i < J+N, Q i ≤ angularFactor t θ (i+1)*angularFactor t θ (i+2))
    (hlate : ∀ i, J+N ≤ i → Q i ≤ (1/25:ℝ)) :
    let P (s : ℕ) := ∏ i ∈ Ico J (J+s), Q i
    Summable P ∧ (∑' s : ℕ, P s) ≤ 20/θ := by
  let L := angularBlockLength θ
  let q := Real.exp (-(97/100:ℝ)/θ)
  let P (s : ℕ) := ∏ i ∈ Ico J (J+s), Q i
  let A (s : ℕ) := q^(s/L-2)
  let B (s : ℕ) := if N ≤ s then (1/25:ℝ)^(s-N) else 0
  have hL : 0 < L := by simp [L, angularBlockLength]
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ 1/2 := exp_block_half hθ hθu
  have hq : q < 1 := hq₁.trans_lt (by norm_num)
  have shift (d s : ℕ) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 2) :
      (∏ j ∈ Ico J (J+s), angularFactor t θ (j+d)) ≤ A s := by
    rw [prod_Ico_add', show J+s+d = J+d+s by omega]
    exact angularPrefix_geometric hθ hθu htl (hstart d hd₁ hd₂).1
      (hstart d hd₁ hd₂).2 s
  have early_prefix (s : ℕ) (hs : s ≤ N) : P s ≤ A s := by
    have hp : P s ≤ ∏ i ∈ Ico J (J+s),
        angularFactor t θ (i+1)*angularFactor t θ (i+2) :=
      prod_le_prod₀ (fun i _ => hQ i) (fun i hi =>
        hearly i ((mem_Ico.mp hi).2.trans_le (Nat.add_le_add_left hs J)))
    rw [prod_mul_distrib] at hp
    have h₂ : (∏ j ∈ Ico J (J+s), angularFactor t θ (j+2)) ≤ 1 :=
      (shift 2 s (by decide) (by decide)).trans
        (pow_le_one₀ hq₀ hq.le)
    simpa only [mul_one] using hp.trans
      (mul_le_mul (shift 1 s (by decide) (by decide)) h₂
        (prod_nonneg fun j _ => angular_nonneg _ _ _) (by dsimp [A]; positivity))
  have dom (s : ℕ) : P s ≤ A s+B s := by
    by_cases hs : s ≤ N
    · exact (early_prefix s hs).trans (le_add_of_nonneg_right (by dsimp [B]; split <;> positivity))
    · have hNs : N ≤ s := by omega
      have hp : P s ≤ (1/25:ℝ)^(s-N) := by
        have hprod : (∏ i ∈ Ico (J+N) (J+s), Q i) ≤ (1/25:ℝ)^(s-N) := by
          calc
            _ ≤ ∏ _i ∈ Ico (J+N) (J+s), (1/25:ℝ) :=
              prod_le_prod₀ (fun j _ => hQ j) (fun j hj => hlate _ (mem_Ico.mp hj).1)
            _ = _ := by rw [prod_const, Nat.card_Ico]; congr 1; omega
        dsimp only [P]
        rw [← prod_Ico_consecutive _ (by omega : J ≤ J+N) (by omega : J+N ≤ J+s)]
        have ha : P N ≤ 1 := (early_prefix N le_rfl).trans (pow_le_one₀ hq₀ hq.le)
        simpa only [one_mul] using
          mul_le_mul ha hprod (prod_nonneg fun j _ => hQ j) zero_le_one
      exact hp.trans (by
        rw [show B s = (1/25:ℝ)^(s-N) by simp [B,hNs]]
        exact le_add_of_nonneg_left (by dsimp [A]; positivity))
  have hA := geometricBlocks hL hq₀ hq
  have hgeom : Summable (fun n : ℕ => (1/25:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb_tail (s : ℕ) : B (s+N) = (1/25:ℝ)^s := by simp [B]
  have hB : Summable B :=
    (summable_nat_add_iff N).mp (hgeom.congr (fun s => (hb_tail s).symm))
  have hb_sum : (∑' s, B s) = (25/24:ℝ) := by
    rw [← hB.sum_add_tsum_nat_add N]
    have hfirst : (∑ s ∈ range N, B s) = 0 :=
      sum_eq_zero fun s hs => by simp [B, Nat.not_le_of_lt (mem_range.mp hs)]
    rw [hfirst, zero_add]
    simp_rw [hb_tail]
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25) (by norm_num)]
    norm_num
  have hP : Summable P :=
    (hA.1.add hB).of_nonneg_of_le (fun s => prod_nonneg fun j _ => hQ j) dom
  refine ⟨hP, ?_⟩
  have hrecip : (1-q)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc
    _ ≤ ∑' s, (A s + B s) := hP.tsum_le_tsum dom (hA.1.add hB)
    _ = (L:ℝ)*(2+(1-q)⁻¹)+25/24 := by rw [hA.1.tsum_add hB, hA.2, hb_sum]
    _ ≤ (L:ℝ)*4+25/24 := by gcongr; linarith
    _ ≤ 20/θ := by
      have hL' := angularBlockLength_le hθ
      have hLθ : (L:ℝ)*θ ≤ π+2*θ := by
        have h := mul_le_mul_of_nonneg_right hL' hθ.le
        rw [add_mul, div_mul_cancel₀ _ hθ.ne'] at h
        exact h
      apply (le_div_iff₀ hθ).mpr
      nlinarith only [hLθ,hθu,Real.pi_lt_four]


end TwoColorWindow
