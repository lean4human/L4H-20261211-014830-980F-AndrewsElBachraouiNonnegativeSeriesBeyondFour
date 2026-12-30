import ResonantWindow

namespace TwoColorWindow

open Finset Complex
open scoped Real

private theorem two_pow_linear {b : ℕ} (hb : 47 ≤ b) :
    (20000/7:ℝ)*((b:ℝ)+2) ≤ (2:ℝ)^b := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction r with
  | zero => norm_num
  | succ r ih =>
    push_cast at ih ⊢
    rw [show 47 + r.succ = (47+r)+1 by omega, pow_succ]
    have h : (0:ℝ) ≤ (r:ℝ) := by positivity
    linarith only [ih,h]

private theorem window_gap {θ : ℝ} (hθ : 0 < θ) (hθu : θ ≤ 1/700) :
    let J := resonantStart θ
    let K := resonantShrinkStart θ
    K ≤ J ∧ (7/100:ℝ) ≤ (((J-K:ℕ):ℝ)+2)*θ ∧ 47 ≤ J-K := by
  let J := resonantStart θ
  let K := resonantShrinkStart θ
  have hJ := (resonantStart_bounds hθ).2
  have hK : (K:ℝ)*θ < (23/100:ℝ)+θ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (23/100:ℝ)/θ by positivity)
    have hh := (mul_lt_mul_iff_left₀ hθ).2 h
    rw [add_mul, div_mul_cancel₀ _ hθ.ne', one_mul] at hh
    exact hh
  have hKJ : K ≤ J := by
    by_contra! hh
    have hcmp : ((J+1:ℕ):ℝ) ≤ (K:ℝ) := by exact_mod_cast hh
    have h := mul_le_mul_of_nonneg_right hcmp hθ.le
    linarith only [h,hJ,hK,hθu]
  have hgap : (7/100:ℝ) ≤ (((J-K:ℕ):ℝ)+2)*θ := by
    rw [Nat.cast_sub hKJ]
    push_cast at hJ
    nlinarith only [hJ,hK]
  refine ⟨hKJ,hgap,?_⟩
  by_contra! hsmall
  have hs : ((J-K:ℕ):ℝ) ≤ 46 := by exact_mod_cast (show J-K ≤ 46 by omega)
  have h := mul_le_mul_of_nonneg_right (show ((J-K:ℕ):ℝ)+2 ≤ 48 by linarith) hθ.le
  nlinarith only [h,hθu,hgap]

private theorem window_damping {θ : ℝ} (hθ : 0 < θ) {b : ℕ}
    (hb : 47 ≤ b) (hg : (7/100:ℝ) ≤ ((b:ℝ)+2)*θ) :
    (20/θ)*(1/2:ℝ)^b ≤ 1/10 := by
  have hp := mul_le_mul_of_nonneg_right (two_pow_linear hb) hθ.le
  have hbig : (200:ℝ) ≤ θ*(2:ℝ)^b := by nlinarith only [hp,hg]
  rw [show (1/2:ℝ) = 2⁻¹ by norm_num, inv_pow,
    show 20/θ*((2:ℝ)^b)⁻¹ = 20/(θ*2^b) by field_simp]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hbig])

private theorem ratio_norm_split (m : ℕ) (z : ℂ) {a b : ℕ} (hab : a ≤ b) :
    ‖ratioProduct m z b‖ = ‖ratioProduct m z a‖ * ∏ i ∈ Ico a b, ‖ratio m z i‖ := by
  simp only [ratioProduct, ← Nat.Ico_zero_eq_range]
  rw [← prod_Ico_consecutive _ (Nat.zero_le a) hab,norm_mul,norm_prod,norm_prod]

theorem resonantTail_control {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hr : θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ (2:ℝ)/m) (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    let J := resonantStart θ
    let T := ratioProduct m z
    (∑' s : ℕ, ‖T (s+(J+1))‖) ≤
      (1/10:ℝ)*(∑ i ∈ range (J+1), ‖T i‖) := by
  let t := (2:ℝ)/m
  let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
  let J := resonantStart θ
  let K := resonantShrinkStart θ
  let T := ratioProduct m z
  obtain ⟨hKJ,hgap,hspread⟩ := window_gap hθ hθu
  obtain ⟨hsum,htail⟩ := resonantTail_norm hm hr hθ hθu htl htu
  change Summable (fun s : ℕ => ‖T (J+s)‖) at hsum
  change (∑' s : ℕ, ‖T (J+s)‖) ≤ 20/θ*‖T J‖ at htail
  have hbound : ‖T J‖ ≤ ‖T K‖*((1/2:ℝ)^(J-K)) := by
    rw [ratio_norm_split m z hKJ]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∏ _i ∈ Ico K J, (1/2:ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi =>
          resonantRatio_shrink hm hr hθ hθu htu (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
      _ = _ := by rw [prod_const, Nat.card_Ico]
  have hexact := hsum.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at hexact
  have hdamp := window_damping hθ hspread hgap
  have hterm : ‖T K‖ ≤ ∑ i ∈ range (J+1), ‖T i‖ :=
    single_le_sum (fun i _ => norm_nonneg (T i)) (mem_range.mpr (by omega))
  change (∑' s : ℕ, ‖T (s+(J+1))‖) ≤ _
  calc
    _ = ∑' s : ℕ, ‖T (J+(s+1))‖ := by
      congr 1
      ext s
      rw [show s+(J+1) = J+(s+1) by omega]
    _ ≤ ∑' s : ℕ, ‖T (J+s)‖ := by
      rw [← hexact]
      exact le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ _ := htail
    _ ≤ (20/θ)*(‖T K‖*((1/2:ℝ)^(J-K))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((20/θ)*((1/2:ℝ)^(J-K)))*‖T K‖ := by ring
    _ ≤ (1/10:ℝ)*‖T K‖ := mul_le_mul_of_nonneg_right hdamp (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by norm_num)

theorem resonantProduct_lower_of_phase {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hr : θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ (2:ℝ)/m) (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2)
    (hphase :
      let t := (2:ℝ)/m
      let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
      ∀ j ≤ resonantStart θ, (1/5:ℝ)*‖ratioProduct m z j‖ ≤ (ratioProduct m z j).re) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    (1/10:ℝ)*4^resonantGainEnd θ ≤ ‖∑' j : ℕ, ratioProduct m z j‖ := by
  let t := (2:ℝ)/m
  let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
  let J := resonantStart θ
  let T := ratioProduct m z
  let b := resonantGainEnd θ
  have hb : b ≤ J := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by norm_num) hθ.le
  have hgain : (4:ℝ)^b ≤ ‖T b‖ := by
    change (4:ℝ)^b ≤ ‖∏ i ∈ range b, ratio m z i‖
    rw [norm_prod]
    calc
      _ = ∏ _i ∈ range b, (4:ℝ) := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun i hi =>
        resonantRatio_gain hm hr hθ hθu htu (mem_range.mp hi))
  have hs := (resonantTail_norm hm hr hθ hθu htl htu).1
  have hs' : Summable (fun i : ℕ => ‖T (i+J)‖) := by
    change Summable (fun i : ℕ => ‖T (J+i)‖) at hs
    simpa only [Nat.add_comm] using hs
  have hsum : Summable (fun i : ℕ => ‖T i‖) := (summable_nat_add_iff J).1 hs'
  have hrest := resonantTail_control hm hr hθ hθu htl htu
  exact (mul_le_mul_of_nonneg_left hgain (by norm_num)).trans
    (alignedPrefix_lower hsum hb hphase hrest)


end TwoColorWindow
