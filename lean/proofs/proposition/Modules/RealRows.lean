import WeightedRows
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons

namespace TwoColorWindow

open scoped Real

private theorem cast_tri (n : ℕ) : (tri n : ℝ) = (n:ℝ)*((n:ℝ)+1)/2 := by
  induction n with
  | zero => norm_num [tri]
  | succ n ih =>
    have ht : tri (n+1) = tri n + (n+1) := by
      unfold tri
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      exact Nat.add_comm _ _
    rw [ht, Nat.cast_add, ih]
    push_cast
    ring

private noncomputable def realPsi (r : ℝ) : ℝ := ∑' n : ℕ, r^tri n

theorem realPsi_sq_le {t : ℝ} (ht : 0 < t) (hts : t ≤ 1/1000) :
    realPsi (Real.exp (-t)) ^ 2 ≤ 2/t := by
  let g : ℝ → ℝ := fun x => Real.exp (-(t/2)*x^2)
  have hg : AntitoneOn g (Set.Ici 0) := by
    intro a ha b hb hab
    apply Real.exp_le_exp.2
    have h := (sq_le_sq₀ ha hb).2 hab
    exact mul_le_mul_of_nonpos_left h (by linarith)
  have hI : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < t/2)).integrableOn
  have hG := hg.tsum_le_integral hI (fun x _ => (Real.exp_pos _).le)
  have hGs := hg.summable_of_integrableOn_Ioi_zero hI (fun x _ => (Real.exp_pos _).le)
  have hpsi : realPsi (Real.exp (-t)) ≤ ∑' n : ℕ, g n := by
    apply Summable.tsum_le_tsum _ _ hGs
    · intro n
      rw [← Real.exp_nat_mul, cast_tri]
      dsimp only [g]
      apply Real.exp_le_exp.2
      nlinarith only [mul_nonneg ht.le (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    · apply hGs.of_nonneg_of_le (fun _ => by positivity)
      intro n
      rw [← Real.exp_nat_mul, cast_tri]
      dsimp only [g]
      apply Real.exp_le_exp.2
      nlinarith only [mul_nonneg ht.le (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  have hP : realPsi (Real.exp (-t)) ≤ 1 + √(π/(t/2))/2 := by
    apply hpsi.trans
    simpa only [g, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, Real.exp_zero,
      integral_gaussian_Ioi] using hG
  have hd : 0 ≤ π/(t/2) := by positivity
  have hu : √t ≤ 1/20 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt ht.le]
    linarith
  have hscale : (√(π/(t/2))/2)*√t = √(2*π)/2 := by
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul hd]
    congr 2
    field_simp
  have hpi : √(2*π)/2 ≤ 13/10 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [div_pow, Real.sq_sqrt (by positivity)]
    linarith only [Real.pi_lt_d2]
  have hsmall : realPsi (Real.exp (-t))*√t ≤ 27/20 := by
    have h := mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg t)
    rw [add_mul, one_mul, hscale] at h
    linarith
  have hnn : 0 ≤ realPsi (Real.exp (-t)) := tsum_nonneg fun _ => by positivity
  have hs := (sq_le_sq₀ (mul_nonneg hnn (Real.sqrt_nonneg _))
    (by norm_num : (0:ℝ) ≤ 27/20)).2 hsmall
  rw [mul_pow, Real.sq_sqrt ht.le] at hs
  exact (le_div_iff₀ ht).2 (hs.trans (by norm_num))

private theorem realRatio {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (j : ℕ) :
    let q := (1-r^(2*j+1))^2/((1-r^(2*j+2))*(1-r^(2*j+4)))
    0 ≤ q ∧ q ≤ 1 := by
  dsimp only
  have h (d : ℕ) (hd : d ≠ 0) : 0 < 1-r^d :=
    sub_pos.2 (pow_lt_one₀ hr hr₁ hd)
  have hL : 1-r^(2*j+1) ≤ 1-r^(2*j+2) := by
    have := pow_le_pow_of_le_one hr hr₁.le (show 2*j+1 ≤ 2*j+2 by omega)
    linarith
  have hR : 1-r^(2*j+1) ≤ 1-r^(2*j+4) := by
    have := pow_le_pow_of_le_one hr hr₁.le (show 2*j+1 ≤ 2*j+4 by omega)
    linarith
  have hpos := mul_pos (h (2*j+2) (by omega)) (h (2*j+4) (by omega))
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, (div_le_iff₀ hpos).2 ?_⟩
  rw [one_mul, pow_two]
  exact mul_le_mul hL hR (h (2*j+1) (by omega)).le (h (2*j+2) (by omega)).le

theorem realRowBound {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (j : ℕ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ realPsi r ^ 2/(1-r^2) ∧ seriesAt (r:ℂ) (row j) = (s:ℂ) := by
  have hz : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr] using hr₁
  induction j with
  | zero =>
    refine ⟨realPsi r ^ 2/(1-r^2), div_nonneg (sq_nonneg _)
      (sub_nonneg.2 (pow_le_one₀ hr hr₁.le)), le_rfl, ?_⟩
    rw [seriesAt_row_zero hz, realPsi]
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_tsum]
  | succ j ih =>
    obtain ⟨s, hs, hsle, he⟩ := ih
    let q := (1-r^(2*j+1))^2/((1-r^(2*j+2))*(1-r^(2*j+4)))
    have hq : 0 ≤ q ∧ q ≤ 1 := realRatio hr hr₁ j
    refine ⟨q*s, mul_nonneg hq.1 hs, (mul_le_of_le_one_left hs hq.2).trans hsle, ?_⟩
    rw [seriesAt_row_succ hz (absAt_row_zero hz), he]
    push_cast [q]
    rfl

theorem realRowSum_le {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (rowSum m (r:ℂ)).re ≤ (realPsi r ^ 2/(1-r^2)) / (1-r^(2*m)) := by
  let A := realPsi r ^ 2/(1-r^2)
  let q := r^(2*m)
  have hz : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr] using hr₁
  have hq : q < 1 := pow_lt_one₀ hr hr₁ (by omega)
  have hq₀ : 0 ≤ q := pow_nonneg hr _
  let W := rowWeight m (r:ℂ)
  change (∑' j, W j).re ≤ A/(1-q)
  have hs : Summable W := (rowWeight_norm_summable hm hz).of_norm
  rw [Complex.re_tsum hs]
  have hreal (j : ℕ) : (W j).re ≤ q^j*A := by
    obtain ⟨x,_,h,Aeq⟩ := realRowBound hr hr₁ j
    change (((r:ℂ)^(2*m))^j * seriesAt (r:ℂ) (row j)).re ≤ q^j*A
    rw [Aeq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hq₀ j)
  have hsr : Summable (fun j => (W j).re) := hs.map Complex.reCLM Complex.reCLM.continuous
  calc
    _ ≤ ∑' j, q^j*A := hsr.tsum_le_tsum hreal
      ((summable_geometric_of_lt_one hq₀ hq).mul_right A)
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hq₀ hq, div_eq_mul_inv, mul_comm]

theorem resonantRealBound {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (hts : t ≤ 1/1000) (hMt : (2*(m:ℝ))*t = 4) :
    (rowSum m (Real.exp (-t):ℂ)).re ≤ 4/t^2 := by
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := by
    change Real.exp (-t) < 1
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos ht)
  have hq : r^(2*m) = Real.exp (-4) := by
    change (Real.exp (-t))^(2*m) = _
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    linear_combination -hMt
  have hc : Real.exp (-4) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith only [Real.add_one_le_exp 4])
  have hr₂ : t ≤ 1-r^2 := by
    have h : 1+2*t ≤ Real.exp (2*t) := by linarith only [Real.add_one_le_exp (2*t)]
    have hd : Real.exp (-(2*t)) ≤ 1/(1+2*t) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h
    have hsq : r^2 = Real.exp (-(2*t)) := by
      unfold r
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    have he : t ≤ 1-1/(1+2*t) := by
      rw [le_sub_comm]
      apply (div_le_iff₀ (by positivity : 0 < 1+2*t)).2
      nlinarith only [mul_le_mul_of_nonneg_left hts ht.le, ht.le]
    rw [hsq]
    linarith only [he,hd]
  have h1 := realRowSum_le hm hr.le hr₁
  change (rowSum m (r:ℂ)).re ≤ _
  apply h1.trans
  rw [hq]
  have ha : 0 < 1-r^2 := ht.trans_le hr₂
  have hd : 0 < 1-Real.exp (-4) := by linarith only [hc]
  have hdiv : realPsi r^2/(1-r^2) ≤ (2/t)/t := by
    calc
      _ ≤ (2/t)/(1-r^2) := div_le_div_of_nonneg_right (realPsi_sq_le ht hts) ha.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ht hr₂
  calc
    _ ≤ ((2/t)/t)/(1-Real.exp (-4)) := div_le_div_of_nonneg_right hdiv hd.le
    _ ≤ ((2/t)/t)/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = _ := by ring


end TwoColorWindow
