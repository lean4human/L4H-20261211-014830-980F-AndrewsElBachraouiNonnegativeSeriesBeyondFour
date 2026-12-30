import ResonantLower
import ShortAngles
import PhaseProduct
import AnalyticReduction

namespace TwoColorWindow

open Finset Complex
open scoped Real

private def representsPhase (z : ℂ) (φ : ℝ) : Prop :=
  z = (‖z‖:ℂ) * exp ((φ:ℂ)*I)

private theorem phase_arg (z : ℂ) : representsPhase z (arg z) :=
  (norm_mul_exp_arg_mul_I z).symm

private theorem phase_real {x : ℝ} (hx : 0 ≤ x) : representsPhase (x:ℂ) 0 := by
  simp [representsPhase, abs_of_nonneg hx]

private theorem phase_exp (x y : ℝ) : representsPhase (exp ((x:ℂ)+(y:ℂ)*I)) y := by
  unfold representsPhase
  rw [norm_exp, show ((x:ℂ)+(y:ℂ)*I).re = x by simp, ofReal_exp, exp_add]

private theorem phase_mul {u v : ℂ} {a b : ℝ}
    (hu : representsPhase u a) (hv : representsPhase v b) :
    representsPhase (u*v) (a+b) := by
  unfold representsPhase at *
  calc
    u*v = ((‖u‖:ℂ)*exp ((a:ℂ)*I))*((‖v‖:ℂ)*exp ((b:ℂ)*I)) :=
      congrArg₂ (· * ·) hu hv
    _ = _ := by rw [norm_mul, ofReal_mul, ofReal_add, add_mul, exp_add]; ring

private theorem phase_div {u v : ℂ} {a b : ℝ}
    (hu : representsPhase u a) (hv : representsPhase v b) :
    representsPhase (u/v) (a-b) := by
  unfold representsPhase at *
  calc
    u/v = ((‖u‖:ℂ)*exp ((a:ℂ)*I))/((‖v‖:ℂ)*exp ((b:ℂ)*I)) :=
      congrArg₂ (· / ·) hu hv
    _ = _ := by rw [norm_div, ofReal_div, ofReal_sub, sub_mul, exp_sub, mul_div_mul_comm]

private theorem short_ratio_phase {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hr : θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2) {j : ℕ} (hj : j < resonantStart θ) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    ∃ φ : ℝ, representsPhase (ratio m z j) φ ∧ |φ| ≤ (446/100:ℝ)*θ := by
  let t := (2:ℝ)/m
  let w : ℂ := (t:ℂ)-(θ:ℂ)*I
  let z : ℂ := -exp (-w)
  let a (d : ℝ) := (j:ℝ)+d
  let X (d : ℝ) := a d*t
  let Y (d : ℝ) := a d*θ
  let W (d : ℝ) := ((a d:ℝ):ℂ)*w
  let U := cosh (W (1/2))
  let F : ℂ := 1+((t/θ:ℝ):ℂ)*I
  let S (d : ℝ) := scaledSinh (X d) (Y d)
  let D : ℝ := Y 1*Y 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hjθ : ((j+1:ℕ):ℝ)*θ ≤ 3/10 := by
    have hh : ((j+1:ℕ):ℝ) ≤ (resonantStart θ:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    exact (mul_le_mul_of_nonneg_right hh hθ.le).trans (resonantStart_bounds hθ).1
  have parts (d : ℝ) (hd : 0 < d) (hdU : d ≤ 2) :
      0 < Y d ∧ Y d ≤ 303/1000 ∧ 0 ≤ X d ∧ X d ≤ 1/1000 ∧
        X d ≤ (307/1000:ℝ)*θ ∧ X d ≤ ((101/100:ℝ)*θ)*Y d := by
    have ha : 0 < a d := by unfold a; positivity
    have hY : Y d ≤ 303/1000 := by
      unfold Y a
      push_cast at hjθ
      have hh := mul_le_mul_of_nonneg_right hdU hθ.le
      nlinarith only [hh,hjθ,hθu]
    have hX : X d ≤ ((101/100:ℝ)*θ)*Y d := by
      convert mul_le_mul_of_nonneg_left htu ha.le using 1
      ring
    have hXθ : X d ≤ (307/1000:ℝ)*θ := by
      have h := mul_le_mul_of_nonneg_left hY (show 0 ≤ (101/100:ℝ)*θ by positivity)
      nlinarith only [h,hX,hθ]
    exact ⟨by unfold Y; positivity,hY,by unfold X; positivity,
      by nlinarith only [hXθ,hθu],hXθ,hX⟩
  have coords (d : ℝ) : W d = ((X d:ℝ):ℂ)-((Y d:ℝ):ℂ)*I := by
    dsimp [W,X,Y,w]
    push_cast
    ring
  have hU : |arg U| ≤ (11/100:ℝ)*θ := by
    obtain ⟨hy,hyu,hx,hxu,hxθ,_⟩ := parts (1/2) (by norm_num) (by norm_num)
    rw [show U = cosh (((X (1/2):ℝ):ℂ)-((Y (1/2):ℝ):ℂ)*I) by rw [← coords]]
    exact short_cosh_arg hx hxu hxθ hy.le hyu
  have hS (d : ℝ) (hd : 0 < d) (hdU : d ≤ 2) :
      |arg (S d)| ≤ (11/100:ℝ)*θ := by
    obtain ⟨hy,hyu,hx,hxu,_,hxθ⟩ := parts d hd hdU
    exact short_scaledSinh_arg hx hxu hy hyu hxθ
  have hF : |arg F| ≤ (101/100:ℝ)*θ := by
    apply arg_bound_right (by simp [F, add_re, mul_re])
    simp [F, add_re, add_im, mul_re, mul_im, abs_of_nonneg (div_nonneg ht.le hθ.le)]
    exact (div_le_iff₀ hθ).mpr (by nlinarith only [htu])
  have hD : 0 ≤ D := mul_nonneg (parts 1 (by norm_num) (by norm_num)).1.le
    (parts 2 (by norm_num) (by norm_num)).1.le
  have hfactor (d : ℝ) : W d = -((Y d:ℝ):ℂ)*I*F := by
    have hθc : (θ:ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
    dsimp [W,Y,w,F]
    push_cast
    field_simp
    linear_combination (norm := ring1) ((a d:ℝ):ℂ)*(t:ℂ)*I_mul_I
  have hsinh (d : ℝ) (hd : 0 < d) (hdU : d ≤ 2) : sinh (W d) = W d*S d := by
    rw [coords]
    change sinh _ = _ * (sinh _ / _)
    have hw : ((X d:ℝ):ℂ)-((Y d:ℝ):ℂ)*I ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp [sub_im, mul_im] at hi
      exact (parts d hd hdU).1.ne' hi
    field_simp
  have hE : exp (-4+2*w) = exp (((-4+2*t:ℝ):ℂ)+((-(2*θ):ℝ):ℂ)*I) := by
    congr 1
    dsimp [w]
    push_cast
    ring
  have heq : ratio m z j = (exp (-4+2*w)*U*U) /
      (((D:ℂ)*(F*F))*S 1*S 2) := by
    have hm0 : 0 < m := by omega
    rw [resonantRatio hm0 hr j]
    have hqa : ((j:ℂ)+1/2)*w = W (1/2) := by simp [W,a]
    have hq₁ : ((j:ℂ)+1)*w = W 1 := by simp [W,a]
    have hq₂ : ((j:ℂ)+2)*w = W 2 := by simp [W,a]
    rw [hqa,hq₁,hq₂,hsinh 1 (by norm_num) (by norm_num), hsinh 2 (by norm_num) (by norm_num)]
    rw [hfactor 1,hfactor 2]
    have hden :
        -((Y 1:ℝ):ℂ)*I*F*S 1 * (-((Y 2:ℝ):ℂ)*I*F*S 2) =
          -(((D:ℂ)*(F*F))*S 1*S 2) := by
      dsimp [D]
      push_cast
      linear_combination (norm := ring1) ((Y 1:ℝ):ℂ)*((Y 2:ℝ):ℂ)*F^2*S 1*S 2*I_mul_I
    rw [hden, neg_mul]
    change -(exp (-4+2*w)*U^2) / -_ = exp (-4+2*w)*U*U/_
    simp only [neg_div_neg_eq, pow_two, mul_assoc]
  let φ := (((-(2*θ))+arg U)+arg U) -
     (((0+(arg F+arg F))+arg (S 1))+arg (S 2))
  refine ⟨φ,?_ ,?_⟩
  · rw [heq]
    have hE' : representsPhase (exp (-4+2*w)) (-(2*θ)) := by rw [hE]; exact phase_exp _ _
    exact phase_div (phase_mul (phase_mul hE' (phase_arg U)) (phase_arg U))
      (phase_mul (phase_mul
        (phase_mul (phase_real hD) (phase_mul (phase_arg F) (phase_arg F))) (phase_arg (S 1)))
        (phase_arg (S 2)))
  · obtain ⟨hu₁,hu₂⟩ := abs_le.mp hU
    obtain ⟨hf₁,hf₂⟩ := abs_le.mp hF
    obtain ⟨hs₁,hs₂⟩ := abs_le.mp (hS 1 (by norm_num) (by norm_num))
    obtain ⟨hs₃,hs₄⟩ := abs_le.mp (hS 2 (by norm_num) (by norm_num))
    rw [abs_le]
    dsimp [φ]
    constructor <;> linarith only [hθ,hu₁,hu₂,hf₁,hf₂,hs₁,hs₂,hs₃,hs₄]

theorem resonantPhasePrefix {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hr : θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    ∀ j ≤ resonantStart θ, (1/5:ℝ)*‖ratioProduct m z j‖ ≤ (ratioProduct m z j).re := by
  classical
  let t := (2:ℝ)/m
  let z : ℂ := -exp (-((t:ℂ)-(θ:ℂ)*I))
  change ∀ j ≤ resonantStart θ, (1/5:ℝ)*‖ratioProduct m z j‖ ≤ (ratioProduct m z j).re
  intro j hj
  have hchoices (i : ℕ) : ∃ φ : ℝ, representsPhase (ratio m z i) φ ∧
      (i < j → |φ| ≤ (446/100:ℝ)*θ) := by
    by_cases hi : i < j
    · obtain ⟨φ,hφ,hbound⟩ := short_ratio_phase hm hr hθ hθu htu (hi.trans_le hj)
      exact ⟨φ,hφ,fun _ => hbound⟩
    · exact ⟨arg (ratio m z i),phase_arg _,fun h => (hi h).elim⟩
  choose φ hφ hsmall using hchoices
  have hJ := (resonantStart_bounds hθ).1
  have hjR : (j:ℝ) ≤ (resonantStart θ:ℝ) := by exact_mod_cast hj
  have hjθ := (mul_le_mul_of_nonneg_right hjR hθ.le).trans hJ
  exact phaseProduct_lower j (ratio m z) φ ((446/100:ℝ)*θ)
    (fun i _ => hφ i) hsmall (by nlinarith only [hjθ])

theorem resonantRatioConclusion (m : ℕ) (θ : ℝ) (hm : 1000000 ≤ m)
    (hr : ∃ k : ℕ, θ=(2*k+1:ℝ)*π/(2*m)) (hθ : 0 < θ) (hθu : θ ≤ 1/700)
    (htl : (99/100:ℝ)*θ^2 ≤ (2:ℝ)/m) (htu : (2:ℝ)/m ≤ (101/100:ℝ)*θ^2) :
    let z := -exp (-(((2:ℝ)/m:ℝ):ℂ)+(θ:ℂ)*I)
    (1/10:ℝ)*4^⌊1/(20*θ)⌋₊ ≤ ‖∑' j, ratioProduct m z j‖ := by
  obtain ⟨k,hk⟩ := hr
  have h := resonantProduct_lower_of_phase hm hk hθ hθu htl htu
    (resonantPhasePrefix hm hk hθ hθu htu)
  have he : (1/20:ℝ)/θ = 1/(20*θ) := by field_simp
  have hz : -(((2:ℝ)/m:ℝ):ℂ)+(θ:ℂ)*I = -((((2:ℝ)/m:ℝ):ℂ)-(θ:ℂ)*I) := by ring
  dsimp only
  rw [hz]
  simpa only [resonantGainEnd, he] using h

theorem allLargeMultiplicitiesNegative (m : ℕ) (hm : 1000000 ≤ m) :
    ∃ n : ℕ, fastComputed m n < 0 := by
  obtain ⟨z,hs,hl⟩ := largeCheck_of_ratio_lower resonantRatioConclusion m hm
  by_contra! h
  exact (not_lt_of_ge (norm_tsum_int_coeff_le (fastComputed m) z h hs)) hl


end TwoColorWindow
