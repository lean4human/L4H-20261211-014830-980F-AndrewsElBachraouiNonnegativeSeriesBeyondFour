import Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace TwoColorWindow

open scoped Real

/-- An angular midpoint within one half-step of the square root of the radius parameter. -/
theorem resonantAngle (m : ℕ) (hm : 1000000 ≤ m) :
    let t := (2 : ℝ) / m
    ∃ (k : ℕ) (θ : ℝ),
      θ = (2 * k + 1 : ℝ) * π / (2 * m) ∧
      0 < θ ∧ θ ≤ 1 / 700 ∧
      (99 / 100 : ℝ) * θ^2 ≤ t ∧ t ≤ (101 / 100 : ℝ) * θ^2 := by
  dsimp only
  let M : ℝ := m
  let t : ℝ := 2 / M
  let u : ℝ := √t
  have hM : (1000000 : ℝ) ≤ M := by
    change (1000000 : ℝ) ≤ (m : ℝ)
    exact_mod_cast hm
  have hMp : 0 < M := by linarith
  have htp : 0 < t := by unfold t; positivity
  have hup : 0 < u := Real.sqrt_pos.2 htp
  have hu2 : u^2 = t := Real.sq_sqrt htp.le
  have hMt : M * t = 2 := by unfold t; field_simp
  have hMuu : (M*u)^2 = 2*M := by
    calc
      _ = M * (M*t) := by rw [mul_pow, hu2]; ring
      _ = _ := by rw [hMt]; ring
  have hMu : (1400 : ℝ) ≤ M*u := by
    apply (sq_le_sq₀ (by norm_num) (mul_pos hMp hup).le).mp
    nlinarith only [hMuu, hM]
  let y := M*u/π
  let k : ℕ := ⌊y⌋₊
  let θ : ℝ := (2*(k:ℝ)+1)*π/(2*M)
  have hyp : 0 ≤ y := by unfold y; positivity
  have hk₁ : (k : ℝ) ≤ y := Nat.floor_le hyp
  have hk₂ : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  have hθu : θ - u = ((k : ℝ) + 1/2 - y) * (π/M) := by
    dsimp [θ, y]
    field_simp
  have hπM : 0 < π/M := div_pos Real.pi_pos hMp
  have hδ : (1/2 : ℝ) * (π/M) ≤ (3/2000 : ℝ) * u := by
    rw [show (1/2 : ℝ) * (π/M) = (π/2)/M by ring]
    apply (div_le_iff₀ hMp).2
    nlinarith only [Real.pi_lt_four, hMu]
  have hl : (1997/2000 : ℝ) * u ≤ θ := by
    have hb := mul_le_mul_of_nonneg_right
      (show -(1/2 : ℝ) ≤ (k : ℝ)+1/2-y by linarith only [hk₂]) hπM.le
    linarith only [hb, hθu, hδ]
  have hr : θ ≤ (2003/2000 : ℝ) * u := by
    have hb := mul_le_mul_of_nonneg_right
      (show (k : ℝ)+1/2-y ≤ 1/2 by linarith only [hk₁]) hπM.le
    linarith only [hb, hθu, hδ]
  have hθp : 0 < θ := by linarith only [hl, hup]
  have htu : t ≤ (1/707 : ℝ)^2 := by
    unfold t
    apply (div_le_iff₀ hMp).2
    linarith only [hM]
  have hu : u ≤ 1/707 :=
    (sq_le_sq₀ hup.le (by norm_num)).mp (hu2.trans_le htu)
  have hθ : θ ≤ 1/700 := by linarith only [hu, hr]
  have hθ2L := (sq_le_sq₀ (by positivity : 0 ≤ (1997/2000 : ℝ)*u) hθp.le).2 hl
  have hθ2R := (sq_le_sq₀ hθp.le (by positivity : 0 ≤ (2003/2000 : ℝ)*u)).2 hr
  refine ⟨k, θ, rfl, hθp, hθ, ?_, ?_⟩
  · nlinarith only [hθ2R, hu2, htp]
  · nlinarith only [hθ2L, hu2, htp]

/-- The complex point used in the series comparison. -/
theorem complexResonance (m k : ℕ) (hm : 0 < m) (θ : ℝ)
    (hθ : θ = (2*k+1 : ℝ) * π / (2*m)) :
    let t : ℝ := 2/m
    let z : ℂ := -Complex.exp (-(t : ℂ) + (θ : ℂ) * Complex.I)
    ‖z‖ = Real.exp (-t) ∧ z^(2*m) = -(Real.exp (-4) : ℂ) := by
  dsimp only
  let M : ℝ := m
  let t : ℝ := 2/M
  have hM : M ≠ 0 := by
    change (m : ℝ) ≠ 0
    exact_mod_cast hm.ne'
  have hnorm : ‖-Complex.exp (-(t : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp (-t) := by
    rw [norm_neg, Complex.norm_exp]
    simp
  refine ⟨hnorm, ?_⟩
  change (-Complex.exp (-(t : ℂ) + (θ : ℂ) * Complex.I))^(2*m) = _
  have he : Even (2*m) := ⟨m, by omega⟩
  rw [he.neg_pow, ← Complex.exp_nat_mul]
  have hr : (2 * M) * t = 4 := by unfold t; field_simp; ring
  have hi : (2 * M) * θ = ((2*(k:ℝ)+1) * π) := by
    unfold M at hM ⊢
    rw [hθ]
    field_simp
  have heq : ((2*m : ℕ) : ℂ) * (-(t : ℂ) + (θ : ℂ)*Complex.I)
      = (-4 : ℂ) + (k : ℂ) * (2*(π : ℂ)*Complex.I) + (π : ℂ)*Complex.I := by
    have hr' : (2*(m:ℂ))*(t:ℂ)=4 := by
      change 2*(m:ℝ)*t = 4 at hr
      exact_mod_cast hr
    have hi' : (2*(m:ℂ))*(θ:ℂ)=(2*(k:ℂ)+1)*(π:ℂ) := by
      change 2*(m:ℝ)*θ = (2*(k:ℝ)+1)*π at hi
      exact_mod_cast hi
    push_cast
    linear_combination -hr' + Complex.I * hi'
  rw [heq, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
  have htwopi : Complex.exp (2*(π:ℂ)*Complex.I) = 1 := by
    rw [show 2*(π:ℂ)*Complex.I = (π:ℂ)*Complex.I + (π:ℂ)*Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    norm_num
  rw [Complex.exp_nat_mul, htwopi, one_pow, mul_one, mul_neg_one]
  simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using
    congrArg Neg.neg (Complex.ofReal_exp (-4 : ℝ)).symm


end TwoColorWindow
