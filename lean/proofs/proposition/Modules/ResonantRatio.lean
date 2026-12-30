import WeightedRows
import AnalyticParameters
import LateRatio
import AngularEnvelope

namespace TwoColorWindow

open Complex
open scoped Real

theorem resonantRatio {m k : ℕ} (hm : 0 < m) {θ : ℝ}
    (hθ : θ=(2*k+1:ℝ)*π/(2*m)) (j : ℕ) :
    let t := (2:ℝ)/m
    let w := (t:ℂ)-(θ:ℂ)*I
    let z := -exp (-w)
    ratio m z j = -exp (-4+2*w)*cosh (((j:ℂ)+1/2)*w)^2 /
      (sinh (((j:ℂ)+1)*w)*sinh (((j:ℂ)+2)*w)) := by
  let t := (2:ℝ)/m
  let w := (t:ℂ)-(θ:ℂ)*I
  let z := -exp (-w)
  change ratio m z j = _
  have hza : z = -exp (-(t:ℂ)+(θ:ℂ)*I) := by dsimp [z,w]; congr 2; ring
  have hp := (complexResonance m k hm θ hθ).2
  have hz : z^(2*m) = -exp (-4) := by
    rw [hza]
    exact hp.trans (by push_cast; rfl)
  rw [ratio, hz, hyperbolicRatio w j, exp_add]
  ring

theorem resonantRatio_late {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hθ : θ=(2*k+1:ℝ)*π/(2*m)) (j : ℕ) (hj : 1 ≤ (j:ℝ)*((2:ℝ)/m)) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    ‖ratio m z j‖ < 1/25 := by
  have hm0 : 0 < m := by omega
  have hmR : (0:ℝ) < (m:ℝ) := by positivity
  have hmR' : (1000000:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have ht : 0 < (2:ℝ)/m := by positivity
  have hts : (2:ℝ)/m ≤ 1/1000 := (div_le_iff₀ hmR).2 (by linarith)
  dsimp only
  rw [resonantRatio hm0 hθ j, neg_mul, neg_div, norm_neg]
  exact lateHyperbolicRatio ht hts j hj

theorem resonantRatio_angular {m k : ℕ} (hm : 1000000 ≤ m) {θ : ℝ}
    (hθ : θ=(2*k+1:ℝ)*π/(2*m)) (j : ℕ) (hj : (j:ℝ)*((2:ℝ)/m) ≤ 1) :
    let t := (2:ℝ)/m
    let z := -exp (-((t:ℂ)-(θ:ℂ)*I))
    ‖ratio m z j‖ ≤ angularFactor t θ (j+1)*angularFactor t θ (j+2) := by
  have hm0 : 0 < m := by omega
  have hmR : (0:ℝ) < (m:ℝ) := by positivity
  have hmR' : (1000000:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have ht : 0 < (2:ℝ)/m := by positivity
  have hts : (2:ℝ)/m ≤ 1/1000 := (div_le_iff₀ hmR).2 (by linarith)
  dsimp only
  rw [resonantRatio hm0 hθ j, neg_mul, neg_div, norm_neg]
  exact angularEnvelope ht hts j hj


end TwoColorWindow
