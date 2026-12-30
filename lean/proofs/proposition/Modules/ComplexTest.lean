import Window
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace TwoColorWindow

theorem norm_tsum_int_coeff_le (coeffs : ℕ → ℤ) (z : ℂ)
    (hcoeffs : ∀ n, 0 ≤ coeffs n)
    (hSum : Summable fun n : ℕ => (coeffs n : ℝ) * ‖z‖ ^ n) :
    ‖∑' n : ℕ, (coeffs n : ℂ) * z ^ n‖ ≤ ∑' n : ℕ, (coeffs n : ℝ) * ‖z‖ ^ n := by
  have hnorm (n : ℕ) : ‖(coeffs n : ℂ) * z ^ n‖ = (coeffs n : ℝ) * ‖z‖ ^ n := by
    rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real,
      Real.norm_of_nonneg (by exact_mod_cast hcoeffs n)]
  convert norm_tsum_le_tsum_norm (hSum.congr (fun n => (hnorm n).symm)) using 1
  exact tsum_congr fun n => (hnorm n).symm


end TwoColorWindow
