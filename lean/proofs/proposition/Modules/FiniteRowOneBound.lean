import FiniteBlockEstimate
import FiniteRowWeights

namespace TwoColorWindow

open Finset PowerSeries

private def signAt (i : ℕ) : ℤ := (-1)^(tri i)

private theorem signAt_mod (i r : ℕ) (h : tri i%2 = r) : signAt i = (-1:ℤ)^r := by
  unfold signAt
  nth_rw 1 [← Nat.mod_add_div (tri i) 2]
  rw [pow_add,pow_mul,h]
  norm_num

private def signedPolynomial (n a b : ℕ) : ℤ :=
  signAt a * signAt b * slackPolynomial ((n:ℤ)-(tri a:ℤ)-(tri b:ℤ))

private def signedCorrection (n a b : ℕ) : ℤ :=
  if tri a+tri b ≤ n then
    let r : ℤ := ((n-(tri a+tri b))%4:ℕ)
    signAt a * signAt b * ((4-r)*(r+2))
  else 0

private theorem sign_coeff_pair (n a b : ℕ) (h : tri a+tri b ≤ n) :
    (-1:ℤ)^(n-(tri a+tri b)) = (-1:ℤ)^n*signAt a*signAt b := by
  have hs : n-(tri a+tri b)+(tri a+tri b) = n := by omega
  nth_rw 2 [← hs]
  unfold signAt
  rw [pow_add, pow_add (-1:ℤ) (tri a)]
  have ha : ((-1:ℤ)^(tri a))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hb : ((-1:ℤ)^(tri b))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  calc
    _ = (-1:ℤ)^(n-(tri a+tri b))*(((-1:ℤ)^(tri a))^2)*(((-1:ℤ)^(tri b))^2) := by rw [ha,hb,mul_one,mul_one]
    _ = _ := by ring

private theorem scaled_pair_term (n a b : ℕ) :
    8*(if tri a+tri b ≤ n then coeff (n-(tri a+tri b)) rowOneKernel else 0) =
      (-1:ℤ)^n*(signedPolynomial n a b+signedCorrection n a b) := by
  unfold signedPolynomial signedCorrection slackPolynomial positivePart
  by_cases h : tri a+tri b ≤ n
  · rw [ite_eq_left h, ite_eq_left h, rowOneKernel_coeff_scaled, sign_coeff_pair _ _ _ h]
    have hh : (↑(n-(tri a+tri b)):ℤ) = (n:ℤ)-(tri a:ℤ)-(tri b:ℤ) := by omega
    have he : 0 ≤ (n:ℤ)-(tri a:ℤ)-(tri b:ℤ) := by omega
    rw [max_eq_left he]
    generalize hk : n-(tri a+tri b) = k at *
    change (-1:ℤ)^n*signAt a*signAt b*((k:ℤ)^2+6*(k:ℤ)+(4-(k%4:ℕ))*((k%4:ℕ)+2)) = _
    rw [← hh]
    ring
  · rw [ite_eq_right h,ite_eq_right h, max_eq_right (by omega : (n:ℤ)-(tri a:ℤ)-(tri b:ℤ) ≤ 0)]
    ring

private theorem sum_range_four (f : ℕ → ℤ) (q : ℕ) :
    (∑ k ∈ range (4*q), f k) =
      ∑ i ∈ range q, (f (4*i)+f (4*i+1)+f (4*i+2)+f (4*i+3)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [show (4:ℕ) = 3+1 by rfl, sum_range_succ, sum_range_zero, zero_add, add_zero]

private theorem signedPolynomial_block (n i j : ℕ) :
    (∑ r ∈ range 4, ∑ s ∈ range 4, signedPolynomial n (4*i+r) (4*j+s)) =
      polynomialBlock n (4*i) (4*j) := by
  obtain ⟨hi₀,hi₁,hi₂,hi₃⟩ := triangular_block_parities i
  obtain ⟨hj₀,hj₁,hj₂,hj₃⟩ := triangular_block_parities j
  norm_num [Finset.sum_range_succ, signedPolynomial, polynomialBlock, signedBlock, signedFour,
    signAt_mod (4*i) 0 hi₀, signAt_mod (4*i+1) 1 hi₁, signAt_mod (4*i+2) 1 hi₂,
    signAt_mod (4*i+3) 0 hi₃, signAt_mod (4*j) 0 hj₀, signAt_mod (4*j+1) 1 hj₁,
    signAt_mod (4*j+2) 1 hj₂, signAt_mod (4*j+3) 0 hj₃]
  ring

private theorem sum_signedPolynomial_block (n q : ℕ) :
    (∑ a ∈ range (4*q), ∑ b ∈ range (4*q), signedPolynomial n a b) =
      ∑ i ∈ range q, ∑ j ∈ range q, polynomialBlock n (4*i) (4*j) := by
  rw [sum_range_four]
  apply sum_congr rfl
  intro i _
  simp only [← sum_add_distrib]
  rw [sum_range_four]
  apply sum_congr rfl
  intro j _
  rw [← signedPolynomial_block]
  norm_num [sum_range_succ]
  ring

private theorem sign_value (n : ℕ) : (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1 := by
  induction n with
  | zero => exact Or.inl (by norm_num)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with ih | ih
    · exact Or.inr (by rw [ih,one_mul])
    · exact Or.inl (by rw [ih]; norm_num)

private theorem signed_lower (sign a b : ℤ) (hs : sign = 1 ∨ sign = -1) (h : |a| ≤ b) :
    -b ≤ sign*a := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  rcases hs with hn | hn
  · simpa [hn] using ha
  · rw [hn,neg_one_mul]
    omega

private theorem correction_bound (n a b : ℕ) :
    |signedCorrection n a b| ≤ 9 := by
  unfold signedCorrection
  split
  · dsimp only
    rw [abs_mul, abs_mul]
    have h₁ : |signAt a| = 1 := by simp [signAt, abs_pow]
    have h₂ : |signAt b| = 1 := by simp [signAt, abs_pow]
    rw [h₁,h₂,one_mul,one_mul]
    let r := (n-(tri a+tri b))%4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    change |(4-(r:ℤ))*((r:ℤ)+2)| ≤ 9
    interval_cases r <;> decide
  · norm_num

private theorem twicedTri (a : ℕ) : 2*tri a = (a+1)*a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [tri_step]
    nlinarith only [ih]

private theorem triangular_large (n x a : ℕ) (hn : n ≤ x^2) (ha : 4*(3*x/8+1) ≤ a) :
    n < tri a := by
  have ht := twicedTri a
  have hs : 3*x < 2*a := by omega
  have hp := Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)
  nlinarith only [ht,hp,hn,Nat.zero_le a]

private theorem coeff_pair_short (F : Series) (n x : ℕ) (hn : n ≤ x^2) :
    coeff n ((triSeries*triSeries)*F) =
      ∑ a ∈ range (4*(3*x/8+1)), ∑ b ∈ range (4*(3*x/8+1)),
        if tri a+tri b ≤ n then coeff (n-(tri a+tri b)) F else 0 := by
  let count := 4*(3*x/8+1)
  let N := max n count
  rw [coeff_triSeries_sq_mul F n N (le_max_left _ _)]
  have hs : range count ⊆ range (N+1) := range_subset_range.mpr (by dsimp [N]; omega)
  rw [← sum_subset hs]
  · apply sum_congr rfl
    intro a _
    rw [← sum_subset hs]
    intro b _ hb
    have ht : n < tri b := triangular_large n x b hn (not_lt.mp (mt mem_range.mpr hb))
    exact ite_eq_right (fun h => by omega)
  · intro a _ ha
    have ht : n < tri a := triangular_large n x a hn (not_lt.mp (mt mem_range.mpr ha))
    apply sum_eq_zero
    intro b _
    exact ite_eq_right (fun h => by omega)

def rowOneUpperMagnitude (x : ℕ) : ℕ :=
  let q := 3*x/8
  19*(q+1)^2+(2*q+1)*(2*x^2+8*x+9)

private theorem row_one_coeff_signed_lower (n x : ℕ) (hn : n ≤ x^2) (hx : 6 ≤ x)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    -((rowOneUpperMagnitude x : ℕ):ℤ) ≤ ε*coeff n (row 1) := by
  let q := 3*x/8
  let A := (range (q+1)) ×ˢ (range (q+1))
  let C := (range (4*(q+1))) ×ˢ (range (4*(q+1)))
  let B : ℤ := 2*(x:ℤ)^2+8*(x:ℤ)+9
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum : 8*coeff n (row 1) =
      (-1:ℤ)^n*(∑ p ∈ A, polynomialBlock n (4*p.1) (4*p.2)) +
        (-1:ℤ)^n*(∑ p ∈ C, signedCorrection n p.1 p.2) := by
    rw [row_one_eq_kernel, coeff_pair_short rowOneKernel n x hn]
    change 8*(∑ a ∈ range (4*(q+1)), ∑ b ∈ range (4*(q+1)), _) = _
    simp only [A,C,sum_product]
    simp_rw [mul_sum, scaled_pair_term, Int.mul_add, sum_add_distrib]
    simp_rw [← mul_sum]
    rw [sum_signedPolynomial_block]
  let σ : ℤ := ε*((-1:ℤ)^n)
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hε with h | h <;> rcases sign_value n with h' | h' <;> simp [σ,h,h']
  have hsum' : 8*(ε*coeff n (row 1)) =
      σ*(∑ p ∈ A, polynomialBlock n (4*p.1) (4*p.2)) +
        σ*(∑ p ∈ C, signedCorrection n p.1 p.2) := by
    dsimp [σ]
    linear_combination ε*hsum
  have ha : ∑ p ∈ A, (-8-8*B*(if p ∈ boundaryBlocks n q then 1 else 0)) ≤
      ∑ p ∈ A, σ*polynomialBlock n (4*p.1) (4*p.2) := by
    apply sum_le_sum
    intro p hp
    by_cases hlt : n < startingBlockSum p.1 p.2
    · have hterm := polynomialBlock_exterior n (4*p.1) (4*p.2) hlt
      rw [hterm,mul_zero]
      split <;> nlinarith only [hB]
    · have hstart : startingBlockSum p.1 p.2 ≤ n := Nat.le_of_not_gt hlt
      by_cases hup : n < endingBlockSum p.1 p.2
      · have hterm := polynomialBlock_boundary n (4*p.1) (4*p.2) x hn hx hstart hup
        have hneg := signed_lower σ _ (8*B) hσ hterm
        have hmem : p ∈ boundaryBlocks n q := mem_filter.mpr ⟨hp,hstart,hup⟩
        rw [ite_eq_left hmem]
        linarith only [hneg]
      · have hterm := polynomialBlock_complete n (4*p.1) (4*p.2) (Nat.le_of_not_gt hup)
        rw [hterm]
        have hneg := signed_lower σ (8:ℤ) 8 hσ (by norm_num)
        split <;> linarith only [hB,hneg]
  have hb : ∑ _p ∈ C, (-9:ℤ) ≤ ∑ p ∈ C, σ*signedCorrection n p.1 p.2 := by
    apply sum_le_sum
    intro p _
    exact signed_lower σ _ _ hσ (correction_bound n p.1 p.2)
  have hc : (boundaryBlocks n q).card ≤ 2*q+1 := boundaryBlocks_card n q
  have hd : ∑ p ∈ A, (if p ∈ boundaryBlocks n q then 1 else 0 : ℤ) =
      ((boundaryBlocks n q).card:ℤ) := by
    rw [← natCast_card_filter]
    have he : A.filter (fun p => p ∈ boundaryBlocks n q) = boundaryBlocks n q := by
      ext p
      simp only [mem_filter]
      exact ⟨And.right, fun hp => ⟨(mem_filter.mp hp).1,hp⟩⟩
    rw [he]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hd, ← mul_sum] at ha
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hb
  have hA : A.card = (q+1)^2 := by simp [A,pow_two]
  have hC : C.card = 16*(q+1)^2 := by simp [C,pow_two]; ring
  rw [hA] at ha
  rw [hC] at hb
  have hscaled := mul_le_mul_of_nonneg_left (show ((boundaryBlocks n q).card:ℤ) ≤
      ((2*q+1:ℕ):ℤ) by exact_mod_cast hc) (show 0 ≤ 8*B by positivity)
  have hres : -((rowOneUpperMagnitude x : ℕ):ℤ) ≤ ε*coeff n (row 1) := by
    change -((19*(q+1)^2+(2*q+1)*(2*x^2+8*x+9):ℕ):ℤ) ≤ _
    push_cast at ha hb hscaled ⊢
    change -(19*((q:ℤ)+1)^2+(2*(q:ℤ)+1)*B) ≤ _
    nlinarith only [ha,hb,hsum',hscaled]
  exact hres

theorem row_one_coeff_lower (n x : ℕ) (hn : n ≤ x^2) (hx : 6 ≤ x) :
    -((rowOneUpperMagnitude x : ℕ):ℤ) ≤ coeff n (row 1) := by
  simpa using row_one_coeff_signed_lower n x hn hx 1 (Or.inl rfl)

theorem row_one_coeff_upper (n x : ℕ) (hn : n ≤ x^2) (hx : 6 ≤ x) :
    coeff n (row 1) ≤ ((rowOneUpperMagnitude x : ℕ):ℤ) := by
  have h := row_one_coeff_signed_lower n x hn hx (-1) (Or.inr rfl)
  rw [neg_one_mul] at h
  omega


end TwoColorWindow
