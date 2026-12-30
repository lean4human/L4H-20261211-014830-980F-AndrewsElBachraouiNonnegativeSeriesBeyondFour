import FiniteBlockBounds
import FiniteBlockCount

namespace TwoColorWindow

def signedFour (f : ℕ → ℤ) (a : ℕ) : ℤ :=
  f a - f (a+1) - f (a+2) + f (a+3)

def signedBlock (f : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  signedFour (fun i => signedFour (f i) b) a

def slackPolynomial (a : ℤ) : ℤ := positivePart a^2+6*positivePart a

def polynomialBlock (n a b : ℕ) : ℤ :=
  signedBlock (fun i j => slackPolynomial ((n:ℤ)-(tri i:ℤ)-(tri j:ℤ))) a b

private theorem signedFour_congr (a : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i, a ≤ i → i ≤ a+3 → f i = g i) :
    signedFour f a = signedFour g a := by
  unfold signedFour
  rw [h a (by omega) (by omega), h (a+1) (by omega) (by omega),
    h (a+2) (by omega) (by omega), h (a+3) (by omega) (by omega)]

private theorem signedBlock_congr (a b : ℕ) (f g : ℕ → ℕ → ℤ)
    (h : ∀ i j, a ≤ i → i ≤ a+3 → b ≤ j → j ≤ b+3 → f i j = g i j) :
    signedBlock f a b = signedBlock g a b := by
  unfold signedBlock
  apply signedFour_congr
  intro i hi hi'
  apply signedFour_congr
  intro j hj hj'
  exact h i j hi hi' hj hj'

private theorem polynomialBlock_comm (n a b : ℕ) : polynomialBlock n a b = polynomialBlock n b a := by
  unfold polynomialBlock
  let f (i j : ℕ) := slackPolynomial ((n:ℤ)-(tri i:ℤ)-(tri j:ℤ))
  change signedBlock f a b = signedBlock f b a
  have hs (i j : ℕ) : f i j = f j i := by unfold f; congr 1; ring
  calc
    signedBlock f a b = signedBlock (fun i j => f j i) a b :=
      signedBlock_congr a b _ _ (fun i j _ _ _ _ => hs i j)
    _ = _ := by unfold signedBlock signedFour; ring

theorem polynomialBlock_complete (n a b : ℕ)
    (h : tri (a+3)+tri (b+3) ≤ n) : polynomialBlock n a b = 8 := by
  unfold polynomialBlock
  let u (i : ℕ) : ℤ := tri i
  let g (i j : ℕ) : ℤ := ((n:ℤ)-u i-u j)^2+6*((n:ℤ)-u i-u j)
  have he : signedBlock (fun i j => slackPolynomial ((n:ℤ)-(tri i:ℤ)-(tri j:ℤ))) a b =
      signedBlock g a b := by
    apply signedBlock_congr
    intro i j _ hi _ hj
    have htri : tri i+tri j ≤ n := (add_le_add (tri_mono hi) (tri_mono hj)).trans h
    have hu : 0 ≤ (n:ℤ)-(tri i:ℤ)-(tri j:ℤ) := by omega
    simp only [g,u,slackPolynomial,positivePart,max_eq_left hu]
  rw [he]
  have hm : signedBlock g a b = 2*signedFour u a*signedFour u b := by
    unfold signedBlock signedFour g
    ring
  rw [hm]
  have hf (c : ℕ) : signedFour u c = 2 := triangular_block_moment c
  rw [hf a, hf b]
  norm_num

theorem polynomialBlock_exterior (n a b : ℕ)
    (h : n < tri a+tri b) : polynomialBlock n a b = 0 := by
  unfold polynomialBlock
  have he : signedBlock (fun i j => slackPolynomial ((n:ℤ)-(tri i:ℤ)-(tri j:ℤ))) a b =
      signedBlock (fun _ _ => 0) a b := by
    apply signedBlock_congr
    intro i j hi _ hj _
    have htri : n < tri i+tri j := h.trans_le (add_le_add (tri_mono hi) (tri_mono hj))
    have hu : (n:ℤ)-(tri i:ℤ)-(tri j:ℤ) ≤ 0 := by omega
    simp [slackPolynomial,positivePart,hu]
  rw [he]
  norm_num [signedBlock,signedFour]

private theorem slackLane_bound (argument a x : ℤ) (ha : 0 ≤ a) (hax : a ≤ x)
    (hx : 6 ≤ x) (hs : argument ≤ 6*x+12) :
    |blockLane slackPolynomial argument (a+1) (2*a+3)| ≤ 4*x^2+16*x+18 := by
  have hd : 0 ≤ a+1 := by omega
  have ht : 0 ≤ 2*a+3 := by omega
  have hR : 0 ≤ 6*x+12 := by omega
  have hsquare := squareLane_bound argument (a+1) (2*a+3) (6*x+12) hd ht hR hs
  have hlinear := linearLane_bound argument (a+1) (2*a+3) hd ht
  have hb : max (2*(a+1)*(2*a+3)) (4*(6*x+12)) ≤ 4*x^2+10*x+6 := by
    apply max_le
    · have he := mul_le_mul (show 2*(a+1) ≤ 2*(x+1) by omega)
          (show 2*a+3 ≤ 2*x+3 by omega) ht (show 0 ≤ 2*(x+1) by omega)
      nlinarith only [he]
    · have he := mul_nonneg (show 0 ≤ x-6 by omega) (show 0 ≤ 4*x+10 by omega)
      nlinarith only [he]
  have hl : max (a+1) 2 ≤ x+2 := by omega
  have he : blockLane slackPolynomial argument (a+1) (2*a+3) =
      blockLane (fun k => positivePart k^2) argument (a+1) (2*a+3)
        + 6*blockLane positivePart argument (a+1) (2*a+3) := by
    unfold blockLane slackPolynomial
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (6:ℤ))]
  have hl' := mul_le_mul_of_nonneg_left (hlinear.trans hl) (show 0 ≤ (6:ℤ) by decide)
  linarith only [hsquare.trans hb,hl']

private theorem tri_width (a : ℕ) : tri (a+3) = tri a+3*a+6 := by
  have h₁ := tri_step a
  have h₂ : tri (a+2) = tri (a+1)+(a+2) := tri_step (a+1)
  have h₃ : tri (a+3) = tri (a+2)+(a+3) := tri_step (a+2)
  omega

private theorem tri_twice (a : ℕ) : 2*tri a = (a+1)*a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [tri_step]
    nlinarith only [ih]

private theorem blockIndices_le (n a b x : ℕ) (hn : n ≤ x^2)
    (h : tri a+tri b ≤ n) : min a b ≤ x ∧ a+b ≤ 2*x := by
  have ha := tri_twice a
  have hb := tri_twice b
  have hs : a^2+b^2 ≤ 2*x^2 := by nlinarith only [ha,hb,hn,h,Nat.zero_le a,Nat.zero_le b]
  constructor
  · by_contra! hyp
    have h₁ := Nat.lt_of_lt_of_le hyp (min_le_left a b)
    have h₂ := Nat.lt_of_lt_of_le hyp (min_le_right a b)
    have h₃ := Nat.pow_lt_pow_left h₁ (by decide : 2 ≠ 0)
    have h₄ := Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0)
    omega
  · by_contra! hyp
    have hz := Nat.pow_lt_pow_left hyp (by decide : 2 ≠ 0)
    have hnorm : 2*a*b ≤ a^2+b^2 := by nlinarith only [sq_nonneg ((a:ℤ)-(b:ℤ))]
    nlinarith only [hz,hs,hnorm]

theorem polynomialBlock_boundary (n a b x : ℕ) (hn : n ≤ x^2)
    (hx : 6 ≤ x) (hlo : tri a+tri b ≤ n)
    (hhi : n < tri (a+3)+tri (b+3)) :
    |polynomialBlock n a b| ≤ 8*(2*(x:ℤ)^2+8*(x:ℤ)+9) := by
  have hcase (a b : ℕ) (ha : a ≤ b) (hl : tri a+tri b ≤ n)
      (hr : n < tri (a+3)+tri (b+3)) :
      |polynomialBlock n b a| ≤ 8*(2*(x:ℤ)^2+8*(x:ℤ)+9) := by
    obtain ⟨hax,habx⟩ := blockIndices_le n a b x hn hl
    rw [min_eq_left ha] at hax
    have hwidth₁ := tri_width a
    have hwidth₂ := tri_width b
    have hlane (j : ℕ) (hj : b ≤ j) :
        |signedFour (fun i => slackPolynomial ((n:ℤ)-(tri j:ℤ)-(tri i:ℤ))) a| ≤
          4*(x:ℤ)^2+16*(x:ℤ)+18 := by
      let argument : ℤ := (n:ℤ)-(tri j:ℤ)-(tri a:ℤ)
      have ht := tri_mono hj
      have hArg : argument ≤ 6*(x:ℤ)+12 := by unfold argument; omega
      have h₁ := tri_step a
      have h₂ : tri (a+2) = tri (a+1)+(a+2) := tri_step (a+1)
      have he : signedFour (fun i => slackPolynomial ((n:ℤ)-(tri j:ℤ)-(tri i:ℤ))) a =
          blockLane slackPolynomial argument ((a:ℤ)+1) (2*(a:ℤ)+3) := by
        have hE₁ : (n:ℤ)-(tri j:ℤ)-(tri (a+1):ℤ) = argument-((a:ℤ)+1) := by
          dsimp [argument]
          omega
        have hE₂ : (n:ℤ)-(tri j:ℤ)-(tri (a+2):ℤ) = argument-(2*(a:ℤ)+3) := by
          dsimp [argument]
          omega
        have hE₃ : (n:ℤ)-(tri j:ℤ)-(tri (a+3):ℤ) =
            argument-(2*(a:ℤ)+3)-((a:ℤ)+1)-2 := by
          dsimp [argument]
          omega
        simp only [signedFour,blockLane,hE₁,hE₂,hE₃]
        rfl
      rw [he]
      exact slackLane_bound _ _ _ (by omega) (by omega) (by omega) hArg
    obtain ⟨l₀,u₀⟩ := abs_le.mp (hlane b le_rfl)
    obtain ⟨l₁,u₁⟩ := abs_le.mp (hlane (b+1) (by omega))
    obtain ⟨l₂,u₂⟩ := abs_le.mp (hlane (b+2) (by omega))
    obtain ⟨l₃,u₃⟩ := abs_le.mp (hlane (b+3) (by omega))
    rw [abs_le, polynomialBlock, signedBlock]
    unfold signedFour at *
    constructor <;> linarith only [l₀,u₀,l₁,u₁,l₂,u₂,l₃,u₃]
  rcases le_total a b with ha | hb
  · rw [polynomialBlock_comm]
    exact hcase a b ha hlo hhi
  · exact hcase b a hb (by simpa [add_comm] using hlo) (by simpa [add_comm] using hhi)


end TwoColorWindow
