import GaussAt

namespace TwoColorWindow

open Finset

theorem tri_step (a : ℕ) : tri (a+1) = tri a+(a+1) := by
  unfold tri
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  exact Nat.add_comm _ _

theorem triangular_block_moment (a : ℕ) :
    (tri a:ℤ)-(tri (a+1):ℤ)-(tri (a+2):ℤ)+(tri (a+3):ℤ) = 2 := by
  have h₁ := tri_step a
  have h₂ : tri (a+2) = tri (a+1)+(a+2) := tri_step (a+1)
  have h₃ : tri (a+3) = tri (a+2)+(a+3) := tri_step (a+2)
  omega

private theorem triangular_block_first_even (i : ℕ) : tri (4*i)%2 = 0 := by
  induction i with
  | zero => decide
  | succ i hi =>
    let a := 4*i
    have h₁ := tri_step a
    have h₂ : tri (a+2) = tri (a+1)+(a+2) := tri_step (a+1)
    have h₃ : tri (a+3) = tri (a+2)+(a+3) := tri_step (a+2)
    have h₄ : tri (a+3+1) = tri (a+3)+(a+4) := tri_step (a+3)
    have he : a+3+1 = 4*(i+1) := by dsimp [a]; omega
    rw [← he]
    change tri a%2 = 0 at hi
    have hm : tri (a+3+1) = tri a+4*a+10 := by rw [h₄,h₃,h₂,h₁]; omega
    rw [hm]
    dsimp [a] at hi ⊢
    omega

theorem triangular_block_parities (i : ℕ) :
    tri (4*i)%2 = 0 ∧ tri (4*i+1)%2 = 1 ∧
      tri (4*i+2)%2 = 1 ∧ tri (4*i+3)%2 = 0 := by
  have h₀ := triangular_block_first_even i
  have h₁ := tri_step (4*i)
  have h₂ : tri (4*i+2) = tri (4*i+1)+(4*i+2) := tri_step (4*i+1)
  have h₃ : tri (4*i+3) = tri (4*i+2)+(4*i+3) := tri_step (4*i+2)
  omega

theorem tri_mono : Monotone tri := by
  intro a b hab
  exact Nat.choose_le_choose _ (by omega)

def startingBlockSum (i j : ℕ) : ℕ := tri (4*i)+tri (4*j)

def endingBlockSum (i j : ℕ) : ℕ := tri (4*i+3)+tri (4*j+3)

def boundaryBlocks (n q : ℕ) : Finset (ℕ × ℕ) :=
  ((range (q+1)) ×ˢ (range (q+1))).filter (fun p =>
    startingBlockSum p.1 p.2 ≤ n ∧ n < endingBlockSum p.1 p.2)

theorem boundaryBlocks_card (n q : ℕ) : (boundaryBlocks n q).card ≤ 2*q+1 := by
  rw [← card_range (2*q+1)]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1+(q-p.2))
  · intro p hp
    have h₁ := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
    have h₂ := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
    apply mem_range.mpr
    change p.1+(q-p.2) < 2*q+1
    omega
  · intro p hp r hr he
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
    replace hp₁ := mem_range.mp hp₁
    replace hp₂ := mem_range.mp hp₂
    obtain ⟨hr₁,hr₂⟩ := mem_product.mp (mem_filter.mp hr).1
    replace hr₁ := mem_range.mp hr₁
    replace hr₂ := mem_range.mp hr₂
    suffices noLT : ∀ a ∈ boundaryBlocks n q, ∀ b ∈ boundaryBlocks n q,
        a.1 < b.1 → a.2 < b.2 → False by
      change p.1+(q-p.2) = r.1+(q-r.2) at he
      by_cases h₁ : p.1 = r.1
      · exact Prod.ext h₁ (by omega)
      · by_cases h₂ : p.1 < r.1
        · exact (noLT p hp r hr h₂ (by omega)).elim
        · exact (noLT r hr p hp (by omega) (by omega)).elim
    intro a ha b hb h₁ h₂
    have hi := tri_mono (show 4*a.1+3 ≤ 4*b.1 by omega)
    have hj := tri_mono (show 4*a.2+3 ≤ 4*b.2 by omega)
    have he' : endingBlockSum a.1 a.2 ≤ startingBlockSum b.1 b.2 := add_le_add hi hj
    exact not_lt_of_ge ((mem_filter.mp hb).2.1.trans' he') (mem_filter.mp ha).2.2


end TwoColorWindow
