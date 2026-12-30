import GaussAt

namespace TwoColorWindow

open Finset PowerSeries

private def triangular (a : ℕ) : ℕ := (a+1)*a/2

private theorem triangular_eq (a : ℕ) : triangular a = tri a := by
  simp [triangular, tri, Nat.choose_two_right]

private theorem twice_triangular (a : ℕ) : 2*triangular a = (a+1)*a := by
  have hprod : (a+1)*a = a*(a+1) := by ring
  have hrem : ((a+1)*a) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod a 1]
    have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show a%2=0 ∨ a%2=1 by omega) with h | h <;> simp [h]
  unfold triangular
  omega

private def triangularBound (n : ℕ) : ℕ := ((8*n+1).sqrt+1)/2

private theorem triangular_iff (a n : ℕ) : triangular a ≤ n ↔ a < triangularBound n := by
  have hquad : (2*a+1)*(2*a+1) = 4*((a+1)*a)+1 := by ring
  have hroot := @Nat.le_sqrt (2*a+1) (8*n+1)
  have htwice := twice_triangular a
  dsimp [triangularBound]
  omega

private theorem triangular_period (a : ℕ) :
    triangular (a+4) = triangular a+4*a+10 := by
  have hprod : (a+4+1)*(a+4) = (a+1)*a+8*a+20 := by ring
  have ha := twice_triangular a
  have hb := twice_triangular (a+4)
  omega

private theorem triangular_mod_two (a : ℕ) :
    triangular a % 2 = if a%4=0 ∨ a%4=3 then 0 else 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : 4 ≤ a
    · have hp := triangular_period (a-4)
      have hs : a-4+4 = a := by omega
      rw [hs] at hp
      have hh := ih (a-4) (by omega)
      have hmod : (a-4)%4 = a%4 := by omega
      rw [hmod] at hh
      omega
    · interval_cases a <;> decide

private def evenTriangularCount (B : ℕ) : ℕ :=
  2*(B/4) + if 0 < B%4 then 1 else 0

private theorem sum_even_triangular (B : ℕ) :
    (∑ b ∈ range B, if triangular b % 2 = 0 then 1 else 0) = evenTriangularCount B := by
  induction B with
  | zero => decide
  | succ B ih =>
    rw [sum_range_succ, ih, triangular_mod_two]
    unfold evenTriangularCount
    have hb : B%4 < 4 := Nat.mod_lt _ (by decide)
    rcases (show B%4=0 ∨ B%4=1 ∨ B%4=2 ∨ B%4=3 by omega) with hb | hb | hb | hb
    all_goals
      have hdiv : (B+1)/4 = B/4 + if B%4=3 then 1 else 0 := by rw [hb]; norm_num; omega
      have hrem : (B+1)%4 = (B%4+1)%4 := by omega
      rw [hdiv, hrem, hb]
      norm_num
    omega

private theorem sum_triangular_parity (B p : ℕ) (hp : p < 2) :
    (∑ b ∈ range B, if triangular b % 2 = p then 1 else 0) =
      if p=0 then evenTriangularCount B else B-evenTriangularCount B := by
  rcases (show p=0 ∨ p=1 by omega) with h | h
  · simpa [h] using sum_even_triangular B
  · have he : (∑ b ∈ range B,
        ((if triangular b % 2 = 1 then 1 else 0) +
          (if triangular b % 2 = 0 then 1 else 0))) = B := by
      calc
        _ = ∑ _b ∈ range B, (1:ℕ) := by
          apply sum_congr rfl
          intro b _
          have hrem := Nat.mod_lt (triangular b) (show 0 < 2 by decide)
          rcases (show triangular b%2=0 ∨ triangular b%2=1 by omega) with hb | hb <;> simp [hb]
        _ = _ := by simp
    rw [sum_add_distrib, sum_even_triangular] at he
    rw [h, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    omega

private def countNatFrom (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ → ℕ
  | 0, count => if count = 0 then 0 else f start
  | fuel+1, count =>
    if count ≤ 1 then
      if count = 0 then 0 else f start
    else
      let left := count/2
      countNatFrom f start fuel left + countNatFrom f (start+left) fuel (count-left)

private theorem countNatFrom_eq (f : ℕ → ℕ) (fuel start count : ℕ) (h : count ≤ fuel+1) :
    countNatFrom f start fuel count = ∑ k ∈ range count, f (start+k) := by
  induction fuel generalizing start count with
  | zero =>
    interval_cases count <;> simp [countNatFrom]
  | succ fuel ih =>
    rw [countNatFrom]
    by_cases hl : count ≤ 1
    · interval_cases count <;> simp
    · rw [ite_eq_right hl]
      dsimp only
      have h₁ : count/2 ≤ fuel+1 := by omega
      have h₂ : count-count/2 ≤ fuel+1 := by omega
      rw [ih _ _ h₁, ih _ _ h₂]
      conv_rhs => rw [show count = count/2+(count-count/2) by omega]
      rw [sum_range_add]
      simp only [Nat.add_assoc]

private def countNat (f : ℕ → ℕ) (count : ℕ) : ℕ := countNatFrom f 0 count count

private theorem countNat_eq (f : ℕ → ℕ) (B : ℕ) :
    countNat f B = ∑ a ∈ range B, f a := by
  rw [countNat,countNatFrom_eq _ _ _ _ (by omega)]
  simp only [zero_add]

private theorem triangularBound_le (n : ℕ) : triangularBound n ≤ n+1 := by
  by_contra! h
  have ha := (triangular_iff (n+1) n).mpr h
  rw [triangular_eq] at ha
  have ht := le_tri (n+1)
  omega

private def binaryTriangular (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := lo+(hi-lo)/2
      if triangular mid ≤ n then binaryTriangular n fuel (mid+1) hi
      else binaryTriangular n fuel lo mid
    else lo

private theorem binaryTriangular_eq (n fuel lo hi : ℕ)
    (hl : lo ≤ triangularBound n) (hr : triangularBound n ≤ hi)
    (hf : hi-lo ≤ fuel) :
    binaryTriangular n fuel lo hi = triangularBound n := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [binaryTriangular]
    omega
  | succ fuel ih =>
    rw [binaryTriangular]
    split
    · rename_i hh
      dsimp only
      split
      · rename_i hmid
        have hm := (triangular_iff _ _).mp hmid
        exact ih _ _ (by omega) hr (by omega)
      · rename_i hmid
        have hm := not_lt.mp (mt (triangular_iff _ _).mpr hmid)
        exact ih _ _ hl hm (by omega)
    · omega

private def scanBound (n : ℕ) := binaryTriangular n (n+1) 0 (n+1)

private theorem scanBound_eq (n : ℕ) : scanBound n = triangularBound n :=
  binaryTriangular_eq n (n+1) 0 (n+1) (Nat.zero_le _) (triangularBound_le n) (by omega)

def binaryBase (n : ℕ) : ℤ :=
  (countNat (fun a =>
    let q := triangular a
    let B := scanBound (n-q)
    if (n+q)%2=0 then evenTriangularCount B else B-evenTriangularCount B)
    (scanBound n) : ℤ)

theorem binaryBase_eq (n : ℕ) : binaryBase n = coeff n (row 0) := by
  simp only [binaryBase, scanBound_eq]
  rw [countNat_eq, row_zero_coeff_count, Finset.natCast_card_filter, Finset.product_eq_sprod, Finset.sum_product, Nat.cast_sum]
  let term (a b : ℕ) : ℤ :=
    if tri a + tri b ≤ n ∧ (tri a + tri b)%2 = n%2 then 1 else 0
  change _ = ∑ a ∈ range (n+1), ∑ b ∈ range (n+1), term a b
  have hsubset := range_subset_range.mpr (triangularBound_le n)
  rw [← sum_subset hsubset]
  · apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    have hqa := (triangular_iff a n).mpr ha
    let q := triangular a
    let B := triangularBound (n-q)
    have hB : B ≤ n+1 := (triangularBound_le _).trans (by dsimp [q]; omega)
    rw [← sum_subset (range_subset_range.mpr hB)]
    · rw [← sum_triangular_parity B ((n+q)%2) (Nat.mod_lt _ (by decide))]
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro b hb
      have hqb := (triangular_iff b (n-q)).mpr (mem_range.mp hb)
      have hq : tri a = q := (triangular_eq _).symm
      have hs : tri b = triangular b := (triangular_eq _).symm
      unfold term
      rw [hq, hs]
      have htotal : q+triangular b ≤ n := by dsimp [q] at *; omega
      simp only [htotal, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hparity : (q+triangular b)%2 = n%2 ↔ triangular b%2 = (n+q)%2 := by omega
      simp only [hparity]
    · intro b _ hb
      have hb' : ¬ triangular b ≤ n-q := by
        intro h
        exact hb (mem_range.mpr ((triangular_iff _ _).mp h))
      unfold term
      rw [← triangular_eq, ← triangular_eq]
      exact ite_eq_right (fun h => hb' (by dsimp [q]; omega))
  · intro a _ ha
    apply sum_eq_zero
    intro b _
    have ha' : ¬ triangular a ≤ n := by
      intro h
      exact ha (mem_range.mpr ((triangular_iff _ _).mp h))
    unfold term
    rw [← triangular_eq, ← triangular_eq]
    exact ite_eq_right (fun h => ha' (by omega))

theorem row_zero_coeff_upper (n : ℕ) :
    coeff n (row 0) ≤ ((3*n+1:ℕ):ℤ) := by
  rw [row_zero_coeff_count]
  let B := triangularBound n
  let condition := fun p : ℕ × ℕ =>
    tri p.1+tri p.2 ≤ n ∧ (tri p.1+tri p.2)%2 = n%2
  let selected := ((range (n+1)).product (range (n+1))).filter condition
  change (selected.card:ℤ) ≤ ((3*n+1:ℕ):ℤ)
  have hsubset : selected ⊆ (range B).product (range B) := by
    intro p hp
    have hp' := (mem_filter.mp hp).2.1
    rw [Finset.product_eq_sprod, mem_product]
    constructor <;> apply mem_range.mpr <;> apply (triangular_iff _ _).mp
    · rw [triangular_eq]
      omega
    · rw [triangular_eq]
      omega
  have hcard := card_le_card hsubset
  rw [Finset.product_eq_sprod, card_product, card_range] at hcard
  have hB : B ≤ n+1 := triangularBound_le n
  have hBB : B*B ≤ 2*n+B := by
    by_cases h0 : B = 0
    · simp [h0]
    · have ht := (triangular_iff (B-1) n).mpr (show B-1 < B by omega)
      have hh := twice_triangular (B-1)
      have he : B-1+1 = B := by omega
      rw [he] at hh
      have hp : B*B = B*(B-1)+B := by
        calc
          B*B = B*((B-1)+1) := by rw [he]
          _ = _ := by simp [Nat.mul_add]
      omega
  exact_mod_cast (show selected.card ≤ 3*n+1 by omega)

def triangularSearchBound (n : ℕ) : ℕ := scanBound n

theorem triangularSearchBound_spec (a n : ℕ) :
    tri a ≤ n ↔ a < triangularSearchBound n := by
  rw [triangularSearchBound,scanBound_eq,← triangular_eq,triangular_iff]

theorem triangularSearchBound_le (n : ℕ) : triangularSearchBound n ≤ n+1 := by
  rw [triangularSearchBound,scanBound_eq]
  exact triangularBound_le n


end TwoColorWindow
