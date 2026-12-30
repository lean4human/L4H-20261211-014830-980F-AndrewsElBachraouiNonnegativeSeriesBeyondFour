import FiniteRowRational

namespace TwoColorWindow

open PowerSeries Finset

private noncomputable def alternating : Series :=
  PowerSeries.mk (fun k => (-1:ℤ)^k)

private theorem coeff_alternating (k : ℕ) :
    coeff k alternating = (-1:ℤ)^k := by simp [alternating]

private theorem alternating_cancel : alternating*(1+X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add, ← pow_one (X:Series), coeff_mul_X_pow']
  cases n with
  | zero => simp [coeff_alternating]
  | succ n =>
    rw [ite_eq_left (show 1 ≤ n+1 by omega)]
    simp [coeff_alternating, pow_succ]

private theorem coeff_alternating_sq (k : ℕ) :
    coeff k (alternating^2) = (-1:ℤ)^k*((k:ℤ)+1) := by
  rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ x ∈ range (k+1), (-1:ℤ)^k := by
      apply sum_congr rfl
      intro i hi
      dsimp only
      rw [coeff_alternating, coeff_alternating, ← pow_add, Nat.add_sub_of_le]
      exact Nat.le_of_lt_succ (mem_range.mp hi)
    _ = _ := by simp [mul_comm]

noncomputable def rowOneKernel : Series := geom 4 * alternating^2

theorem row_one_eq_kernel : row 1 = (triSeries*triSeries)*rowOneKernel := by
  let B : Series := 1+X
  let C : Series := 1-X^4
  let U := triSeries*triSeries
  have hB : B^2*alternating^2 = 1 := by
    rw [← mul_pow, mul_comm B]
    exact (congrArg (· ^ (2:ℕ)) alternating_cancel).trans (one_pow _)
  have hC : C*geom 4 = 1 := by
    rw [mul_comm]
    exact geom_cancel 4 (by decide)
  have hstart : (B^2*C)*row 1 = U := row_one_denominator
  calc
    row 1 = (B^2*alternating^2)*(C*geom 4)*row 1 := by rw [hB,hC,one_mul,one_mul]
    _ = ((B^2*C)*row 1)*rowOneKernel := by unfold rowOneKernel; ring
    _ = _ := by rw [hstart]

theorem rowOneKernel_coeff (k : ℕ) :
    coeff k rowOneKernel = (-1:ℤ)^k*
      (((k/4:ℕ):ℤ)+1) * ((k:ℤ)+1-2*((k/4:ℕ):ℤ)) := by
  unfold rowOneKernel
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geom, coeff_mk, coeff_alternating_sq, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  let A := ((range (k+1)).filter fun j => 4 ∣ j)
  let function (j : ℕ) : ℤ := (-1:ℤ)^(k-j)*(((k-j:ℕ):ℤ)+1)
  change ∑ j ∈ A, function j = _
  have hs : ∑ j ∈ A, function j =
      ∑ j ∈ range (k/4+1), function (4*j) := by
    symm
    refine sum_bij' (fun j _ => 4*j) (fun i _ => i/4) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have h := mem_range.mp hj
      change 4*j ∈ (range (k+1)).filter (fun i => 4 ∣ i)
      have hjk : 4*j < k+1 := by omega
      exact mem_filter.mpr ⟨mem_range.mpr hjk, dvd_mul_right 4 j⟩
    · intro j hj
      have h : j < k+1 := mem_range.mp (mem_filter.mp hj).1
      exact mem_range.mpr (by omega)
    · intro j _
      omega
    · intro j hj
      obtain ⟨r,hr⟩ := (mem_filter.mp hj).2
      omega
    · intro j _
      rfl
  rw [hs]
  have ht : ∑ j ∈ range (k/4+1), function (4*j) =
      ∑ j ∈ range (k/4+1), (-1:ℤ)^k*((k:ℤ)+1-4*(j:ℤ)) := by
    apply sum_congr rfl
    intro j hj
    have hkj : 4*j ≤ k := by have := mem_range.mp hj; omega
    have hp : (-1:ℤ)^(k-4*j) = (-1:ℤ)^k := by
      have hq : k-4*j+4*j = k := by omega
      nth_rw 2 [← hq]
      rw [pow_add, pow_mul]
      norm_num
    simp only [function, hp, Int.natCast_sub hkj, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [ht, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hu := sum_range_id_mul_two (k/4+1)
  have hv : (∑ i ∈ range (k/4+1), (i:ℤ))*2 = (((k/4:ℕ):ℤ)+1)*((k/4:ℕ):ℤ) := by
    have he : (∑ i ∈ range (k/4+1), i)*2 = (k/4+1)*(k/4) := by simpa using hu
    have hh := congrArg (fun n : ℕ => (n:ℤ)) he
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sum] using hh
  simp only [Nat.cast_add, Nat.cast_one]
  linear_combination -2*((-1:ℤ)^k)*hv

theorem rowOneKernel_coeff_scaled (k : ℕ) :
    8*coeff k rowOneKernel = (-1:ℤ)^k *
      ((k:ℤ)^2 + 6*(k:ℤ) + (4-((k%4:ℕ):ℤ))*(((k%4:ℕ):ℤ)+2)) := by
  rw [rowOneKernel_coeff]
  have hnat := Nat.mod_add_div k 4
  have h : ((k%4:ℕ):ℤ)+4*((k/4:ℕ):ℤ) = (k:ℤ) := by exact_mod_cast hnat
  rw [← h]
  ring

theorem coeff_triSeries_sq_mul (F : Series) (n N : ℕ) (hn : n ≤ N) :
    coeff n ((triSeries*triSeries)*F) =
      ∑ a ∈ range (N+1), ∑ b ∈ range (N+1),
        if tri a+tri b ≤ n then coeff (n-(tri a+tri b)) F else 0 := by
  have hreplace (a b : Series) (h : ∀ d ≤ n, coeff d a = coeff d b)
      (t : ℕ) (ht : t ≤ n) (f : Series) : coeff t (a*f) = coeff t (b*f) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro pair hp
    have hpair := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [h pair.1 (by omega)]
  have hh : coeff n ((triSeries*triSeries)*F) = coeff n ((triPoly N*triPoly N)*F) := by
    apply hreplace _ _ _ _ le_rfl
    intro t ht
    have hlim d hd := (coeff_triPoly d N (Nat.le_trans hd hn)).symm
    calc
      _ = coeff t (triPoly N*triSeries) := hreplace _ _ hlim _ ht _
      _ = _ := by rw [mul_comm (triPoly N) triSeries, mul_comm (triPoly N) (triPoly N)]
                  exact hreplace _ _ hlim _ ht _
  rw [hh]
  have hprod : (triPoly N*triPoly N)*F =
      ∑ a ∈ range (N+1), ∑ b ∈ range (N+1), X^(tri a+tri b)*F := by
    simp only [triPoly, sum_mul, mul_sum, pow_add]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  rw [hprod, map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_sum]
  apply sum_congr rfl
  intro b _
  exact coeff_X_pow_mul' F (tri a+tri b) n


end TwoColorWindow
