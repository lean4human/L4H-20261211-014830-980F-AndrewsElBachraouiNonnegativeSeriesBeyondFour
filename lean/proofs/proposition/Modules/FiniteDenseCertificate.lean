import FiniteDenseData
import PackedThirdPolynomial
import FiniteUniformWindows

namespace TwoColorWindow

open Finset PowerSeries

private noncomputable def denseGeom (N : ℕ) : Polynomial ℕ :=
  ∑ j ∈ range (N/2+1), Polynomial.X^(2*j)

private noncomputable def denseBase (N : ℕ) : Polynomial ℕ := packedTriangles N^2*denseGeom N

private noncomputable def denseEncoded (N data : ℕ) : Polynomial ℕ :=
  digitPolynomial packingBase data (N+1)

private noncomputable def denseOnes (N : ℕ) : Polynomial ℕ :=
  ∑ j ∈ range (N+1), Polynomial.X^j

private noncomputable def denseOffset (N : ℕ) : Polynomial ℕ := Polynomial.C 50000*denseOnes N

private noncomputable def denseLeft (N data : ℕ) : Polynomial ℕ :=
  (1+Polynomial.X^6)*denseEncoded N data +
    (Polynomial.X^2+Polynomial.X^4)*denseOffset N+2*Polynomial.X*denseBase N

private noncomputable def denseRight (N data : ℕ) : Polynomial ℕ :=
  (Polynomial.X^2+Polynomial.X^4)*denseEncoded N data +
    (1+Polynomial.X^6)*denseOffset N+(1+Polynomial.X^2)*denseBase N

private theorem denseA_coeff (N n : ℕ) (hn : n ≤ N) :
    coeff n (naturalSeries (denseBase N)) = coeff n (row 0) := by
  rw [denseBase,naturalSeries_mul,naturalSeries_pow,pow_two, row_zero_eq]
  apply coeff_mul_transfer
  · intro j hj
    exact coeff_mul_transfer _ _ _ _ _
      (fun k hk => packedTri_coeff N k (hk.trans (hj.trans hn)))
      (fun k hk => packedTri_coeff N k (hk.trans (hj.trans hn)))
  · intro j hj
    have hj' := hj.trans hn
    rw [naturalSeries_coeff,denseGeom,geom,coeff_mk]
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,Nat.cast_sum,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    by_cases hd : 2 ∣ j
    · rw [ite_eq_left hd]
      obtain ⟨k,hk⟩ := hd
      rw [hk,sum_eq_single_of_mem k (by apply mem_range.mpr; omega)]
      · simp
      · intro a _ ha
        exact ite_eq_right (fun he => ha (by omega))
    · rw [ite_eq_right hd]
      exact sum_eq_zero (fun i _ => ite_eq_right (fun he => hd ⟨i,he⟩))

private theorem dense_base_eval (N b : ℕ) (hb : 2 ≤ b) :
    (denseBase N).eval b =
      (packedTriangles N).eval b ^ 2 * (((b^2)^(N/2+1)-1)/(b^2-1)) := by
  unfold denseBase denseGeom
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_finsetSum,Polynomial.eval_X,pow_mul]
  rw [Nat.geomSum_eq (show 2 ≤ b^2 by
    have h := Nat.pow_le_pow_left hb 2
    omega)]

private theorem denseOffset_eval (N b : ℕ) (hb : 2 ≤ b) :
    (denseOffset N).eval b = 50000*((b^(N+1)-1)/(b-1)) := by
  unfold denseOffset denseOnes
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_pow,
    Polynomial.eval_X,Nat.geomSum_eq hb]

private theorem denseLeft_eval_one_lt (N data : ℕ) (hN : N ≤ 9157)
    (hA : (denseBase N).eval 1 ≤ 100000000)
    (hD : ∀ j ≤ N, packedDigit packingBase j data < 65536) :
    (denseLeft N data).eval 1 < packingBase := by
  have hP : (denseEncoded N data).eval 1 ≤ 65535*(N+1) := by
    rw [denseEncoded, digitPolynomial, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one]
    have hP' : ∑ j ∈ range (N+1), packedDigit packingBase j data ≤
        ∑ _j ∈ range (N+1), (65535:ℕ) := by
      apply sum_le_sum
      intro j hj
      exact Nat.le_pred_of_lt (hD j (Nat.le_of_lt_succ (mem_range.mp hj)))
    simpa [mul_comm] using hP'
  have hO : (denseOffset N).eval 1 = 50000*(N+1) := by
    simp [denseOffset,denseOnes,mul_comm]
  simp only [denseLeft,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,one_pow,Polynomial.eval_one,Polynomial.eval_ofNat,hO]
  unfold packingBase
  omega

private theorem denseRight_eval_one_lt (N data : ℕ) (h : (denseLeft N data).eval 1 < packingBase) :
    (denseRight N data).eval 1 < packingBase := by
  have he : (denseRight N data).eval 1 = (denseLeft N data).eval 1 := by simp [denseRight,denseLeft]
  rw [he]
  exact h

def denseAValue (N : ℕ) : ℕ :=
  let t := triangleEvaluation N
  let e := (((packingBase^2)^(N/2+1)-1)/(packingBase^2-1))
  t^2*e

private def denseDataValue (N data : ℕ) : ℕ := data%packingBase^(N+1)

private def denseOffsetValue (N : ℕ) : ℕ := 50000*((packingBase^(N+1)-1)/(packingBase-1))

def denseModCheck (N data : ℕ) : Prop :=
    ((1+packingBase^6)*denseDataValue N data+
      (packingBase^2+packingBase^4)*denseOffsetValue N+2*packingBase*denseAValue N)%packingBase^(N+1) =
    ((packingBase^2+packingBase^4)*denseDataValue N data+
      (1+packingBase^6)*denseOffsetValue N+(1+packingBase^2)*denseAValue N)%packingBase^(N+1)

private theorem denseCoefficients_eq (N data n : ℕ) (hn : n ≤ N)
    (hbound : (denseLeft N data).eval 1 < packingBase)
    (hcheck : denseModCheck N data) : (denseLeft N data).coeff n = (denseRight N data).coeff n := by
  apply coeff_eq_of_eval_mod packingBase n N _ _ hbound (denseRight_eval_one_lt N data hbound) hn
  simp only [denseLeft,denseRight,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  rw [dense_base_eval _ _ (by decide),denseOffset_eval _ _ (by decide)]
  rw [show (denseEncoded N data).eval packingBase = denseDataValue N data by
    exact digitPolynomial_eval _ _ _]
  rw [← triangleEvaluation_eq]
  exact hcheck

private noncomputable def packedRowOne (N data : ℕ) : Series :=
  naturalSeries (denseEncoded N data)-naturalSeries (denseOffset N)

private theorem packedRowOne_ratio (N data n : ℕ) (hn : n ≤ N)
    (hbound : (denseLeft N data).eval 1 < packingBase) (hcheck : denseModCheck N data) :
    coeff n (((1-X^2)*(1-X^4))*packedRowOne N data) =
      coeff n ((1-X)^2 * naturalSeries (denseBase N)) := by
  have h : coeff n (naturalSeries (denseLeft N data)-naturalSeries (denseRight N data)) = 0 := by
    rw [map_sub,naturalSeries_coeff,naturalSeries_coeff,denseCoefficients_eq N data n hn hbound hcheck,sub_self]
  have he : naturalSeries (denseLeft N data)-naturalSeries (denseRight N data) =
      ((1-X^2)*(1-X^4))*packedRowOne N data-(1-X)^2*naturalSeries (denseBase N) := by
    unfold denseLeft denseRight packedRowOne
    simp only [map_add,map_mul,map_one,map_pow,map_ofNat,naturalSeries]
    simp only [RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_X,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]
    ring
  rw [he,map_sub] at h
  exact sub_eq_zero.mp h

private theorem packedRowOne_coef (N data n : ℕ) (hn : n ≤ N)
    (hbound : (denseLeft N data).eval 1 < packingBase) (hcheck : denseModCheck N data) :
    coeff n (packedRowOne N data) = coeff n (row 1) := by
  let a (n : ℕ) := coeff n (naturalSeries (denseBase N))
  let b (n : ℕ) := coeff n (packedRowOne N data)
  refine row_recurrence_unique 0 N a b (denseA_coeff N) ?_ n hn
  intro j hj
  have h := packedRowOne_ratio N data j hj hbound hcheck
  rw [show ((1-X^2)*(1-X^4))*packedRowOne N data =
      packedRowOne N data-X^2*packedRowOne N data-X^4*packedRowOne N data+X^6*packedRowOne N data by ring,
    show (1-X)^2*naturalSeries (denseBase N) =
      naturalSeries (denseBase N)-X^1*naturalSeries (denseBase N)-X^1*naturalSeries (denseBase N)+
        X^2*naturalSeries (denseBase N) by ring] at h
  simp only [map_add,map_sub,coeff_X_pow_mul'] at h
  change b j-back b 2 j-back b 4 j+back b 6 j = a j-back a 1 j-back a 1 j+back a 2 j at h
  change b j = a j-2*back a 1 j+back a 2 j+back b 2 j+back b 4 j-back b 6 j
  linarith only [h]

private theorem packedRowOne_le (N data n : ℕ) (hn : n ≤ N)
    (hD : packedDigit packingBase n data < 65536) : coeff n (packedRowOne N data) ≤ 15535 := by
  unfold packedRowOne
  rw [map_sub,naturalSeries_coeff,naturalSeries_coeff]
  have he : (denseOffset N).coeff n = 50000 := by
    unfold denseOffset denseOnes
    rw [Polynomial.coeff_C_mul,Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [sum_eq_single_of_mem n (by apply mem_range.mpr; omega)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  rw [he,denseEncoded,digitPolynomial_coeff,ite_eq_left (by omega)]
  omega

private theorem concreteDigits (j : ℕ) (hj : j ≤ 9157) :
    packedDigit packingBase j denseEncodedData < 65536 :=
  denseEncodedDigitSmall j (by omega)

private theorem denseBase_bound (N : ℕ) (hN : N ≤ 9157) : (denseBase N).eval 1 ≤ 100000000 := by
  have htri : triangularSearchBound N ≤ 135 := by
    have h : N < tri 135 := by
      have hval : tri 135 = 9180 := by norm_num [tri,Nat.choose_two_right]
      omega
    exact Nat.le_of_not_gt (mt (triangularSearchBound_spec 135 N).mpr (not_le_of_gt h))
  have hgeo : N/2+1 ≤ 4580 := by omega
  simp only [denseBase,denseGeom,packedTriangles,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_finsetSum,Polynomial.eval_X,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left htri 2) hgeo).trans (by decide)

private theorem concreteDenseCheck : denseModCheck 9157 denseEncodedData := by
  unfold denseModCheck
  decide +kernel

theorem denseIntervalNegative (m : ℕ) (hl : 1001 ≤ m) (hu : m ≤ 3581)
    (hthird : coeff 1995 (row 2) = (-167524:ℤ)) :
    ∃ n : ℕ, actual m n < 0 := by
  refine ⟨5*m+1995, negative_from_three_rows m 1995 15535 (by omega) (by omega) ?_ ?_⟩
  · have hb := denseLeft_eval_one_lt 9157 denseEncodedData (by decide) (denseBase_bound 9157 le_rfl) concreteDigits
    rw [← packedRowOne_coef 9157 denseEncodedData (2*m+1995) (by omega) hb concreteDenseCheck]
    exact packedRowOne_le 9157 denseEncodedData _ (by omega) (concreteDigits _ (by omega))
  · rw [hthird]
    omega


end TwoColorWindow
