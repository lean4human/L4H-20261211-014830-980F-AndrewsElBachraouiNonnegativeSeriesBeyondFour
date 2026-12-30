import FinitePackedPolynomial
import FiniteThirdRow
import FiniteBaseBinary

namespace TwoColorWindow

open Finset PowerSeries

private def evalPackedTri (a : ℕ) : ℕ := (a+1)*a/2

private theorem evalPackedTri_eq (a : ℕ) : evalPackedTri a = tri a := by
  simp [evalPackedTri,tri,Nat.choose_two_right]

noncomputable def naturalSeries : Polynomial ℕ →+* Series :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Nat.castRingHom ℤ))

theorem naturalSeries_coeff (p : Polynomial ℕ) (n : ℕ) :
    coeff n (naturalSeries p) = (p.coeff n:ℤ) := by
  simp [naturalSeries,Polynomial.coeff_coe,Polynomial.coe_mapRingHom]

theorem naturalSeries_mul (a b : Polynomial ℕ) :
    naturalSeries (a*b) = naturalSeries a*naturalSeries b := by
  exact map_mul naturalSeries a b

theorem naturalSeries_pow (a : Polynomial ℕ) (k : ℕ) :
    naturalSeries (a^k) = naturalSeries a^k := by
  exact map_pow naturalSeries a k

noncomputable def packedTriangles (n : ℕ) : Polynomial ℕ :=
  ∑ a ∈ range (triangularSearchBound n), Polynomial.X^(evalPackedTri a)

private noncomputable def packedGeometry (n : ℕ) : Polynomial ℕ :=
  ∑ j ∈ range (n/12+1), Polynomial.X^(12*j)

private def numeratorPart (positive : Bool) (d : ℕ) : ℕ :=
  let v := numeratorCoefficient d
  if positive then v.toNat else (-v).toNat

private noncomputable def packedNumeratorPoly (positive : Bool) : Polynomial ℕ :=
  ∑ d ∈ range 51, Polynomial.C (numeratorPart positive d)*Polynomial.X^d

private noncomputable def packedPolynomial (n : ℕ) (positive : Bool) : Polynomial ℕ :=
  packedTriangles n^2*packedGeometry n^5*packedNumeratorPoly positive

theorem packedTri_coeff (n j : ℕ) (hj : j ≤ n) :
    coeff j (naturalSeries (packedTriangles n)) = coeff j triSeries := by
  rw [naturalSeries_coeff,packedTriangles,← coeff_triPoly j n hj]
  simp only [triPoly, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    coeff_X_pow, evalPackedTri_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsub := range_subset_range.mpr (triangularSearchBound_le n)
  apply sum_subset hsub
  intro a _ ha
  have htri : n < tri a := not_le.mp (mt (triangularSearchBound_spec _ _).mp (mt mem_range.mpr ha))
  simp [show j ≠ tri a by omega]

private theorem packedGeom_coeff (n j : ℕ) (hj : j ≤ n) :
    coeff j (naturalSeries (packedGeometry n)) = coeff j (geom 12) := by
  rw [naturalSeries_coeff,packedGeometry,geom,coeff_mk]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  by_cases hd : 12 ∣ j
  · rw [ite_eq_left hd]
    obtain ⟨k,hk⟩ := hd
    rw [hk]
    rw [sum_eq_single_of_mem k (by apply mem_range.mpr; omega)]
    · simp
    · intro a _ ha
      exact ite_eq_right (fun h => ha (by omega))
  · rw [ite_eq_right hd]
    apply sum_eq_zero
    intro k _
    exact ite_eq_right (fun h => hd ⟨k,by omega⟩)

private theorem packedNumerator_eq :
    naturalSeries (packedNumeratorPoly true) - naturalSeries (packedNumeratorPoly false) =
      rowTwoNumerator := by
  rw [rowTwoNumerator_sum]
  simp only [packedNumeratorPoly,map_sum,map_mul,map_pow,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  have hn (b : Bool) : naturalSeries (Polynomial.C (numeratorPart b d)) =
      C (numeratorPart b d:ℤ) := by
    simp [naturalSeries]
  have hx : naturalSeries Polynomial.X = X := by
    simp [naturalSeries]
  rw [hn true,hn false,hx,← sub_mul,← map_sub]
  congr 2
  exact Int.toNat_sub_toNat_neg _

theorem coeff_mul_transfer (n : ℕ) (u v u' v' : Series)
    (hu : ∀ j ≤ n, coeff j u = coeff j u') (hv : ∀ j ≤ n, coeff j v = coeff j v') :
    coeff n (u*v) = coeff n (u'*v') := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hu p.1 (by omega),hv p.2 (by omega)]

private theorem packedPolynomial_difference (n : ℕ) :
    ((packedPolynomial n true).coeff n:ℤ)-((packedPolynomial n false).coeff n:ℤ) =
      coeff n (row 2) := by
  rw [← naturalSeries_coeff, ← naturalSeries_coeff, ← map_sub]
  unfold packedPolynomial
  simp only [naturalSeries_mul,naturalSeries_pow,← mul_sub,packedNumerator_eq]
  rw [row_two_eq_kernel]
  let s := naturalSeries (packedTriangles n)
  let e := naturalSeries (packedGeometry n)
  have hm : ∀ j ≤ n, coeff j (s^2) = coeff j (triSeries*triSeries) := by
    intro j hj
    rw [pow_two]
    exact coeff_mul_transfer _ _ _ _ _ (fun k hk => packedTri_coeff n k (hk.trans hj))
      (fun k hk => packedTri_coeff n k (hk.trans hj))
  have hg : ∀ k j : ℕ, j ≤ n → coeff j (e^k) = coeff j (geom 12^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj
      rw [pow_succ,pow_succ]
      exact coeff_mul_transfer _ _ _ _ _ (fun l hl => ih l (hl.trans hj))
        (fun l hl => packedGeom_coeff n l (hl.trans hj))
  rw [show (triSeries*triSeries)*(rowTwoNumerator*geom 12^5) =
      ((triSeries*triSeries)*geom 12^5)*rowTwoNumerator by ac_rfl]
  exact coeff_mul_transfer _ _ _ _ _ (fun j hj =>
    coeff_mul_transfer _ _ _ _ _ (fun k hk => hm k (hk.trans hj))
      (fun k hk => hg 5 k (hk.trans hj))) fun _ _ => rfl

def packingBase : ℕ := 2^128

private theorem packedPolynomial_eval_one (n : ℕ) (positive : Bool) (hn : n ≤ 200000) :
    (packedPolynomial n positive).eval 1 < packingBase := by
  simp only [packedPolynomial,packedTriangles,packedGeometry,packedNumeratorPoly,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_finsetSum,Polynomial.eval_X,
    one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Polynomial.eval_C]
  have hb : triangularSearchBound n ≤ 200001 := (triangularSearchBound_le n).trans (by omega)
  have hq : n/12+1 ≤ 17000 := by omega
  have hm : (∑ d ∈ range 51, numeratorPart positive d) ≤ 1000000 := by
    cases positive <;> decide
  calc
    _ ≤ 200001^2*17000^5*1000000 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb 2) (Nat.pow_le_pow_left hq 5)) hm
    _ < _ := by decide

private def toBit (n : ℕ) : ℕ := 1 <<< (128*n)

private theorem toBit_eq (n : ℕ) : toBit n = packingBase^n := by
  rw [toBit, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

private def balancedNatSum (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ → ℕ
  | 0, count => if count=0 then 0 else f start
  | fuel+1, count =>
    if count≤1 then
      if count=0 then 0 else f start
    else
      let half := count/2
      balancedNatSum f start fuel half + balancedNatSum f (start+half) fuel (count-half)

private theorem balancedNatSum_eq (f : ℕ → ℕ) (fuel start count : ℕ) (h : count ≤ fuel+1) :
    balancedNatSum f start fuel count = ∑ j ∈ range count, f (start+j) := by
  induction fuel generalizing start count with
  | zero =>
    interval_cases count <;> simp [balancedNatSum]
  | succ fuel ih =>
    rw [balancedNatSum]
    by_cases hc : count ≤ 1
    · interval_cases count <;> simp
    · rw [ite_eq_right hc]
      dsimp only
      have h₁ : count/2 ≤ fuel+1 := by omega
      have h₂ : count-count/2 ≤ fuel+1 := by omega
      rw [ih _ _ h₁, ih _ _ h₂]
      conv_rhs => rw [show count = count/2+(count-count/2) by omega]
      rw [sum_range_add]
      simp only [Nat.add_assoc]

def triangleEvaluation (n : ℕ) : ℕ :=
  let bound := triangularSearchBound n
  balancedNatSum (fun a => toBit (evalPackedTri a)) 0 bound bound

private def geometryEvaluation (n : ℕ) : ℕ :=
  (toBit (12*(n/12+1))-1)/(toBit 12-1)

private def numeratorEvaluation (positive : Bool) : ℕ :=
  (List.range 51).foldl (fun total d => total+numeratorPart positive d*toBit d) 0

private theorem fold_nat_eq (f : ℕ → ℕ) (count : ℕ) :
    (List.range count).foldl (fun total k => total+f k) 0 = ∑ j ∈ range count, f j := by
  have hh : ∀ (l : List ℕ) (a : ℕ),
      l.foldl (fun total k => total+f k) a = a+(l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
      omega
  rw [hh,zero_add]
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

theorem triangleEvaluation_eq (n : ℕ) :
    triangleEvaluation n = (packedTriangles n).eval packingBase := by
  unfold triangleEvaluation
  rw [balancedNatSum_eq _ _ _ _ (by omega)]
  simp only [zero_add,toBit_eq,packedTriangles,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X]

private theorem geometryEvaluation_eq (n : ℕ) :
    geometryEvaluation n = (packedGeometry n).eval packingBase := by
  unfold geometryEvaluation packedGeometry
  simp only [toBit_eq,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X,pow_mul]
  exact (Nat.geomSum_eq (by decide : 2 ≤ packingBase^12) _).symm

private theorem numeratorEvaluation_eq (positive : Bool) :
    numeratorEvaluation positive = (packedNumeratorPoly positive).eval packingBase := by
  simp only [numeratorEvaluation,fold_nat_eq,toBit_eq,packedNumeratorPoly,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]

private def packedRaw (n : ℕ) (positive : Bool) : ℕ :=
  let modulus := toBit (n+1)
  let t := triangleEvaluation n
  let e := geometryEvaluation n
  let s := e*e%modulus
  let q := s*s%modulus
  let g := q*e%modulus
  ((t*t%modulus)*g%modulus*numeratorEvaluation positive)%modulus

private theorem packedRaw_eq (n : ℕ) (positive : Bool) :
    packedRaw n positive = ((packedPolynomial n positive).eval packingBase) % toBit (n+1) := by
  unfold packedRaw packedPolynomial
  simp only [triangleEvaluation_eq,geometryEvaluation_eq,numeratorEvaluation_eq,Polynomial.eval_mul,Polynomial.eval_pow]
  let m := toBit (n+1)
  let t := (packedTriangles n).eval packingBase
  let e := (packedGeometry n).eval packingBase
  let a := (packedNumeratorPoly positive).eval packingBase
  change ((t*t%m)*(((e*e%m)*(e*e%m)%m)*e%m)%m*a)%m = (t^2*e^5*a)%m
  have ht : t*t%m ≡ t^2 [MOD m] := by simpa only [pow_two] using Nat.mod_modEq (t*t) m
  have he : e*e%m ≡ e^2 [MOD m] := by simpa only [pow_two] using Nat.mod_modEq (e*e) m
  have hq : (e*e%m)*(e*e%m)%m ≡ e^4 [MOD m] := by
    have h := (Nat.mod_modEq ((e*e%m)*(e*e%m)) m).trans (he.mul he)
    simpa only [← pow_add] using h
  have hg : ((e*e%m)*(e*e%m)%m)*e%m ≡ e^5 [MOD m] := by
    have h := (Nat.mod_modEq (((e*e%m)*(e*e%m)%m)*e) m).trans (hq.mul_right e)
    simpa only [pow_succ] using h
  have hx := (Nat.mod_modEq ((t*t%m)*((((e*e%m)*(e*e%m)%m)*e)%m)) m).trans (ht.mul hg)
  simpa only [Nat.ModEq,Nat.mod_mod] using hx.mul_right a

def packedThirdCoefficient (n : ℕ) : ℤ :=
  (((packedRaw n true)/(toBit n):ℕ):ℤ)-(((packedRaw n false)/(toBit n):ℕ):ℤ)

theorem packedThirdCoefficient_eq (n : ℕ) (hn : n ≤ 200000) :
    packedThirdCoefficient n = coeff n (row 2) := by
  have hpos (b : Bool) : packedRaw n b / toBit n = (packedPolynomial n b).coeff n := by
    rw [packedRaw_eq, toBit_eq (n+1), toBit_eq n, pow_succ, Nat.mod_mul_right_div_self]
    exact packedDigit_of_small_eval packingBase (packedPolynomial n b) n
      (packedPolynomial_eval_one n b hn)
  rw [packedThirdCoefficient,hpos true,hpos false,packedPolynomial_difference]


end TwoColorWindow
