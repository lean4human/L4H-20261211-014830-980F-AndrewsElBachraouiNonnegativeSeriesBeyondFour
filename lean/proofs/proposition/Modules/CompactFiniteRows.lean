import FiniteRows
import PackedThirdPolynomial
import FinitePackedDigits

namespace TwoColorWindow
namespace CompactFiniteRows

open Finset PowerSeries

def base : ℕ := 2^64

def bias : ℕ := 2^34

private noncomputable def maskPoly (count : ℕ) : Polynomial ℕ :=
  ∑ i ∈ range count, Polynomial.C ((2^29-1)<<<35)*Polynomial.X^i

def mask (count : ℕ) : ℕ := ((2^29-1)<<<35)*((base^count-1)/(base-1))

private theorem maskPoly_coeff (count j : ℕ) :
    (maskPoly count).coeff j = if j<count then (2^29-1)<<<35 else 0 := by
  simp only [maskPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : j<count
  · rw [ite_eq_left h, sum_eq_single_of_mem j (mem_range.mpr h)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro k hk
    exact ite_eq_right (by have := mem_range.mp hk; omega)

private theorem mask_eval (count : ℕ) : (maskPoly count).eval base = mask count := by
  simp only [maskPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← mul_sum]
  rw [Nat.geomSum_eq (by decide : 2 ≤ base) _]
  rfl

private theorem digit_bit (data j k : ℕ) : (packedDigit base j data).testBit k =
    (decide (k<64) && data.testBit (k+64*j)) := by
  simp only [packedDigit, base, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem digit_small (data count : ℕ) (h : data &&& mask count = 0)
    (j : ℕ) (hj : j < count) : packedDigit base j data < 2^35 := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [digit_bit]
  by_cases hb : k < 64
  · have value := packedDigit_eq_coeff base (by decide) (maskPoly count)
      (fun i => by rw [maskPoly_coeff]; split <;> decide) j
    rw [mask_eval, maskPoly_coeff, ite_eq_left hj] at value
    have bit : (mask count).testBit (k+64*j) = true := by
      have goal := congrArg (fun z : ℕ => z.testBit k) value
      have hm : Nat.testBit (((2^29:ℕ)-1)<<<35) k = true := by
        rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
        simp [hk, show k-35 < 29 by omega]
      rw [digit_bit, decide_eq_true hb, Bool.true_and, hm] at goal
      exact goal
    have hz := congrArg (fun z : ℕ => z.testBit (k+64*j)) h
    rw [Nat.testBit_and, bit, Bool.and_true] at hz
    simpa [hb] using hz
  · simp [hb]

def read (data n : ℕ) : ℤ := (packedDigit base n data : ℤ) - (bias : ℤ)

private noncomputable def seriesPoly (N data : ℕ) : Polynomial ℕ :=
  digitPolynomial base data (N+1)

private noncomputable def biasPoly (N : ℕ) : Polynomial ℕ :=
  Polynomial.C bias * ∑ i ∈ range (N+1), Polynomial.X^i

def biasValue (N : ℕ) : ℕ := bias*((base^(N+1)-1)/(base-1))

private theorem biasPoly_eval (N : ℕ) : (biasPoly N).eval base = biasValue N := by
  simp only [biasPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.geomSum_eq (by decide : 2 ≤ base)]
  rfl

private theorem biasPoly_coeff (N n : ℕ) (hn : n ≤ N) : (biasPoly N).coeff n = bias := by
  rw [biasPoly, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]

private theorem series_eval_one (N data : ℕ) (hd : data &&& mask (N+1) = 0) :
    (seriesPoly N data).eval 1 ≤ (2^35)*(N+1) := by
  simp only [seriesPoly, digitPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  have h := sum_le_sum (s := range (N+1)) (g := fun _ => 2^35)
    (fun j hj => (digit_small data (N+1) hd j (mem_range.mp hj)).le)
  simpa [mul_comm] using h

private theorem bias_eval_one (N : ℕ) : (biasPoly N).eval 1 = bias*(N+1) := by
  simp [biasPoly, mul_comm]

private noncomputable def basePoly (N : ℕ) : Polynomial ℕ :=
  packedTriangles N ^ 2 * ∑ j ∈ range (N/2+1), Polynomial.X^(2*j)

private theorem basePoly_coeff (N n : ℕ) (hn : n ≤ N) :
    coeff n (naturalSeries (basePoly N)) = coeff n (row 0) := by
  rw [basePoly, naturalSeries_mul, naturalSeries_pow, pow_two, row_zero_eq]
  apply coeff_mul_transfer
  · intro j hj
    exact coeff_mul_transfer _ _ _ _ _
      (fun k hk => packedTri_coeff N k (hk.trans (hj.trans hn)))
      (fun k hk => packedTri_coeff N k (hk.trans (hj.trans hn)))
  · intro j hj
    have hj' := hj.trans hn
    rw [naturalSeries_coeff, geom, coeff_mk]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases hd : 2 ∣ j
    · rw [ite_eq_left hd]
      obtain ⟨k,hk⟩ := hd
      rw [hk, sum_eq_single_of_mem k (by apply mem_range.mpr; omega)]
      · simp
      · intro a _ ha
        exact ite_eq_right (fun he => ha (by omega))
    · rw [ite_eq_right hd]
      exact sum_eq_zero (fun i _ => ite_eq_right (fun he => hd ⟨i,he⟩))

private def baseValue (N : ℕ) : ℕ :=
  (sumInitialNat (fun a => base ^ ((a+1)*a/2)) (triangularSearchBound N))^2 *
    (((base^2)^(N/2+1)-1)/(base^2-1))
where
  sumInitialNat (f : ℕ → ℕ) : ℕ → ℕ
    | 0 => 0
    | n+1 => sumInitialNat f n + f n

private theorem baseValue_sum (f : ℕ → ℕ) (n : ℕ) :
    baseValue.sumInitialNat f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [baseValue.sumInitialNat]
  | succ n ih => rw [baseValue.sumInitialNat, sum_range_succ, ih]

private theorem basePoly_eval (N : ℕ) : (basePoly N).eval base = baseValue N := by
  simp only [basePoly, baseValue, packedTriangles, baseValue_sum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_finsetSum, Polynomial.eval_X, pow_mul]
  rw [Nat.geomSum_eq (by decide : 2 ≤ base^2) _]
  rfl

private theorem basePoly_bound (N : ℕ) (hN : N ≤ 5000) :
    (basePoly N).eval 1 ≤ 200000000000 := by
  simp only [basePoly, packedTriangles, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_finsetSum, Polynomial.eval_X, one_pow, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left ((triangularSearchBound_le N).trans (show N+1 ≤ 5001 by omega)) 2)
    (show N/2+1 ≤ 2501 by omega)).trans (by decide)

def baseCheck (N data : ℕ) : Prop :=
  data % base^(N+1) = (baseValue N + biasValue N) % base^(N+1)

instance (N data : ℕ) : Decidable (baseCheck N data) := by
  unfold baseCheck
  infer_instance

theorem base_correct (N data n : ℕ) (hN : N ≤ 5000) (hn : n ≤ N)
    (hdata : data &&& mask (N+1) = 0) (h : baseCheck N data) :
    read data n = binaryBase n := by
  have sBound := series_eval_one N data hdata
  have bBound := basePoly_bound N hN
  have hs : (seriesPoly N data).eval 1 < base := by unfold base at *; omega
  have hb : (basePoly N + biasPoly N).eval 1 < base := by
    simp only [Polynomial.eval_add, bias_eval_one]
    unfold base bias at *
    omega
  have eq := coeff_eq_of_eval_mod base n N _ _ hs hb hn (by
    simp only [seriesPoly, digitPolynomial_eval, Polynomial.eval_add, basePoly_eval, biasPoly_eval, Nat.mod_mod]
    exact h)
  rw [seriesPoly, digitPolynomial_coeff, ite_eq_left (by omega), Polynomial.coeff_add,
    biasPoly_coeff N n hn] at eq
  rw [read, eq, binaryBase_eq, ← basePoly_coeff N n hn]
  simp [naturalSeries_coeff]

private noncomputable def leftPoly (N j a b : ℕ) : Polynomial ℕ :=
  (1+Polynomial.X^(4*j+6))*seriesPoly N b + (Polynomial.X^(2*j+2)+Polynomial.X^(2*j+4))*biasPoly N +
    (2*Polynomial.X^(2*j+1))*seriesPoly N a + (1+Polynomial.X^(4*j+2))*biasPoly N

private noncomputable def rightPoly (N j a b : ℕ) : Polynomial ℕ :=
  (Polynomial.X^(2*j+2)+Polynomial.X^(2*j+4))*seriesPoly N b + (1+Polynomial.X^(4*j+6))*biasPoly N +
    (1+Polynomial.X^(4*j+2))*seriesPoly N a + (2*Polynomial.X^(2*j+1))*biasPoly N

def stepCheck (N j a b : ℕ) : Prop :=
  let r := base^(N+1)
  let a' := a % r
  let b' := b % r
  let v := biasValue N
  let uv := base^(2*j+2)+base^(2*j+4)
  let pq := 2*base^(2*j+1)
  let p2 := 1+base^(4*j+2)
  let uv2 := 1+base^(4*j+6)
  (uv2*b'+uv*v+pq*a'+p2*v)%r = (uv*b'+uv2*v+p2*a'+pq*v)%r

instance (N j a b : ℕ) : Decidable (stepCheck N j a b) := by
  unfold stepCheck
  infer_instance

private theorem stepPoly_coeff (N j a b n : ℕ) (hN : N ≤ 5000) (hn : n ≤ N)
    (ha : a &&& mask (N+1) = 0) (hb : b &&& mask (N+1) = 0)
    (h : stepCheck N j a b) : (leftPoly N j a b).coeff n = (rightPoly N j a b).coeff n := by
  have aBound := series_eval_one N a ha
  have bBound := series_eval_one N b hb
  have bounds : (leftPoly N j a b).eval 1 < base ∧ (rightPoly N j a b).eval 1 < base := by
    simp only [leftPoly, rightPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, one_pow, bias_eval_one]
    unfold base bias at *
    omega
  apply coeff_eq_of_eval_mod base n N _ _ bounds.1 bounds.2 hn
  simp only [leftPoly, rightPoly, seriesPoly, digitPolynomial_eval, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, biasPoly_eval]
  exact h

private noncomputable def packedSeries (N data : ℕ) : Series :=
  naturalSeries (seriesPoly N data) - naturalSeries (biasPoly N)

private theorem packedSeries_coeff (N data n : ℕ) (hn : n ≤ N) :
    coeff n (packedSeries N data) = read data n := by
  rw [packedSeries, map_sub, naturalSeries_coeff, naturalSeries_coeff, biasPoly_coeff N n hn,
    seriesPoly, digitPolynomial_coeff, ite_eq_left (by omega)]
  rfl

theorem step_correct (N j a b n : ℕ) (hN : N ≤ 5000) (hn : n ≤ N)
    (ha : a &&& mask (N+1) = 0) (hb : b &&& mask (N+1) = 0)
    (h : stepCheck N j a b) :
    read b n = read a n - 2*back (read a) (2*j+1) n + back (read a) (2*j+1+(2*j+1)) n
      + back (read b) (2*j+2) n + back (read b) (2*j+4) n - back (read b) (2*j+2+(2*j+4)) n := by
  let d := 2*j+1
  let u := 2*j+2
  let v := 2*j+4
  let A := packedSeries N a
  let B := packedSeries N b
  have core : coeff n (naturalSeries (leftPoly N j a b)-naturalSeries (rightPoly N j a b)) = 0 := by
    rw [map_sub, naturalSeries_coeff, naturalSeries_coeff, stepPoly_coeff N j a b n hN hn ha hb h, sub_self]
  have hEq : naturalSeries (leftPoly N j a b)-naturalSeries (rightPoly N j a b) =
      (B - PowerSeries.X^u*B - PowerSeries.X^v*B + PowerSeries.X^(u+v)*B) -
        (A-2*(PowerSeries.X^d*A)+PowerSeries.X^(d+d)*A) := by
    have huv : 4*j+6 = u+v := by dsimp [u,v]; omega
    have hdd : 4*j+2 = d+d := by dsimp [d]; omega
    unfold leftPoly rightPoly A B packedSeries
    rw [huv, hdd]
    simp only [map_add, map_mul, map_one, map_pow, map_ofNat, naturalSeries]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    change _ = _
    ring
  rw [hEq, map_sub] at core
  have e := sub_eq_zero.mp core
  have hA : ∀ i ≤ n, coeff i A = read a i := fun _ hi => packedSeries_coeff N a _ (hi.trans hn)
  have hB : ∀ i ≤ n, coeff i B = read b i := fun _ hi => packedSeries_coeff N b _ (hi.trans hn)
  have shift (z : Series) (data k : ℕ) (hz : ∀ i ≤ n, coeff i z = read data i) :
      coeff n (PowerSeries.X^k*z) = back (read data) k n := by
    rw [PowerSeries.coeff_X_pow_mul', back]
    split
    · exact hz _ (Nat.sub_le _ _)
    · rfl
  have twice : coeff n ((2:Series)*(PowerSeries.X^d*A)) = 2*back (read a) d n := by
    rw [show (2:Series) = PowerSeries.C 2 by simp, coeff_C_mul, shift A a d hA]
  simp only [map_add, map_sub] at e
  rw [hB _ le_rfl, hA _ le_rfl, shift B b u hB, shift B b v hB,
    shift B b (u+v) hB, twice, shift A a (d+d) hA] at e
  change read b n = read a n - 2*back (read a) d n + back (read a) (d+d) n
      + back (read b) u n + back (read b) v n - back (read b) (u+v) n
  linarith only [e]

end CompactFiniteRows
end TwoColorWindow
