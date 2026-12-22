import Mathlib
import ThetaRecurrence

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology

namespace PartitionParity

noncomputable def reciprocalRow (a z n : ℕ) : PS :=
  X^(z*n) * ∏ j ∈ range (n+1), inverseFactor (a+2*j)

theorem reciprocalRow_zero (a z : ℕ) : reciprocalRow a z 0 = inverseFactor a := by
  simp [reciprocalRow]

theorem reciprocalRow_first (a z n : ℕ) (ha : 0 < a) :
    (1+X^a) * reciprocalRow a z (n+1) = X^z * reciprocalRow (a+2) z n := by
  unfold reciprocalRow
  rw [Finset.prod_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  have hprod :
      (∏ i ∈ range (n+1), inverseFactor (a+2*(i+1))) =
        ∏ i ∈ range (n+1), inverseFactor (a+2+2*i) := by
    apply prod_congr rfl
    intro j _
    congr 1
    omega
  rw [hprod, Nat.mul_succ, pow_add]
  calc
    _ = ((1+X^a) * inverseFactor a) *
      (X^z * (X^(z*n) * ∏ j ∈ range (n+1), inverseFactor (a+2+2*j))) := by ring
    _ = _ := by rw [factor_inverse _ ha, one_mul]

theorem reciprocalRow_last (a z n : ℕ) (ha : 0 < a) :
    (1 + X^(a+2*(n+1))) * reciprocalRow a z (n+1) = X^z * reciprocalRow a z n := by
  unfold reciprocalRow
  rw [prod_range_succ, Nat.mul_succ, pow_add]
  calc
    _ = ((1+X^(a+2*(n+1))) * inverseFactor (a+2*(n+1))) *
      (X^z * (X^(z*n) * ∏ j ∈ range (n+1), inverseFactor (a+2*j))) := by ring
    _ = _ := by rw [factor_inverse _ (by omega), one_mul]

theorem reciprocalRow_scale (a z n : ℕ) :
    X^(2*n) * reciprocalRow a z n = reciprocalRow a (z+2) n := by
  unfold reciprocalRow
  rw [← mul_assoc, ← pow_add, Nat.add_mul, Nat.add_comm (2*n)]

theorem summable_reciprocalRow (a z : ℕ) (hz : 0 < z) : Summable (reciprocalRow a z) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic d).subset ?_
  intro n hn
  by_contra hnd
  change ¬n ≤ d at hnd
  have hzero : coeff d (reciprocalRow a z n) = 0 := by
    rw [reciprocalRow, coeff_X_pow_mul', ite_eq_right (by nlinarith)]
  exact hn hzero

noncomputable def reciprocalSum (a z : ℕ) : PS := ∑' n, reciprocalRow a z n

theorem reciprocalSum_first (a z : ℕ) (ha : 0 < a) (hz : 0 < z) :
    (1+X^a) * reciprocalSum a z = 1 + X^z * reciprocalSum (a+2) z := by
  have h := summable_reciprocalRow a z hz
  have hs := (summable_nat_add_iff 1).2 h
  rw [reciprocalSum, ← h.sum_add_tsum_nat_add 1, sum_range_one, mul_add,
    reciprocalRow_zero, factor_inverse _ ha, ← hs.tsum_mul_left]
  simp_rw [reciprocalRow_first a z _ ha]
  rw [(summable_reciprocalRow (a+2) z hz).tsum_mul_left, reciprocalSum]

theorem reciprocalSum_second (a z : ℕ) (ha : 0 < a) (hz : 0 < z) :
    (1+X^z) * reciprocalSum a z = 1 + X^a * reciprocalSum a (z+2) := by
  have h := summable_reciprocalRow a z hz
  have hnew := summable_reciprocalRow a (z+2) (by omega)
  have ht := (summable_nat_add_iff 1).2 h
  have hnewt := (summable_nat_add_iff 1).2 hnew
  have hrow (n : ℕ) :
      reciprocalRow a z (n+1) + X^z * reciprocalRow a z n =
        X^a * reciprocalRow a (z+2) (n+1) := by
    rw [← reciprocalRow_last a z n ha, add_mul, one_mul, ← add_assoc, add_self_zero, zero_add,
      pow_add, mul_assoc, reciprocalRow_scale]
  have hsum : (∑' n, (reciprocalRow a z (n+1) + X^z * reciprocalRow a z n)) =
      ∑' n, (X^a * reciprocalRow a (z+2) (n+1)) := tsum_congr hrow
  rw [ht.tsum_add (h.mul_left _), h.tsum_mul_left, hnewt.tsum_mul_left] at hsum
  have hzero : 1 + X^a * reciprocalRow a (z+2) 0 = reciprocalRow a z 0 := by
    simp only [reciprocalRow_zero]
    nth_rw 1 [← factor_inverse a ha]
    rw [add_mul, one_mul, add_assoc, add_self_zero, add_zero]
  rw [add_mul, one_mul, reciprocalSum]
  nth_rw 1 [← h.sum_add_tsum_nat_add 1]
  rw [sum_range_one, add_assoc, hsum, reciprocalSum, ← hnew.sum_add_tsum_nat_add 1,
    sum_range_one, mul_add, ← add_assoc, hzero]

theorem reciprocalSum_diagonal (a : ℕ) (ha : 0 < a) :
    (1+X^(2*a)) * reciprocalSum a a = 1 + X^(2*a+2) * reciprocalSum (a+2) (a+2) := by
  rw [← square_factor a, pow_two, mul_assoc, reciprocalSum_first a a ha ha,
    mul_add, mul_one, ← mul_assoc, mul_comm (1 + X^a) (X^a : PS), mul_assoc,
    reciprocalSum_second (a+2) a (by omega) ha, mul_add, mul_one,
    add_assoc (1 : PS) (X^a), ← add_assoc (X^a : PS) (X^a : PS), add_self_zero, zero_add,
    ← mul_assoc, ← pow_add, show a+(a+2) = 2*a+2 by omega]

noncomputable def diagonalRow (a n : ℕ) : PS :=
  X^(2*a*n + 2*n^2) * ∏ j ∈ range (n+1), inverseFactor (2*a+4*j)

theorem diagonalRow_succ (a n : ℕ) (ha : 0 < a) :
    (1+X^(2*a)) * diagonalRow a (n+1) =
      X^(2*a+2) * diagonalRow (a+2) n := by
  unfold diagonalRow
  rw [prod_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  have hprod :
      (∏ i ∈ range (n+1), inverseFactor (2*a+4*(i+1))) =
        ∏ i ∈ range (n+1), inverseFactor (2*(a+2)+4*i) := by
    apply prod_congr rfl
    intro j _
    congr 1
    omega
  rw [hprod, show 2*a*(n+1)+2*(n+1)^2 = (2*a+2)+(2*(a+2)*n+2*n^2) by ring, pow_add]
  calc
    _ = ((1+X^(2*a)) * inverseFactor (2*a)) *
        (X^(2*a+2) * (X^(2*(a+2)*n+2*n^2) *
          ∏ j ∈ range (n+1), inverseFactor (2*(a+2)+4*j))) := by ring
    _ = _ := by rw [factor_inverse _ (by omega), one_mul]

theorem summable_diagonalRow (a : ℕ) : Summable (diagonalRow a) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic d).subset ?_
  intro n hn
  by_contra hnd
  change ¬ n ≤ d at hnd
  have hzero : coeff d (diagonalRow a n) = 0 := by
    rw [diagonalRow, coeff_X_pow_mul', ite_eq_right (by nlinarith)]
  exact hn hzero

noncomputable def diagonalSum (a : ℕ) : PS := ∑' n, diagonalRow a n

theorem diagonalSum_step (a : ℕ) (ha : 0 < a) :
    (1+X^(2*a)) * diagonalSum a = 1 + X^(2*a+2) * diagonalSum (a+2) := by
  have h := summable_diagonalRow a
  have ht := (summable_nat_add_iff 1).2 h
  unfold diagonalSum
  nth_rw 1 [← h.sum_add_tsum_nat_add 1]
  rw [sum_range_one, mul_add, show diagonalRow a 0 = inverseFactor (2*a) by simp [diagonalRow],
    factor_inverse _ (by omega), ← ht.tsum_mul_left]
  simp_rw [diagonalRow_succ a _ ha]
  rw [(summable_diagonalRow (a+2)).tsum_mul_left]

theorem coeff_reciprocal_diagonal (d a : ℕ) (ha : 0 < a) :
    coeff d (reciprocalSum a a) = coeff d (diagonalSum a) := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    have hr := congrArg (coeff d (R := ZMod 2)) (reciprocalSum_diagonal a ha)
    have hs := congrArg (coeff d (R := ZMod 2)) (diagonalSum_step a ha)
    simp only [add_mul, one_mul, map_add, coeff_X_pow_mul'] at hr hs
    have hh (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
        (if k ≤ d then coeff (d-k) (reciprocalSum b b) else 0) =
        (if k ≤ d then coeff (d-k) (diagonalSum b) else 0) := by
      by_cases h : k ≤ d
      · simp only [ite_eq_left h]
        exact ih _ (by omega) _ hb
      · simp [h]
    rw [hh a (2*a) ha (by omega), hh (a+2) (2*a+2) (by omega) (by omega)] at hr
    exact add_right_cancel (hr.trans hs.symm)

theorem reciprocalSum_one_eq_theta : reciprocalSum 1 1 = thetaSeries 0 := by
  have hrow (n : ℕ) : diagonalRow 1 n = thetaRow 0 n := by
    unfold diagonalRow thetaRow
    have he : 2*1*n+2*n^2 = 4*0*n+2*n*(n+1) := by ring
    rw [he]
  ext d
  rw [coeff_reciprocal_diagonal d 1 (by decide), diagonalSum, thetaSeries]
  exact congrArg (coeff d) (tsum_congr hrow)

end PartitionParity
