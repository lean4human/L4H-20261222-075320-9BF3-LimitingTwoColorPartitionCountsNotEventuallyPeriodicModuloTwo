import Mathlib
import HeineSpecialization
import FinalReduction

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology

namespace PartitionParity

noncomputable def limitRow (n : ℕ) : PS :=
  X^(2*n) * tail 1 (2*n+2) * (invTail (2*n+1))^2

theorem limitRow_shifted (n : ℕ) :
    (tail 1 1)^2 * limitRow n = tail 1 2 * heineRow n := by
  have ha : tail 1 1 * invTail (2*n+1) = pfx 1 n := by
    rw [Nat.add_comm (2*n) 1, pfx_eq_tail_mul_invTail _ _ (by decide)]
  have he : tail 1 (2*n+2) = tail 1 2 * ipfx 2 n := by
    rw [tail_mul_ipfx _ _ (by decide), Nat.add_comm 2 (2*n)]
  unfold limitRow heineRow
  rw [he, binomialCoef_X_eq_pfx_ipfx, ← ha]
  ring

theorem summable_limitRow : Summable limitRow := by
  apply summable_rows
  intro d n hd
  rw [limitRow, mul_assoc]
  exact coeff_shifted_zero _ _ _ (by omega)

theorem limitSum_eq_reciprocal : (∑' n, limitRow n) = reciprocalSum 1 1 := by
  have hh : Summable heineRow := by
    apply summable_rows
    intro d n hd
    rw [heineRow, mul_assoc]
    exact coeff_shifted_zero _ _ _ (by omega)
  have hsum : (∑' n, (tail 1 1)^2 * limitRow n) =
      ∑' n, tail 1 2 * heineRow n := tsum_congr limitRow_shifted
  rw [summable_limitRow.tsum_mul_left, hh.tsum_mul_left, heineSpecialization] at hsum
  have hunit : (tail 1 1)^2 * (invTail 1)^2 = (1 : PS) := by
    rw [← mul_pow, tail_invTail _ (by decide), one_pow]
  calc
    _ = (invTail 1)^2 * ((tail 1 1)^2 * ∑' n, limitRow n) := by
      rw [← mul_assoc, mul_comm ((invTail 1)^2), hunit, one_mul]
    _ = _ := by rw [hsum, ← mul_assoc, mul_comm ((invTail 1)^2), hunit, one_mul]

theorem dvd_mul_difference {p p' q q' : PS} {D : PS}
    (hp : D ∣ p-p') (hq : D ∣ q-q') : D ∣ p*q-p'*q' := by
  have h : p*q-p'*q' = (p-p')*q + p'*(q-q') := by ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hq _)

theorem inverse_difference {p q D : PS} (hp : constantCoeff p = 1) (hq : constantCoeff q = 1)
    (hd : D ∣ p-q) : D ∣ invOfUnit p 1 - invOfUnit q 1 := by
  have hp' := mul_invOfUnit p 1 (by simpa using hp)
  have hq' := mul_invOfUnit q 1 (by simpa using hq)
  have h : invOfUnit p 1 - invOfUnit q 1 =
      (p-q) * (-(invOfUnit p 1 * invOfUnit q 1)) := by
    calc
      _ = (q * invOfUnit q 1) * invOfUnit p 1 - (p * invOfUnit p 1) * invOfUnit q 1 := by
        rw [hp', hq', one_mul, one_mul]
      _ = _ := by ring
  rw [h]
  exact dvd_mul_of_dvd_left hd _

theorem pfx_constant (k n : ℕ) (hk : 0 < k) : constantCoeff (pfx k n) = 1 := by
  have h (j : ℕ) : constantCoeff (1+(X : PS)^(k+2*j)) = 1 := by
    simp [map_add, map_pow, zero_pow (by omega : k+2*j ≠ 0)]
  simp [pfx, map_prod, h]

theorem tail_difference (k n L : ℕ) (h : L ≤ k+2*n) :
    (X : PS)^L ∣ tail 1 k - pfx k n := by
  have hd : (X : PS)^L ∣ tail 1 (k+2*n)-1 := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [map_sub, tail_coeff_low _ _ _ (by omega), sub_self]
  have hm := dvd_mul_of_dvd_right hd (pfx k n)
  rwa [mul_sub, mul_one, ← tail_eq_pfx_mul k n] at hm

theorem reduce_finite_term (d n : ℕ) :
    reduce (cTerm d n) =
      X^(2*n+1) * pfx (2*n+2) (d+1) * (invOfUnit (pfx (2*n+1) (d+1)) 1)^2 := by
  have h (j : ℕ) :
      constantCoeff (1 - (X : PowerSeries ℤ)^(2*n+1+2*j)) = 1 := by
    simp [map_sub, map_pow, zero_pow (by omega : 2*n+1+2*j ≠ 0)]
  have hc : constantCoeff (minusPoch (2*n+1) (d+1)) = 1 := by
    simp [minusPoch, map_prod, h]
  rw [cTerm, map_mul, map_mul, map_pow, show reduce X = X by exact map_X _, map_pow,
    map_plus, invOfUnit_map_of_one _ hc, map_minus]
  rfl

theorem limit_coeff_eq_finite (d n : ℕ) :
    coeff d (reduce (cTerm d n)) = coeff d (X * limitRow n) := by
  have ha := tail_difference (2*n+2) (d+1) (d+1) (by omega)
  have hb := tail_difference (2*n+1) (d+1) (d+1) (by omega)
  have hinv := inverse_difference (tail_constant 1 (2*n+1) (by omega))
    (pfx_constant (2*n+1) (d+1) (by omega)) hb
  have hsquare := dvd_mul_difference hinv hinv
  have hid : (X : PS)^(d+1) ∣ X^(2*n+1) - X^(2*n+1) := by simp
  have hh := dvd_mul_difference (dvd_mul_difference hid ha) hsquare
  simp only [← pow_two] at hh
  have ht := (X_pow_dvd_iff.mp hh) d (by omega)
  rw [map_sub, sub_eq_zero] at ht
  rw [reduce_finite_term, limitRow, ← mul_assoc, ← mul_assoc, ← pow_succ']
  exact ht.symm

theorem cCoeff_mod_two_reciprocal (d : ℕ) :
    (cCoeff d : ZMod 2) = coeff d (X * reciprocalSum 1 1) := by
  have hrow (degree j : ℕ) (hd : degree < j) : coeff degree (X * limitRow j) = 0 := by
    have hdegree : degree < 2*j+1 := by omega
    have heq : X * limitRow j = X^(2*j+1) * (tail 1 (2*j+2) * (invTail (2*j+1))^2) := by
      unfold limitRow
      rw [pow_succ' (X : PS)]
      ring
    rw [heq]
    exact coeff_shifted_zero _ (2*j+1) degree hdegree
  rw [← limitSum_eq_reciprocal, ← summable_limitRow.tsum_mul_left, coeff_tsum_range _ hrow,
    cCoeff]
  change Int.castRingHom (ZMod 2) (∑ n ∈ range (d+1), coeff d (cTerm d n)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro n _
  calc
    _ = coeff d (reduce (cTerm d n)) := by rw [reduce, coeff_map]
    _ = _ := limit_coeff_eq_finite d n

end PartitionParity
