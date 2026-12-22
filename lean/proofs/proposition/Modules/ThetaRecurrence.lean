import Mathlib
import ParityReduction

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology

namespace PartitionParity

noncomputable def inverseFactor (e : ℕ) : PS := invOfUnit (1 + X^e) 1

theorem factor_inverse (e : ℕ) (he : 0 < e) :
    (1 + X^e) * inverseFactor e = (1 : PS) :=
  mul_invOfUnit _ _ (by simp [map_add, map_pow, zero_pow he.ne'])

noncomputable def thetaRow (i n : ℕ) : PS :=
  X^(4*i*n + 2*n*(n+1)) * ∏ j ∈ range (n+1), inverseFactor (2*i+2+4*j)

theorem thetaRow_succ (i n : ℕ) :
    (1+X^(2*i+4*n+6)) * thetaRow i (n+1) =
      X^(4*i+4*n+4) * thetaRow i n := by
  rw [thetaRow, thetaRow, prod_range_succ]
  rw [show 2*i+2+4*(n+1) = 2*i+4*n+6 by omega]
  calc
    _ = ((1+X^(2*i+4*n+6))*inverseFactor (2*i+4*n+6)) *
        (X^(4*i*(n+1) + 2*(n+1)*(n+1+1)) * ∏ j ∈ range (n+1), inverseFactor (2*i+2+4*j)) := by ring
    _ = _ := by
      rw [factor_inverse _ (by omega), one_mul, ← mul_assoc, ← pow_add]
      congr 2
      ring

theorem thetaRow_shift (i n : ℕ) :
    (1+X^(2*i+2)) * (X^(2*i+4*n+6) * thetaRow i (n+1)) =
      X^(6*i+10) * thetaRow (i+2) n := by
  unfold thetaRow
  rw [Finset.prod_range_succ']
  have hp : (∏ j ∈ range (n+1), inverseFactor (2*i+2+4*(j+1))) =
      ∏ j ∈ range (n+1), inverseFactor (2*(i+2)+2+4*j) := by
    apply prod_congr rfl
    intro j _
    congr 1
    omega
  rw [hp]
  calc
    _ = ((1+X^(2*i+2))*inverseFactor (2*i+2)) *
      ((X^(2*i+4*n+6)*X^(4*i*(n+1) + 2*(n+1)*(n+1+1))) *
        ∏ j ∈ range (n+1), inverseFactor (2*(i+2)+2+4*j)) := by simp only [Nat.mul_zero, Nat.add_zero]; ring
    _ = _ := by
      rw [factor_inverse _ (by omega), one_mul, ← pow_add, ← mul_assoc, ← pow_add]
      congr 2
      ring

theorem add_self_zero (p : PS) : p + p = 0 := by rw [← sub_eq_add, sub_self]

theorem thetaRow_telescope (i n : ℕ) :
    thetaRow i (n+1) + X^(6*i+10) * thetaRow (i+2) n =
      X^(4*i+4*n+4)*thetaRow i n + X^(4*i+4*n+8)*thetaRow i (n+1) := by
  rw [← thetaRow_succ i n, ← thetaRow_shift i n]
  have hpow : (X : PS)^(2*i+2) * X^(2*i+4*n+6) = X^(4*i+4*n+8) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [add_mul, one_mul, ← mul_assoc, hpow]
  exact (add_assoc _ _ _).symm

theorem thetaRow_coeff_zero (i n d : ℕ) (hd : d < n) :
    coeff d (thetaRow i n) = 0 := by
  rw [thetaRow, coeff_X_pow_mul', ite_eq_right (by nlinarith)]

theorem summable_thetaRow (i : ℕ) : Summable (thetaRow i) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic d).subset ?_
  intro n hn
  by_contra hn'
  exact hn (thetaRow_coeff_zero i n d (by simpa only [Set.mem_Iic, not_le] using hn'))

noncomputable def thetaSeries (i : ℕ) : PS := ∑' n, thetaRow i n

theorem thetaSeries_step (i : ℕ) :
    thetaSeries i = 1 + X^(2*i+2) + X^(6*i+10) * thetaSeries (i+2) := by
  let b (n : ℕ) := (X : PS)^(4*i+4*n+4) * thetaRow i n
  have hb : Summable b := by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    intro d
    apply summable_of_hasFiniteSupport
    refine (Set.finite_Iic d).subset ?_
    intro n hn
    by_contra hn'
    have hbnd : d < 4*i+4*n+4 := by simp only [Set.mem_Iic, not_le] at hn'; omega
    exact hn (by dsimp only [b]; rw [coeff_X_pow_mul', ite_eq_right (by omega)])
  have ha := summable_thetaRow i
  have haTail := (summable_nat_add_iff 1).2 ha
  have hbTail := (summable_nat_add_iff 1).2 hb
  have hp := summable_thetaRow (i+2)
  have hs (n : ℕ) : thetaRow i (n+1) + X^(6*i+10) * thetaRow (i+2) n = b n + b (n+1) := by
    simpa only [b, show 4*i+4*(n+1)+4 = 4*i+4*n+8 by omega] using thetaRow_telescope i n
  have hsum : (∑' n, (thetaRow i (n+1) + X^(6*i+10) * thetaRow (i+2) n)) =
      (∑' n, (b n + b (n+1))) := tsum_congr hs
  rw [haTail.tsum_add (hp.mul_left _), hb.tsum_add hbTail, hp.tsum_mul_left] at hsum
  have hbSum := hb.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at hbSum
  rw [← hbSum, add_assoc, add_self_zero, add_zero] at hsum
  have hzero : thetaRow i 0 + b 0 = 1 + X^(2*i+2) := by
    have hsquare : (1+(X : PS)^(2*i+2))^2 = 1 + X^(4*i+4) := by
      simpa only [show 2*(2*i+2) = 4*i+4 by omega] using square_factor (2*i+2)
    simp only [b, thetaRow, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
      pow_zero, one_mul, prod_range_one, one_mul]
    calc
      _ = (1 + X^(4*i+4)) * inverseFactor (2*i+2) := by rw [add_mul, one_mul]
      _ = _ := by rw [← hsquare, pow_two, mul_assoc, factor_inverse _ (by omega), mul_one]
  have heq : (∑' n, thetaRow i (n+1)) = b 0 + X^(6*i+10) * thetaSeries (i+2) := by
    unfold thetaSeries
    calc
      _ = ((∑' n, thetaRow i (n+1)) + X^(6*i+10) * ∑' n, thetaRow (i+2) n) +
          X^(6*i+10) * ∑' n, thetaRow (i+2) n := by
        rw [add_assoc, add_self_zero, add_zero]
      _ = _ := by rw [hsum]
  rw [thetaSeries, ← ha.sum_add_tsum_nat_add 1, sum_range_one, heq, ← add_assoc, hzero]

def firstDegree (i n : ℕ) : ℕ := 6*n^2 + (6*i+4)*n

def secondDegree (i n : ℕ) : ℕ := firstDegree i n + 2*i + 4*n + 2

theorem firstDegree_succ (i n : ℕ) :
    firstDegree i (n+1) = 6*i+10 + firstDegree (i+2) n := by
  unfold firstDegree
  ring

theorem secondDegree_succ (i n : ℕ) :
    secondDegree i (n+1) = 6*i+10 + secondDegree (i+2) n := by
  unfold secondDegree
  rw [firstDegree_succ]
  ring

theorem thetaSeries_support (d i : ℕ) :
    coeff d (thetaSeries i) ≠ 0 ↔ ∃ n, d = firstDegree i n ∨ d = secondDegree i n := by
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rw [thetaSeries_step, map_add, map_add, coeff_one, coeff_X_pow, coeff_X_pow_mul']
    by_cases h : 6*i+10 ≤ d
    · rw [ite_eq_right (by omega : d ≠ 0), ite_eq_right (by omega : d ≠ 2*i+2), ite_eq_left h, zero_add, zero_add]
      rw [ih (d-(6*i+10)) (by omega) (i+2)]
      constructor
      · rintro ⟨n, h | h⟩
        · exact ⟨n+1, Or.inl (by rw [firstDegree_succ]; omega)⟩
        · exact ⟨n+1, Or.inr (by rw [secondDegree_succ]; omega)⟩
      · rintro ⟨n, hn⟩
        cases n with
        | zero =>
          simp [firstDegree, secondDegree] at hn
          omega
        | succ n =>
          rw [firstDegree_succ, secondDegree_succ] at hn
          rcases hn with h | h
          · exact ⟨n, Or.inl (by omega)⟩
          · exact ⟨n, Or.inr (by omega)⟩
    · rw [ite_eq_right h, add_zero]
      have hiff : (∃ n, d = firstDegree i n ∨ d = secondDegree i n) ↔ d = 0 ∨ d = 2*i+2 := by
        constructor
        · rintro ⟨n, hn⟩
          cases n with
          | zero => simpa [firstDegree,secondDegree] using hn
          | succ n =>
            rw [firstDegree_succ, secondDegree_succ] at hn
            omega
        · intro hd
          exact ⟨0, by simpa [firstDegree,secondDegree] using hd⟩
      rw [hiff]
      by_cases h₀ : d = 0
      · simp [h₀]
      · by_cases h₁ : d = 2*i+2 <;> simp [h₀, h₁]

end PartitionParity
