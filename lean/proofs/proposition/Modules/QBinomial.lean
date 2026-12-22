import Mathlib
import ThetaRecurrence

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology

namespace PartitionParity

noncomputable def binomialCoef (a : PS) (n : ℕ) : PS :=
  ∏ j ∈ range n, (1+a*X^(2*j))*inverseFactor (2*(j+1))

theorem binomialCoef_succ (a : PS) (n : ℕ) :
    (1 + X^(2*(n+1))) * binomialCoef a (n+1) =
      (1 + a*X^(2*n)) * binomialCoef a n := by
  unfold binomialCoef
  rw [prod_range_succ]
  calc
    _ = ((1+X^(2*(n+1))) * inverseFactor (2*(n+1))) *
        ((1+a*X^(2*n)) * ∏ j ∈ range n, (1+a*X^(2*j))*inverseFactor (2*(j+1))) := by ring
    _ = _ := by rw [factor_inverse _ (by omega), one_mul]

theorem summable_binomialRow (a : PS) (k : ℕ) (hk : 0 < k) :
    Summable (fun n : ℕ => X^(k*n) * binomialCoef a n) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic d).subset ?_
  intro n hn
  by_contra hnd
  change ¬ n ≤ d at hnd
  have hzero : coeff d ((X : PS)^(k*n) * binomialCoef a n) = 0 := by
    rw [coeff_X_pow_mul', ite_eq_right (by nlinarith)]
  exact hn hzero

noncomputable def binomialSum (a : PS) (k : ℕ) : PS :=
  ∑' n : ℕ, X^(k*n) * binomialCoef a n

theorem binomialSum_step (a : PS) (k : ℕ) (hk : 0 < k) :
    (1 + X^k) * binomialSum a k = (1+a*X^k) * binomialSum a (k+2) := by
  let b (n : ℕ) : PS := X^(k*n) * binomialCoef a n
  let c (n : ℕ) : PS := X^((k+2)*n) * binomialCoef a n
  have hb : Summable b := summable_binomialRow a k hk
  have hc : Summable c := summable_binomialRow a (k+2) (by omega)
  have ht := (summable_nat_add_iff 1).2 (hb.add hc)
  have hzero : b 0 + c 0 = 0 := by
    simp only [b,c, Nat.mul_zero, pow_zero, one_mul, add_self_zero]
  have hrow (n : ℕ) : b (n+1) + c (n+1) = X^k * b n + a*X^k * c n := by
    dsimp only [b,c]
    have hsplit : (k+2)*(n+1) = k*(n+1)+2*(n+1) := Nat.add_mul _ _ _
    have hgroup : binomialCoef a (n+1) + X^(2*(n+1))*binomialCoef a (n+1) =
        (1+X^(2*(n+1)))*binomialCoef a (n+1) := by rw [add_mul, one_mul]
    rw [hsplit, pow_add, mul_assoc, ← mul_add, hgroup, binomialCoef_succ,
      Nat.mul_succ k, pow_add, Nat.add_mul k 2 n, pow_add]
    ring
  have hsum : (∑' n, (b (n+1) + c (n+1))) = ∑' n, (X^k * b n + a*X^k * c n) :=
    tsum_congr hrow
  have htail := (hb.add hc).sum_add_tsum_nat_add 1
  simp only [sum_range_one, hzero, zero_add] at htail
  rw [htail, hb.tsum_add hc, (hb.mul_left _).tsum_add (hc.mul_left _),
    hb.tsum_mul_left, hc.tsum_mul_left] at hsum
  change (1+X^k) * (∑' n, b n) = (1+a*X^k) * (∑' n, c n)
  simp only [add_mul, one_mul]
  calc
    _ = ((∑' n, b n) + (∑' n, c n)) + ((∑' n, c n) + X^k * ∑' n, b n) := by
      rw [add_assoc, ← add_assoc (∑' n, c n), add_self_zero, zero_add]
    _ = ((∑' n, c n) + a*X^k * ∑' n, c n) + (X^k * ∑' n, b n) + X^k * ∑' n, b n := by
      rw [hsum]
      abel
    _ = _ := by rw [add_assoc, add_self_zero, add_zero]

noncomputable def tail (a : PS) (k : ℕ) : PS :=
  ∏' j : ℕ, (1+a*X^(k+2*j))

theorem multipliable_tail (a : PS) (k : ℕ) :
    Multipliable (fun j : ℕ => 1+a*X^(k+2*j)) := by
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  have hbound : ((k+2*m : ℕ) : ℕ∞) ≤ (a*X^(k+2*m)).order := by
    rw [← order_X_pow (R := ZMod 2)]
    exact (le_add_of_nonneg_left bot_le).trans (le_order_mul _ _)
  exact (by exact_mod_cast (show n < k+2*m by omega) : (n : ℕ∞) < (k+2*m : ℕ)).trans_le hbound

theorem tail_head (a : PS) (k : ℕ) :
    tail a k = (1+a*X^k)*tail a (k+2) := by
  have hfun : (fun j : ℕ => (1+a*X^(k+2*(j+1)))) = (fun j : ℕ => 1+a*X^(k+2+2*j)) := by
    funext j
    rw [show k+2*(j+1) = k+2+2*j by omega]
  have h : HasProd (fun j : ℕ => 1+a*X^(k+2*(j+1))) (tail a (k+2)) := by
    rw [hfun]
    exact (multipliable_tail a (k+2)).hasProd
  simpa only [tail, Nat.mul_zero, Nat.add_zero] using (HasProd.zero_mul (f := fun j : ℕ => 1+a*X^(k+2*j)) h).tprod_eq

theorem tail_constant (a : PS) (k : ℕ) (hk : 0 < k) :
    constantCoeff (tail a k) = 1 := by
  rw [tail, (multipliable_tail a k).map_tprod _ (PowerSeries.WithPiTopology.continuous_constantCoeff _)]
  have h (j : ℕ) : constantCoeff (1+a*X^(k+2*j)) = 1 := by
    simp [map_add,map_mul,map_pow,zero_pow (by omega : k+2*j ≠ 0)]
  simp [h]

noncomputable def binomialRatio (a : PS) (k : ℕ) : PS :=
  tail a k * invOfUnit (tail 1 k) 1

theorem binomialRatio_step (a : PS) (k : ℕ) (hk : 0 < k) :
    (1+X^k)*binomialRatio a k = (1+a*X^k)*binomialRatio a (k+2) := by
  have hden : tail 1 k = (1+X^k)*tail 1 (k+2) := by simpa using tail_head (1 : PS) k
  have l : tail 1 k * invOfUnit (tail 1 k) 1 = (1 : PS) :=
    mul_invOfUnit _ _ (by simpa using tail_constant (1 : PS) k hk)
  have r : tail 1 (k+2) * invOfUnit (tail 1 (k+2)) 1 = (1 : PS) :=
    mul_invOfUnit _ _ (by simpa using tail_constant (1 : PS) (k+2) (by omega))
  have hinv : (1+X^k)*invOfUnit (tail 1 k) 1 = invOfUnit (tail 1 (k+2)) 1 := by
    calc
      _ = (tail 1 (k+2)*invOfUnit (tail 1 (k+2)) 1) *
        ((1+X^k)*invOfUnit (tail 1 k) 1) := by rw [r, one_mul]
      _ = ((1+X^k)*tail 1 (k+2)*invOfUnit (tail 1 k) 1) * invOfUnit (tail 1 (k+2)) 1 := by ring
      _ = _ := by rw [← hden, l, one_mul]
  unfold binomialRatio
  conv_lhs => rw [tail_head a k]
  calc
    _ = (1+a*X^k) * (tail a (k+2) * ((1+X^k)*invOfUnit (tail 1 k) 1)) := by ring
    _ = _ := by rw [hinv]

theorem tail_coeff_low (a : PS) (k d : ℕ) (hd : d < k) :
    coeff d (tail a k) = coeff d (1 : PS) := by
  have hprod (N : ℕ) : (X : PS)^k ∣ (∏ j ∈ range N, (1+a*X^(k+2*j))) - 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ]
      let p : PS := ∏ j ∈ range N, (1+a*X^(k+2*j))
      change (X : PS)^k ∣ p*(1+a*X^(k+2*N)) - 1
      have heq : p*(1+a*X^(k+2*N))-1 = (p-1) + X^k*(p*a*X^(2*N)) := by
        rw [pow_add]
        ring
      rw [heq]
      exact dvd_add ih (dvd_mul_right _ _)
  have hv (N : ℕ) : coeff d (∏ j ∈ range N, (1+a*X^(k+2*j))) = coeff d (1 : PS) := by
    exact sub_eq_zero.mp (by simpa only [map_sub] using (X_pow_dvd_iff.mp (hprod N)) d hd)
  have hc := (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) d).continuousAt.tendsto.comp
    (multipliable_tail a k).hasProd.tendsto_prod_nat
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr (fun n => (hv n).symm))

theorem binomialRatio_coeff_low (a : PS) (k d : ℕ) (hd : d < k) :
    coeff d (binomialRatio a k) = coeff d (1 : PS) := by
  have hconst := tail_constant (1 : PS) k (by omega)
  have heq : tail 1 k * binomialRatio a k = tail a k := by
    unfold binomialRatio
    calc
      _ = tail a k * (tail 1 k * invOfUnit (tail 1 k) 1) := by ring
      _ = _ := by rw [mul_invOfUnit _ _ (by simpa using hconst), mul_one]
  have hcoeff : coeff d (tail 1 k * binomialRatio a k) =
      coeff d (1 * binomialRatio a k) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have h := mem_antidiagonal.mp hp
    rw [tail_coeff_low _ _ _ (by omega)]
  rw [one_mul, heq] at hcoeff
  rw [← hcoeff, tail_coeff_low a _ _ hd]

theorem binomialSum_coeff_low (a : PS) (k d : ℕ) (hd : d < k) :
    coeff d (binomialSum a k) = coeff d (1 : PS) := by
  rw [binomialSum, (summable_binomialRow a k (by omega)).map_tsum
    (coeff d) (PowerSeries.WithPiTopology.continuous_coeff _ _)]
  rw [tsum_eq_single 0]
  · simp [binomialCoef]
  · intro n hn
    rw [coeff_X_pow_mul', ite_eq_right (by nlinarith [Nat.pos_of_ne_zero hn])]

theorem binomialSum_eq_ratio (a : PS) (k : ℕ) (hk : 0 < k) :
    binomialSum a k = binomialRatio a k := by
  ext d
  induction d using Nat.strong_induction_on generalizing k with
  | h d ih =>
    have step (m : ℕ) : ∀ k : ℕ, 0 < k → d < k+2*m →
        coeff d (binomialSum a k) = coeff d (binomialRatio a k) := by
      induction m with
      | zero =>
        intro k hk h
        simp only [Nat.mul_zero,Nat.add_zero] at h
        exact (binomialSum_coeff_low a k d h).trans (binomialRatio_coeff_low a k d h).symm
      | succ m hm =>
        intro k hk hk'
        by_cases h : k ≤ d
        · have hb := congrArg (coeff d (R := ZMod 2)) (binomialSum_step a k hk)
          have hr := congrArg (coeff d (R := ZMod 2)) (binomialRatio_step a k hk)
          have hfactor (p : PS) : (a*X^k)*p = X^k*(a*p) := by ring
          simp only [add_mul, one_mul, map_add, hfactor, coeff_X_pow_mul', ite_eq_left h] at hb hr
          have hh : coeff (d-k) (a*binomialSum a (k+2)) =
              coeff (d-k) (a*binomialRatio a (k+2)) := by
            rw [coeff_mul, coeff_mul]
            apply sum_congr rfl
            intro z hz
            have hz' := mem_antidiagonal.mp hz
            rw [ih z.2 (by omega) (k+2) (by omega)]
          rw [hh, hm (k+2) (by omega) (by omega), ih (d-k) (by omega) k hk] at hb
          exact add_right_cancel (hb.trans hr.symm)
        · exact (binomialSum_coeff_low a k d (by omega)).trans
            (binomialRatio_coeff_low a k d (by omega)).symm
    exact step (d+1) k hk (by omega)

end PartitionParity
