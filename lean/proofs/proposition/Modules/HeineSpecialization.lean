import Mathlib
import QBinomial
import ReciprocalSum

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology

namespace PartitionParity

noncomputable def pfx (k n : ℕ) : PS := ∏ j ∈ range n, (1+X^(k+2*j))

noncomputable def ipfx (k n : ℕ) : PS := ∏ j ∈ range n, inverseFactor (k+2*j)

noncomputable def invTail (k : ℕ) : PS := invOfUnit (tail 1 k) 1

theorem pfx_ipfx (k n : ℕ) (hk : 0 < k) : pfx k n * ipfx k n = 1 := by
  unfold pfx ipfx
  rw [← prod_mul_distrib]
  have h (j : ℕ) : (1+X^(k+2*j))*inverseFactor (k+2*j) = 1 := factor_inverse _ (by omega)
  simp [h]

theorem tail_invTail (k : ℕ) (hk : 0 < k) : tail 1 k * invTail k = 1 :=
  mul_invOfUnit _ _ (by simpa using tail_constant (1 : PS) k hk)

theorem tail_eq_pfx_mul (k n : ℕ) : tail 1 k = pfx k n * tail 1 (k+2*n) := by
  induction n with
  | zero => simp [pfx]
  | succ n ih =>
    unfold pfx
    rw [prod_range_succ]
    calc
      _ = pfx k n * tail 1 (k+2*n) := ih
      _ = _ := by
        unfold pfx
        rw [tail_head (1 : PS), one_mul, mul_assoc, show k+2*n+2 = k+2*(n+1) by omega]

theorem invTail_eq_mul_ipfx (k n : ℕ) (hk : 0 < k) :
    invTail k = invTail (k+2*n) * ipfx k n := by
  have ht := tail_eq_pfx_mul k n
  have hi := pfx_ipfx k n hk
  have hs := tail_invTail (k+2*n) (by omega)
  have hl := tail_invTail k hk
  calc
    _ = invTail k * ((pfx k n*ipfx k n) * (tail 1 (k+2*n) * invTail (k+2*n))) := by
      rw [hi, hs, one_mul, mul_one]
    _ = (pfx k n*tail 1 (k+2*n) * invTail k) * (invTail (k+2*n)*ipfx k n) := by ring
    _ = _ := by rw [← ht, hl, one_mul]

theorem tail_mul_ipfx (k n : ℕ) (hk : 0 < k) :
    tail 1 k * ipfx k n = tail 1 (k+2*n) := by
  conv_lhs => rw [tail_eq_pfx_mul k n]
  rw [mul_right_comm, pfx_ipfx _ _ hk, one_mul]

theorem pfx_eq_tail_mul_invTail (k n : ℕ) (hk : 0 < k) :
    pfx k n = tail 1 k * invTail (k+2*n) := by
  conv_rhs => rw [tail_eq_pfx_mul k n]
  rw [mul_assoc, tail_invTail _ (by omega), mul_one]

theorem binomialCoef_zero_eq_ipfx (n : ℕ) :
    binomialCoef 0 n = ipfx 2 n := by
  simp only [binomialCoef, ipfx, zero_mul, add_zero, one_mul]
  apply prod_congr rfl
  intro j _
  congr 1
  omega

theorem binomialCoef_X_eq_pfx_ipfx (n : ℕ) :
    binomialCoef (X : PS) n = pfx 1 n * ipfx 2 n := by
  rw [binomialCoef, pfx, ipfx, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← pow_succ' (X : PS), show 2*j+1 = 1+2*j by omega, show 2*(j+1) = 2+2*j by omega]

theorem binomialSum_zero_eq_invTail (k : ℕ) (hk : 0 < k) :
    binomialSum 0 k = invTail k := by
  rw [binomialSum_eq_ratio 0 k hk, binomialRatio, invTail]
  simp [tail]

theorem binomialSum_X_eq_tail_mul_invTail (m : ℕ) :
    binomialSum (X : PS) (2*m+2) = tail 1 (2*m+3) * invTail (2*m+2) := by
  rw [binomialSum_eq_ratio _ _ (by omega), binomialRatio, invTail]
  congr 1
  unfold tail
  apply tprod_congr
  intro j
  rw [← pow_succ' (X : PS), show 2*m+2+2*j+1 = 2*m+3+2*j by omega]
  simp only [one_mul]

theorem coeff_shifted_zero (p : PS) (e d : ℕ) (hd : d < e) :
    coeff d (X^e*p) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right (by omega)]

theorem summable_rows (f : ℕ → PS)
    (h : ∀ d n : ℕ, d < n → coeff d (f n) = 0) : Summable f := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic d).subset ?_
  intro n hn
  by_contra hnd
  exact hn (h d n (by change ¬ n ≤ d at hnd; omega))

theorem coeff_tsum_range (f : ℕ → PS)
    (h : ∀ d n : ℕ, d < n → coeff d (f n) = 0) (d : ℕ) :
    coeff d (∑' n, f n) = ∑ n ∈ range (d+1), coeff d (f n) := by
  rw [(summable_rows f h).map_tsum (coeff d) (PowerSeries.WithPiTopology.continuous_coeff _ _)]
  apply tsum_eq_sum
  intro n hn
  rw [mem_range] at hn
  exact h d n (by omega)

theorem swap_shifted_sums (f : ℕ → ℕ → PS)
    (h : ∀ d m n : ℕ, d < m+n → coeff d (f m n) = 0) :
    (∑' m, ∑' n, f m n) = ∑' n, ∑' m, f m n := by
  have hrow (m d n : ℕ) (hd : d < n) := h d m n (by omega)
  have hcol (n d m : ℕ) (hd : d < m) := h d m n (by omega)
  have hout₁ (d m : ℕ) (hd : d < m) : coeff d (∑' n, f m n) = 0 := by
    rw [coeff_tsum_range _ (hrow m)]
    exact sum_eq_zero (fun n _ => h d m n (by omega))
  have hout₂ (d n : ℕ) (hd : d < n) : coeff d (∑' m, f m n) = 0 := by
    rw [coeff_tsum_range _ (hcol n)]
    exact sum_eq_zero (fun m _ => h d m n (by omega))
  ext d
  rw [coeff_tsum_range _ hout₁, coeff_tsum_range _ hout₂]
  simp_rw [coeff_tsum_range _ (hrow _), coeff_tsum_range _ (hcol _)]
  exact sum_comm

noncomputable def heineRow (n : ℕ) : PS := X^(2*n) * pfx 1 n * binomialCoef X n

noncomputable def heineGrid (n m : ℕ) : PS :=
  X^m * ipfx 2 m * (X^((2*m+2)*n) * binomialCoef X n)

theorem heineGrid_coeff_zero (d n m : ℕ) (hd : d < n+m) :
    coeff d (heineGrid n m) = 0 := by
  unfold heineGrid
  rw [mul_assoc, ← mul_left_comm (X^((2*m+2)*n) : PS), ← mul_assoc, ← pow_add]
  apply coeff_shifted_zero
  nlinarith

theorem heineRow_grid (n : ℕ) : heineRow n = tail 1 1 * ∑' m, heineGrid n m := by
  have hsum := summable_binomialRow (0 : PS) (2*n+1) (by omega)
  have hf (m : ℕ) :
      heineGrid n m = (X^(2*n) * binomialCoef X n) *
        (X^((2*n+1)*m) * binomialCoef 0 m) := by
    rw [heineGrid, binomialCoef_zero_eq_ipfx, show (2*m+2)*n = 2*n+(2*n)*m by ring, pow_add,
      show (2*n+1)*m = (2*n)*m+m by ring, pow_add]
    ring
  simp_rw [hf]
  rw [hsum.tsum_mul_left, ← binomialSum, binomialSum_zero_eq_invTail _ (by omega)]
  unfold heineRow
  rw [pfx_eq_tail_mul_invTail 1 n (by decide), Nat.add_comm 1 (2*n)]
  ring

theorem heineGrid_column (m : ℕ) :
    (tail 1 2 * tail 1 1) * (∑' n, heineGrid n m) =
      (tail 1 1)^2 * reciprocalRow 1 1 m := by
  unfold heineGrid
  rw [(summable_binomialRow (X : PS) (2*m+2) (by omega)).tsum_mul_left,
    ← binomialSum, binomialSum_X_eq_tail_mul_invTail]
  have hE : tail 1 2 * ipfx 2 m * invTail (2*m+2) = 1 := by
    rw [tail_mul_ipfx _ _ (by decide), Nat.add_comm 2 (2*m), tail_invTail _ (by omega)]
  have hA : tail 1 1 * ipfx 1 (m+1) = tail 1 (2*m+3) := by
    rw [tail_mul_ipfx _ _ (by decide), show 1+2*(m+1)=2*m+3 by omega]
  unfold reciprocalRow
  simp only [Nat.one_mul]
  change _ = (tail 1 1)^2 * (X^m * ipfx 1 (m+1))
  calc
    _ = (tail 1 2 * ipfx 2 m * invTail (2*m+2)) *
      (tail 1 1 * tail 1 (2*m+3) * X^m) := by ring
    _ = _ := by rw [hE, one_mul, ← hA]; ring

theorem heineSpecialization :
    tail 1 2 * (∑' n, heineRow n) = (tail 1 1)^2 * reciprocalSum 1 1 := by
  have hgrid : Summable (fun n => ∑' m, heineGrid n m) := by
    apply summable_rows
    intro d n hd
    rw [coeff_tsum_range _ (fun d m hm => heineGrid_coeff_zero d n m (by omega))]
    exact sum_eq_zero (fun m _ => heineGrid_coeff_zero d n m (by omega))
  have hc : Summable (fun m => ∑' n, heineGrid n m) := by
    apply summable_rows
    intro d m hd
    rw [coeff_tsum_range _ (fun d n hn => heineGrid_coeff_zero d n m (by omega))]
    exact sum_eq_zero (fun n _ => heineGrid_coeff_zero d n m (by omega))
  simp_rw [heineRow_grid]
  rw [hgrid.tsum_mul_left, ← mul_assoc, swap_shifted_sums heineGrid heineGrid_coeff_zero,
    ← hc.tsum_mul_left]
  simp_rw [heineGrid_column]
  rw [(summable_reciprocalRow 1 1 (by decide)).tsum_mul_left, reciprocalSum]

end PartitionParity
