import Mathlib
import Target
import PartialThetaSupport
import ReciprocalSum

open PowerSeries

namespace PartitionParity

theorem nonperiodic_of_reciprocal_identity
    (h : ∀ d : ℕ, (cCoeff d : ZMod 2) = coeff d (X * reciprocalSum 1 1)) :
    ¬ EventuallyPeriodicMod cCoeff 2 := by
  apply PartialThetaSupport.nonperiodic_of_support
  intro m
  have hmod := ZMod.intCast_eq_intCast_iff (cCoeff m) 0 2
  simp only [Int.cast_zero, Nat.cast_ofNat] at hmod
  rw [← hmod, h m, reciprocalSum_one_eq_theta,
    ← pow_one (X : PS), coeff_X_pow_mul']
  by_cases hm : 1 ≤ m
  · rw [ite_eq_left hm]
    change (coeff (m-1) (thetaSeries 0) ≠ 0) ↔ _
    rw [thetaSeries_support (m-1) 0]
    constructor
    · rintro ⟨n, hn | hn⟩
      · exact ⟨n, Or.inl (by unfold firstDegree at hn; unfold PartialThetaSupport.first; omega)⟩
      · exact ⟨n, Or.inr (by unfold secondDegree firstDegree at hn; unfold PartialThetaSupport.second; omega)⟩
    · rintro ⟨n, hn | hn⟩
      · exact ⟨n, Or.inl (by unfold firstDegree; unfold PartialThetaSupport.first at hn; omega)⟩
      · exact ⟨n, Or.inr (by unfold secondDegree firstDegree; unfold PartialThetaSupport.second at hn; omega)⟩
  · rw [ite_eq_right hm]
    constructor
    · exact False.elim ∘ (fun hn => hn rfl)
    · rintro ⟨n, hn | hn⟩
      · unfold PartialThetaSupport.first at hn; omega
      · unfold PartialThetaSupport.second at hn; omega

end PartitionParity
