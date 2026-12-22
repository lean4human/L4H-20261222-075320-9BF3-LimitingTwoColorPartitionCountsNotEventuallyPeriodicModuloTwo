import Mathlib
import Target

namespace PartialThetaSupport

def first (j : ℕ) : ℕ := 6 * j ^ 2 + 4 * j + 1

def second (j : ℕ) : ℕ := 6 * j ^ 2 + 8 * j + 3

theorem first_lt_second (j : ℕ) : first j < second j := by
  unfold first second
  omega

theorem second_lt_next (j : ℕ) : second j < first (j + 1) := by
  unfold first second
  nlinarith

theorem first_mono : StrictMono first :=
  strictMono_nat_of_lt_succ (fun j => (first_lt_second j).trans (second_lt_next j))

theorem second_mono : StrictMono second :=
  strictMono_nat_of_lt_succ (fun j => (second_lt_next j).trans (first_lt_second (j + 1)))

theorem avoid_support (j d : ℕ) (hd : 0 < d) (hgap : d < 4 * j + 2) :
    ¬ (∃ i, first j + d = first i ∨ first j + d = second i) := by
  have hleft : first j < first j + d := by omega
  have hright : first j + d < second j := by
    unfold first second
    omega
  rintro ⟨i, hi | hi⟩
  · by_cases h : i ≤ j
    · have hb := first_mono.monotone h
      omega
    · have hb := first_mono.monotone (show j + 1 ≤ i by omega)
      have hs := second_lt_next j
      omega
  · by_cases h : j ≤ i
    · have hb := second_mono.monotone h
      omega
    · have hb := second_lt_next i
      have hf := first_mono.monotone (show i + 1 ≤ j by omega)
      omega

theorem nonperiodic_of_support (a : ℕ → ℤ)
    (ha : ∀ m, (¬ a m ≡ 0 [ZMOD 2]) ↔ ∃ i, m = first i ∨ m = second i) :
    ¬ EventuallyPeriodicMod a 2 := by
  rintro ⟨T,N,hT,hper⟩
  let j := N + T
  have hN : N ≤ first j := by
    unfold first j
    omega
  have hf : ¬ a (first j) ≡ 0 [ZMOD 2] := (ha _).2 ⟨j,Or.inl rfl⟩
  have hz : a (first j + T) ≡ 0 [ZMOD 2] := by
    by_contra hh
    exact avoid_support j T (by omega) (by unfold j; omega) ((ha _).1 hh)
  exact hf ((hper _ hN).symm.trans hz)

end PartialThetaSupport
