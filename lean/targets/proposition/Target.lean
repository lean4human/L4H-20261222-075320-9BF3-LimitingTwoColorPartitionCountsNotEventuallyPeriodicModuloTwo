import Mathlib

open PowerSeries

/-- The product of the factors `1 + q ^ (a + 2 * j)` over `j < n`, the q-Pochhammer symbol
`(-q ^ a; q ^ 2)_n` as an integer power series. -/
noncomputable def plusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 + X ^ (a + 2 * j))

/-- The product of the factors `1 - q ^ (a + 2 * j)` over `j < n`, the q-Pochhammer symbol
`(q ^ a; q ^ 2)_n` as an integer power series. -/
noncomputable def minusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - X ^ (a + 2 * j))

/-- The inverse of an integer power series whose coefficient of degree zero is one. -/
noncomputable def invOne (f : PowerSeries ℤ) : PowerSeries ℤ :=
  invOfUnit f 1

/-- A sequence of integers is eventually periodic modulo `m` with a period `T ≥ 1`: some `N₀`
satisfies `a (n + T) ≡ a n [ZMOD m]` for every `n ≥ N₀`. -/
def EventuallyPeriodicMod (a : ℕ → ℤ) (m : ℤ) : Prop :=
  ∃ T N₀ : ℕ, 1 ≤ T ∧ ∀ n : ℕ, N₀ ≤ n → a (n + T) ≡ a n [ZMOD m]

/-- The summand `q ^ (2n+1) (-q ^ (2n+2); q ^ 2)_∞ / ((q ^ (2n+1); q ^ 2)_∞) ^ 2` of the limit
series `C(q)`, keeping the factors with index at most `N`. Every factor of degree at most `N`
is kept, and the omitted factors do not change any coefficient of degree at most `N`. -/
noncomputable def cTerm (N n : ℕ) : PowerSeries ℤ :=
  X ^ (2 * n + 1) * plusPoch (2 * n + 2) (N + 1) * invOne (minusPoch (2 * n + 1) (N + 1)) ^ 2

/-- The coefficient `c(N)` of `q ^ N` in `C(q)`, the sum of the summands over all `n ≥ 0`; a
summand with `2n + 1 > N` has no term of degree at most `N`. -/
noncomputable def cCoeff (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), coeff N (cTerm N n)

/-- Remark 3 of the selected edition, from Corollary 3: the sequence `c(n)` is not eventually
periodic modulo 2. -/
def wishpool_target_prop : Prop :=
  ¬ EventuallyPeriodicMod cCoeff 2
