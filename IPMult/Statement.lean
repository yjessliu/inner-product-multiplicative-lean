/-
  Statement.lean — statement only (proofs are `sorry`) of Theorem 1 of
  the informal proof (PROOF_IP, not included here):
  the inner-product function IP_n is asymptotically uncorrelated with every
  1-bounded multiplicative function, uniformly in the function and in X ∈ [2^{n-2}, 2^n].

  Conventions: n = 2k (so evenness is built in). Toolchain v4.37.0-rc1, Mathlib 31ce06ea.
-/
import Mathlib

open Filter Topology

namespace IPMult

/-- The inner-product function on n = 2k bits:
`IP k m = (-1)^{Σ_{i<k} m_i m_{i+k}}`, where `m_i = Nat.testBit m i`.
(For m < 2^{2k}: write m = u + 2^k v, then IP k m = (-1)^{popcount (u AND v)}.
 The formula reads only bits below 2k, so it is defined for every m.) -/
def IP (k m : ℕ) : ℤ :=
  (-1) ^ ((Finset.range k).filter (fun i => (m.testBit i && m.testBit (i + k)) = true)).card

/-- `g` is multiplicative (g(ab) = g(a)g(b) for coprime a, b) and 1-bounded.
No normalisation g 1 = 1 or g 0 = 0 is required (weaker than Mathlib's `IsMultiplicative`). -/
def IsBddMult (g : ℕ → ℂ) : Prop :=
  (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) ∧ ∀ m : ℕ, ‖g m‖ ≤ 1

/-! Sanity checks: the worked examples of PROOF_IP §1 (n = 4, k = 2). -/
example : IP 2 13 = -1 := by decide
example : IP 2 5 = -1 := by decide
example : IP 2 6 = 1 := by decide

/-- **Theorem 1 (PROOF_IP §5).** For every ε > 0 there is k₀ such that for all k ≥ k₀
(n = 2k), every 1-bounded multiplicative g, and every X with 2^{n-2} ≤ X ≤ 2^n,
  ‖Σ_{1 ≤ m ≤ X} g(m) IP_n(m)‖ ≤ ε X.
No rate is claimed. -/
theorem IP_uncorrelated_multiplicative :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ g : ℕ → ℂ, IsBddMult g →
      ∀ X : ℕ, 2 ^ (2 * k - 2) ≤ X → X ≤ 2 ^ (2 * k) →
        ‖∑ m ∈ Finset.Icc 1 X, g m * (IP k m : ℂ)‖ ≤ ε * X := by
  sorry

/-- Liouville λ instance, at X = 2^n. -/
theorem liouville_IP :
    Tendsto (fun k : ℕ => ‖∑ m ∈ Finset.Icc 1 (2 ^ (2 * k)),
        (ArithmeticFunction.liouville m : ℂ) * (IP k m : ℂ)‖ / (2 : ℝ) ^ (2 * k))
      atTop (𝓝 0) := by
  sorry

/-- Möbius μ instance, at X = 2^n. -/
theorem moebius_IP :
    Tendsto (fun k : ℕ => ‖∑ m ∈ Finset.Icc 1 (2 ^ (2 * k)),
        (ArithmeticFunction.moebius m : ℂ) * (IP k m : ℂ)‖ / (2 : ℝ) ^ (2 * k))
      atTop (𝓝 0) := by
  sorry

/-- The single sequence a(m) := IP_{n(m)}(m), where n(m) = 2k(m) is the even number with
2^{n-2} ≤ m < 2^n, i.e. k(m) = ⌊log₂ m⌋ / 2 + 1 (for m ≥ 1). -/
def a (m : ℕ) : ℤ := IP (Nat.log 2 m / 2 + 1) m

/-- Sanity check that k(m) is the right scale, for 1 ≤ m ≤ 64. -/
example : ∀ m ∈ Finset.Icc 1 64,
    2 ^ (2 * (Nat.log 2 m / 2 + 1) - 2) ≤ m ∧ m < 2 ^ (2 * (Nat.log 2 m / 2 + 1)) := by
  decide +kernel

/-- **Single-sequence corollary (PROOF_IP Thm 1, second part).**
Σ_{m ≤ X} g(m) a(m) = o(X) for every 1-bounded multiplicative g. -/
theorem seq_uncorrelated_multiplicative (g : ℕ → ℂ) (hg : IsBddMult g) :
    Tendsto (fun X : ℕ => ‖∑ m ∈ Finset.Icc 1 X, g m * (a m : ℂ)‖ / (X : ℝ))
      atTop (𝓝 0) := by
  sorry

end IPMult
