# The inner-product function is uncorrelated with every bounded multiplicative function: a Lean proof

> **Status.** AI-generated (Claude, Anthropic); maintained by Jessica Liu. The mathematics, the Lean code and this README
> were produced by Claude agents in an automated research program. No human expert has checked the mathematics.
> The Lean statement was reviewed against the mathematics by an independent AI reviewer (verdict: faithful), and the
> Lean kernel checks the proof. Novelty is provisional.
> Write-up with the argument, context and literature search: to be linked here once the companion archive of write-ups is public.

This repository contains a complete Lean 4 + Mathlib proof that the inner-product function IP_n is asymptotically
uncorrelated with every multiplicative function g : ℕ → ℂ with |g| ≤ 1, uniformly in g; in particular with the
Liouville function λ and the Möbius function μ.

## The question

G. Kalai, MathOverflow question 97261 (2012), after asking for Möbius randomness of the Rudin–Shapiro sequence:

> Bourgain showed Mobius randomness for all Walsh functions (namely all linear functions over Z/2Z.) What about low
> degree polynomials instead of linear polynomials? The Rudin-Shapiro sequence represent a very simple example of
> quadratic polynomial.

T. Tao answered the Rudin–Shapiro case on MathOverflow (2012). G. Kalai, M. Kumar and B. L. Volk (arXiv:2611.21201,
2026) state the case of polynomials over ℤ/pℤ of polylogarithmic degree as a conjecture, and cite the Rudin–Shapiro
case as the degree-2 special case settled by Tao. This repository proves one more degree-2 case: the inner-product function,
the standard full-rank ("bent") quadratic. It is a partial result toward that conjecture, not a proof of it.

IP_n is not in AC⁰ and its Walsh algebra norm is 2^{n/2}, the maximum possible, so the algebra-norm lemma of
Kalai–Kumar–Volk does not apply to it.

## The statement

Everything is in [`IPMult/Statement.lean`](IPMult/Statement.lean) (imports only Mathlib), with n = 2k:

```lean
/-- IP k m = (-1)^{#{i < k : bit i of m = bit (i+k) of m = 1}} -/
def IP (k m : ℕ) : ℤ :=
  (-1) ^ ((Finset.range k).filter (fun i => (m.testBit i && m.testBit (i + k)) = true)).card

/-- multiplicative on coprime pairs and 1-bounded (no normalisation g 1 = 1 needed) -/
def IsBddMult (g : ℕ → ℂ) : Prop :=
  (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) ∧ ∀ m : ℕ, ‖g m‖ ≤ 1

theorem IP_uncorrelated_multiplicative :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ g : ℕ → ℂ, IsBddMult g →
      ∀ X : ℕ, 2 ^ (2 * k - 2) ≤ X → X ≤ 2 ^ (2 * k) →
        ‖∑ m ∈ Finset.Icc 1 X, g m * (IP k m : ℂ)‖ ≤ ε * X

theorem liouville_IP :
    Tendsto (fun k : ℕ => ‖∑ m ∈ Finset.Icc 1 (2 ^ (2 * k)),
        (ArithmeticFunction.liouville m : ℂ) * (IP k m : ℂ)‖ / (2 : ℝ) ^ (2 * k)) atTop (𝓝 0)

theorem moebius_IP : ...   -- same with ArithmeticFunction.moebius

/-- a(m) = IP_{n(m)}(m), n(m) the even number with 2^{n-2} ≤ m < 2^n -/
def a (m : ℕ) : ℤ := IP (Nat.log 2 m / 2 + 1) m

theorem seq_uncorrelated_multiplicative (g : ℕ → ℂ) (hg : IsBddMult g) :
    Tendsto (fun X : ℕ => ‖∑ m ∈ Finset.Icc 1 X, g m * (a m : ℂ)‖ / (X : ℝ)) atTop (𝓝 0)
```

In `IPMult/Statement.lean` these are stated with `sorry`; the proofs are in `IPMult/Main.lean` and `IPMult/Seq.lean`, and
[`IPMult/Check.lean`](IPMult/Check.lean) (built by `lake build`) confirms that each proved theorem has exactly the type of the frozen statement
(`example : type_of% @IPMult.IP_uncorrelated_multiplicative := IPMult.IP_uncorrelated_multiplicative_proved`, etc.).
`IPMult/Statement.lean` also checks the worked examples IP_4(13) = −1, IP_4(5) = −1, IP_4(6) = 1 and the choice of scale
n(m) for m ≤ 64 by `decide`. No rate is claimed.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints, for the four main theorems and the two intermediate results `kbsz` and `dilates_small`,

    depends on axioms: [propext, Classical.choice, Quot.sound]

i.e. only Lean's three standard axioms: no `sorry` (outside the frozen statement file), no `native_decide`, no added
axioms. Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib commit `31ce06ea`.

## The proof in plain words

1. **Kátai–Bourgain–Sarnak–Ziegler inequality** (`IPMult/KBSZ.lean`). For a finite set P of primes with A = Σ_{p∈P} 1/p,
   if all dilate sums |Σ_{m ≤ N/max(p,q)} F(pm) F̄(qm)| (p ≠ q in P) are at most τN, then
   A·|Σ_{n≤N} g(n)F(n)| ≤ √(N(NA + 2A|P|)) + 2N Σ_p 1/p² + √(N(NA + |P|²τN)).
   Proof: Turán–Kubilius for ω(n) = #{p ∈ P : p | n}, the coprime rule g(pm) = g(p)g(m) for p ∤ m, and one
   Cauchy–Schwarz over all of P. The only fact about primes used anywhere is that Σ 1/p diverges (Mathlib).
2. **Sign rule** (`IPMult/Bits.lean`). If y has zero bits on [j, j+w) and [j+k, j+k+w) (j + w ≤ k) and c, d < 2^w, then
   IP_k(y + c·2^j + d·2^{j+k}) = IP_k(y)·(−1)^{#common 1-bits of c and d}.
3. **A pattern for each pair of primes p < q** (`IPMult/Bits.lean`). With M = pq, B = ⌊2^M/q⌋ + 1 and u = ⌊log₂(qB)⌋:
   p·2^u and pB share no 1-bit, while q·2^u and qB share exactly bit u. So inserting 2^{j+u} + B·2^{j+k} into zero
   digits of m (with q zero digits of room below) leaves IP(pm) unchanged and flips IP(qm). Example (p, q) = (2, 3):
   B = 22, qB = 66, u = 6.
4. **Involution** (`IPMult/Involution.lean`). Toggling the pattern at the first site where it can be toggled is a
   sign-reversing involution of Φ(m) = IP(pm)IP(qm), so only the m with no such site survive; there are at most
   2^R(1 − 2^{1−2D})^K of them in each block of 2^R integers (K disjoint sites, each zone of 2D bits).
5. **Dilates decorrelate** (`IPMult/Dilates.lean`). With D = q + w, K = ⌊k/(2D)⌋ sites and blocks of length 2^R,
   R = k + KD ≤ 3k/2: for fixed p ≠ q, Σ_{m≤M} IP(pm)IP(qm) = o(2^{2k}) uniformly in M ≤ 2^{2k}.
6. **Assembly** (`IPMult/Main.lean`). Choose P with A ≥ max(1, 25/ε²) and τ = 1/|P|²; for large k step 5 gives the dilate
   hypothesis for every pair in P, and step 1 gives |Σ_{m≤X} g(m)IP(m)| ≤ 5X/√A ≤ εX. `IPMult/Seq.lean` sums over the
   scales [4^{j−1}, 4^j) for the single-sequence corollary.

This is T. Tao's argument for the Rudin–Shapiro sequence (MathOverflow 97261), with an exact involution in place of a
total-variation coupling and the pattern placed at partner positions j and j + k. The formal proof simplifies the
original written proof in three places (single Cauchy–Schwarz in step 1, explicit pattern in step 3, uniform blocks
in step 5); the original was checked by two independent AI referees.

| File | Content |
|---|---|
| `IPMult/Statement.lean` | definitions and frozen statements (with `sorry`), sanity checks |
| `IPMult/KBSZ.lean` | finitary Kátai–Bourgain–Sarnak–Ziegler inequality (`kbsz`) |
| `IPMult/Bits.lean` | carry-free insertion, sign rule, the pattern for a pair of primes |
| `IPMult/Involution.lean` | involution lemma and count of the remaining points |
| `IPMult/Dilates.lean` | dilate decorrelation (`dilates_small`) |
| `IPMult/Main.lean` | main theorem, λ and μ corollaries |
| `IPMult/Seq.lean` | single-sequence corollary |
| `IPMult/Check.lean` | ties proofs to frozen statements (`type_of%` checks); `#print axioms` |
| `IPMult.lean` | library root, imports all of the above |
| `Axioms.lean` | `#print axioms` for the main theorems |

## Credits and context

- Question: G. Kalai (MathOverflow 97261); conjecture as stated by Kalai–Kumar–Volk (arXiv:2611.21201).
- Method: T. Tao's MathOverflow answer for Rudin–Shapiro; the criterion of I. Kátai (1986) and of J. Bourgain,
  P. Sarnak and T. Ziegler (2013).
- Earlier results on the same programme: B. Green (AC⁰, 2012); J. Bourgain (Walsh characters; monotone functions).
- Not read: J. Bourgain, J. Anal. Math. 128 (2016); the citer lists of Green, Bourgain and Tal. Kalai's blog (2011)
  reports an unpublished result of Bourgain for "AC0(2) circuits of certain sublinear size"; we do not know its exact
  statement.

The formalization verifies correctness of the stated theorems; it is not a claim of novelty.

## Use of generative AI

The proof, the Lean code and this README were produced by AI agents (Anthropic Claude models, run in Claude Code) in
December 2026. Literature searches were AI-run. Trust in the theorem rests on the Lean check above, which anyone can
rerun.

## Authorship

AI-generated (Claude, Anthropic); maintained by Jessica Liu.

## License

Apache License 2.0 (see `LICENSE`).
