/-
  Main.lean — assembly: Theorem 1 of PROOF_IP from (S1) `kbsz` and (S2) `dilates_small`,
  plus the Möbius / Liouville corollaries.
-/
import Mathlib
import IPMult.Statement
import IPMult.KBSZ
import IPMult.Dilates

open Finset Filter Topology ComplexConjugate

namespace IPMult

/-- A finite set of primes with reciprocal sum at least `A₀` (divergence of Σ 1/p). -/
lemma exists_primes_recip_ge (A₀ : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ A₀ ≤ recipSum P := by
  have hnn : ∀ n, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := fun n =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp not_summable_one_div_on_primes
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht A₀).exists
  refine ⟨(range n).filter Nat.Prime, fun p hp => (mem_filter.mp hp).2, ?_⟩
  refine hn.trans (le_of_eq ?_)
  rw [recipSum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp [Set.indicator_apply]

lemma sum_inv_sq_primes_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (1 : ℝ) / p ^ 2 ≤ 1 := by
  set n := P.sup id + 1
  have hsub : P ⊆ Ioo 1 n := by
    intro p hp
    rw [mem_Ioo]
    exact ⟨(hP p hp).one_lt, Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  calc ∑ p ∈ P, (1 : ℝ) / p ^ 2 ≤ ∑ i ∈ Ioo 1 n, ((i : ℝ) ^ 2)⁻¹ := by
        simp only [one_div]
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((1 : ℕ) + 1) := sum_Ioo_inv_sq_le 1 n
    _ = 1 := by norm_num

/-- **Theorem 1 of PROOF_IP** (same statement as `IP_uncorrelated_multiplicative` in Statement.lean). -/
theorem IP_uncorrelated_multiplicative_proved :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ g : ℕ → ℂ, IsBddMult g →
      ∀ X : ℕ, 2 ^ (2 * k - 2) ≤ X → X ≤ 2 ^ (2 * k) →
        ‖∑ m ∈ Finset.Icc 1 X, g m * (IP k m : ℂ)‖ ≤ ε * X := by
  intro ε hε
  set A₀ : ℝ := max 1 (25 / ε ^ 2)
  obtain ⟨P, hP, hA⟩ := exists_primes_recip_ge A₀
  set A := recipSum P
  have hA1 : 1 ≤ A := le_trans (le_max_left _ _) hA
  have hA25 : 25 / ε ^ 2 ≤ A := le_trans (le_max_right _ _) hA
  have hPne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    have : A = 0 := by simp [A, recipSum, h]
    linarith
  have hPc : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr hPne
  set τ : ℝ := 1 / (P.card : ℝ) ^ 2
  have hτ : 0 < τ := by positivity
  have hτP : (P.card : ℝ) ^ 2 * τ = 1 := by
    simp only [τ]; field_simp
  -- everything that must hold for large k
  have hev : ∀ᶠ k in atTop,
      (∀ pq ∈ P ×ˢ P, pq.1 ≠ pq.2 → ∀ M ≤ 2 ^ (2 * k),
        ‖∑ m ∈ Icc 1 M, (IP k (pq.1 * m) : ℂ) * conj ((IP k (pq.2 * m) : ℂ))‖
          ≤ τ / 4 * 2 ^ (2 * k)) ∧ 2 * P.card ≤ 2 ^ (2 * k - 2) ∧ 1 ≤ k := by
    refine ((eventually_all_finset (P ×ˢ P)).2 fun pq hpq => ?_).and
      (((eventually_ge_atTop (P.card + 2)).mono fun k hk => ?_).and (eventually_ge_atTop 1))
    · by_cases h : pq.1 ≠ pq.2
      · have h1 := (mem_product.mp hpq).1
        have h2 := (mem_product.mp hpq).2
        filter_upwards [dilates_small (hP _ h1) (hP _ h2) h (τ / 4) (by positivity)] with k hk
        exact fun _ => hk
      · exact Eventually.of_forall fun k h' => absurd h' h
    · have : 2 * k - 2 < 2 ^ (2 * k - 2) := Nat.lt_two_pow_self
      omega
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
  refine ⟨k₀, fun k hk g hg X hX1 hX2 => ?_⟩
  obtain ⟨hpairs, hcard, hk1⟩ := hk₀ k hk
  have hXpow : (2 : ℝ) ^ (2 * k) ≤ 4 * X := by
    have e : 2 * k = (2 * k - 2) + 2 := by omega
    have : (2 : ℝ) ^ (2 * k - 2) ≤ X := by exact_mod_cast hX1
    rw [e, pow_add]; norm_num; linarith
  have hX0 : (0 : ℝ) < X := by
    have : 0 < X := lt_of_lt_of_le (by positivity) hX1
    exact_mod_cast this
  have H : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ‖∑ m ∈ Icc 1 (X / max p q), (IP k (p * m) : ℂ) * conj ((IP k (q * m) : ℂ))‖ ≤ τ * X := by
    intro p hp q hq hpq
    have := hpairs (p, q) (mem_product.mpr ⟨hp, hq⟩) hpq (X / max p q)
      (le_trans (Nat.div_le_self _ _) hX2)
    refine this.trans ?_
    nlinarith
  have key := kbsz P hP g (fun n => (IP k n : ℂ)) hg (fun n => (norm_IP k n).le) X τ hτ.le H
  have hsq := sum_inv_sq_primes_le_one P hP
  have hcardX : (2 : ℝ) * P.card ≤ X := by
    have : (2 * P.card : ℕ) ≤ X := le_trans hcard hX1
    exact_mod_cast this
  -- the two square roots are at most X √(2A)
  have hroot : Real.sqrt ((X : ℝ) ^ 2 * (2 * A)) = X * Real.sqrt (2 * A) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX0.le]
  have hs1 : Real.sqrt (X * (X * A + 2 * A * P.card)) ≤ X * Real.sqrt (2 * A) := by
    rw [← hroot]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hcardX (by positivity : (0 : ℝ) ≤ A * X)
    nlinarith
  have hs2 : Real.sqrt (X * (X * A + (P.card : ℝ) ^ 2 * τ * X)) ≤ X * Real.sqrt (2 * A) := by
    rw [← hroot]
    apply Real.sqrt_le_sqrt
    rw [hτP]
    have := mul_le_mul_of_nonneg_left hA1 (sq_nonneg (X : ℝ))
    nlinarith
  -- √(2A) ≤ 1.5 √A, and 5 ≤ ε √A
  set s := Real.sqrt A
  have hs0 : 1 ≤ s := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hA1
  have hsA : s * s = A := Real.mul_self_sqrt (by linarith)
  have h2A : Real.sqrt (2 * A) ≤ 3 / 2 * s := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have h5 : 5 ≤ ε * s := by
    have : (5 / ε) ^ 2 ≤ A := by rw [div_pow]; norm_num; exact hA25
    have h5s : 5 / ε ≤ s := Real.le_sqrt_of_sq_le this
    rw [div_le_iff₀ hε] at h5s
    linarith
  have hfinal : A * ‖∑ m ∈ Icc 1 X, g m * (IP k m : ℂ)‖ ≤ A * (ε * X) := by
    have hsum : A * ‖∑ m ∈ Icc 1 X, g m * (IP k m : ℂ)‖ ≤ 2 * X * (3 / 2 * s) + 2 * X := by
      have := mul_le_mul_of_nonneg_left h2A hX0.le
      nlinarith [key, hs1, hs2, hsq]
    calc A * ‖∑ m ∈ Icc 1 X, g m * (IP k m : ℂ)‖ ≤ 2 * X * (3 / 2 * s) + 2 * X := hsum
      _ ≤ 5 * X * s := by nlinarith
      _ ≤ (ε * s) * X * s := by
          have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ X * s)
          linarith
      _ = A * (ε * X) := by rw [← hsA]; ring
  exact le_of_mul_le_mul_left hfinal (by linarith)

/-! ### Möbius and Liouville -/

lemma isBddMult_of_int (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hb : ∀ n, |f n| ≤ 1) : IsBddMult (fun n => (f n : ℂ)) := by
  refine ⟨fun a b hab => ?_, fun m => ?_⟩
  · show ((f (a * b) : ℤ) : ℂ) = (f a : ℂ) * (f b : ℂ)
    rw [hf.map_mul_of_coprime hab]; push_cast; ring
  · have := hb m
    rw [Complex.norm_intCast]
    exact_mod_cast this

lemma isBddMult_moebius : IsBddMult (fun n => (ArithmeticFunction.moebius n : ℂ)) :=
  isBddMult_of_int _ ArithmeticFunction.isMultiplicative_moebius
    (fun _ => ArithmeticFunction.abs_moebius_le_one)

lemma isBddMult_liouville : IsBddMult (fun n => (ArithmeticFunction.liouville n : ℂ)) := by
  refine isBddMult_of_int _ ArithmeticFunction.isMultiplicative_liouville (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.liouville_apply hn]; simp

lemma tendsto_of_bddMult (g : ℕ → ℂ) (hg : IsBddMult g) :
    Tendsto (fun k : ℕ => ‖∑ m ∈ Finset.Icc 1 (2 ^ (2 * k)), g m * (IP k m : ℂ)‖ / (2 : ℝ) ^ (2 * k))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := IP_uncorrelated_multiplicative_proved (ε / 2) (by positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk g hg (2 ^ (2 * k)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  have hp : (0 : ℝ) < 2 ^ (2 * k) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  push_cast at h
  have := mul_lt_mul_of_pos_right (half_lt_self hε) hp
  linarith

theorem liouville_IP_proved :
    Tendsto (fun k : ℕ => ‖∑ m ∈ Finset.Icc 1 (2 ^ (2 * k)),
        (ArithmeticFunction.liouville m : ℂ) * (IP k m : ℂ)‖ / (2 : ℝ) ^ (2 * k))
      atTop (𝓝 0) :=
  tendsto_of_bddMult _ isBddMult_liouville

theorem moebius_IP_proved :
    Tendsto (fun k : ℕ => ‖∑ m ∈ Finset.Icc 1 (2 ^ (2 * k)),
        (ArithmeticFunction.moebius m : ℂ) * (IP k m : ℂ)‖ / (2 : ℝ) ^ (2 * k))
      atTop (𝓝 0) :=
  tendsto_of_bddMult _ isBddMult_moebius

end IPMult
