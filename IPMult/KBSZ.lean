/-
  KBSZ.lean — (S1) the finitary Kátai–Bourgain–Sarnak–Ziegler inequality, single Cauchy–Schwarz form.
  For any F with |F| ≤ 1, any 1-bounded multiplicative g, any finite set P of
  primes with A = Σ_{p∈P} 1/p, and τ ≥ 0 bounding the off-diagonal dilate sums by τN:
    A ‖Σ_{n≤N} g F‖ ≤ √(N(NA + 2A|P|)) + 2N Σ_{p∈P} 1/p² + √(N(NA + |P|²τN)).
-/
import Mathlib
import IPMult.Statement

open Finset ComplexConjugate

namespace IPMult

/-- Cauchy–Schwarz with a 1-bounded weight. -/
lemma norm_sum_mul_le_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i * b i‖ ≤ Real.sqrt (s.card * ∑ i ∈ s, ‖b i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖b i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi)
  refine h1.trans (Real.le_sqrt_of_sq_le ?_)
  have := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖)
  simpa using this

lemma Icc_one_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n; simp; omega

lemma card_Icc_one (N : ℕ) : ((Icc 1 N).card : ℝ) = N := by
  simp

/-- number of multiples of `d` in `[1, N]`. -/
lemma card_filter_dvd (N d : ℕ) : ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [Icc_one_eq_Ioc]; exact Nat.Ioc_filter_dvd_card_eq_div N d

lemma natdiv_le (N d : ℕ) : (((N / d : ℕ)) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

lemma natdiv_ge (N d : ℕ) : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have h := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rw [Nat.floor_div_eq_div] at h
  exact h.le

/-- ω_P(n) = number of p ∈ P dividing n. -/
noncomputable def omegaP (P : Finset ℕ) (n : ℕ) : ℝ := ((P.filter (· ∣ n)).card : ℝ)

/-- A = Σ_{p∈P} 1/p. -/
noncomputable def recipSum (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

lemma omegaP_eq (P : Finset ℕ) (n : ℕ) :
    omegaP P n = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
  simp [omegaP, Finset.sum_boole]

lemma sum_omegaP (P : Finset ℕ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, omegaP P n = ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
  simp_rw [omegaP_eq]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_boole, card_filter_dvd]

lemma sum_omegaP_ge (P : Finset ℕ) (N : ℕ) :
    (N : ℝ) * recipSum P - P.card ≤ ∑ n ∈ Icc 1 N, omegaP P n := by
  rw [sum_omegaP, recipSum, mul_sum]
  have : ∑ p ∈ P, ((N : ℝ) * (1 / p) - 1) ≤ ∑ p ∈ P, ((N / p : ℕ) : ℝ) :=
    sum_le_sum fun p _ => by have := natdiv_ge N p; rw [mul_one_div]; exact this
  simpa [sum_sub_distrib] using this

lemma sum_omegaP_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ∑ n ∈ Icc 1 N, omegaP P n ^ 2 ≤ (N : ℝ) * recipSum P + (N : ℝ) * recipSum P ^ 2 := by
  -- expand the square
  have hexp : ∀ n, omegaP P n ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
    intro n
    rw [omegaP_eq, sq, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Icc 1 N) (t := P)]
  -- bound each (p, q) entry
  have hentry : ∀ p ∈ P, ∀ q ∈ P,
      ∑ n ∈ Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
        ≤ (if p = q then (N : ℝ) * (1 / p) else 0) + (N : ℝ) * (1 / p) * (1 / q) := by
    intro p hp q hq
    rw [Finset.sum_boole]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, if_true]
      rw [card_filter_dvd]
      have := natdiv_le N p
      have h2 : (0 : ℝ) ≤ (N : ℝ) / p * (1 / p) := by positivity
      rw [mul_one_div]; linarith
    · have hcop : Nat.Coprime p q := (Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq
      have hfilt : (Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n) = (Icc 1 N).filter ((p * q) ∣ ·) := by
        ext n
        simp only [mem_filter]
        constructor
        · rintro ⟨h, h1, h2⟩; exact ⟨h, hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        · rintro ⟨h, h1⟩
          exact ⟨h, (Nat.dvd_mul_right p q).trans h1, (Nat.dvd_mul_left q p).trans h1⟩
      rw [hfilt, card_filter_dvd, if_neg hpq, zero_add]
      have := natdiv_le N (p * q)
      rw [Nat.cast_mul] at this
      calc ((N / (p * q) : ℕ) : ℝ) ≤ N / (p * q) := this
        _ = N * (1 / p) * (1 / q) := by ring
  calc ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
      ≤ ∑ p ∈ P, ∑ q ∈ P,
          ((if p = q then (N : ℝ) * (1 / p) else 0) + (N : ℝ) * (1 / p) * (1 / q)) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => hentry p hp q hq
    _ = (N : ℝ) * recipSum P + (N : ℝ) * recipSum P ^ 2 := by
        have e1 : ∑ p ∈ P, ∑ q ∈ P, (if p = q then (N : ℝ) * (1 / p) else 0)
            = (N : ℝ) * recipSum P := by
          rw [recipSum, mul_sum]
          refine sum_congr rfl fun p hp => ?_
          simp [hp]
        have e2 : ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) * (1 / p) * (1 / q) = (N : ℝ) * recipSum P ^ 2 := by
          rw [recipSum, sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun q _ => by ring
        simp only [sum_add_distrib, e1, e2]

lemma sum_diag_eq (P : Finset ℕ) (N : ℕ) :
    ∑ p ∈ P, ∑ q ∈ P, (if p = q then (N : ℝ) * (1 / p) else 0) = (N : ℝ) * recipSum P := by
  rw [recipSum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  simp [hp]

/-- Turán–Kubilius: Σ_{n≤N} (ω(n) − A)² ≤ NA + 2A|P|. -/
lemma turan_kubilius (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (omegaP P n - recipSum P) ^ 2
      ≤ (N : ℝ) * recipSum P + 2 * recipSum P * P.card := by
  have hA : 0 ≤ recipSum P := sum_nonneg fun p _ => by positivity
  have hexp : ∑ n ∈ Icc 1 N, (omegaP P n - recipSum P) ^ 2
      = ∑ n ∈ Icc 1 N, omegaP P n ^ 2 - 2 * recipSum P * ∑ n ∈ Icc 1 N, omegaP P n
        + N * recipSum P ^ 2 := by
    have : ∀ n, (omegaP P n - recipSum P) ^ 2
        = omegaP P n ^ 2 - 2 * recipSum P * omegaP P n + recipSum P ^ 2 := fun n => by ring
    rw [sum_congr rfl (fun n _ => this n), sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul, card_Icc_one]
  rw [hexp]
  have h1 := sum_omegaP_sq_le P hP N
  have h2 := mul_le_mul_of_nonneg_left (sum_omegaP_ge P N) (by linarith : 0 ≤ 2 * recipSum P)
  nlinarith

/-! ## The main inequality -/

lemma filter_dvd_eq_image (N p : ℕ) (hp : 0 < p) :
    (Icc 1 N).filter (p ∣ ·) = (Icc 1 (N / p)).image (p * ·) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, m, rfl⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at h1
      · exact h
    · rw [Nat.le_div_iff_mul_le hp]; linarith [mul_comm p m]
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨Nat.mul_pos hp h1, ?_⟩, dvd_mul_right p m⟩
    rw [Nat.le_div_iff_mul_le hp] at h2; linarith [mul_comm p m]

lemma sum_filter_dvd (N p : ℕ) (hp : 0 < p) (f : ℕ → ℂ) :
    ∑ n ∈ (Icc 1 N).filter (p ∣ ·), f n = ∑ m ∈ Icc 1 (N / p), f (p * m) := by
  rw [filter_dvd_eq_image N p hp, sum_image]
  intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hp h

lemma Icc_div_eq_filter (N p : ℕ) (hp : 0 < p) :
    Icc 1 (N / p) = (Icc 1 N).filter (fun m => p * m ≤ N) := by
  ext m
  simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by nlinarith⟩, by linarith [mul_comm p m]⟩
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith [mul_comm p m]⟩

lemma sum_gF_omega (P : Finset ℕ) (hP0 : ∀ p ∈ P, 0 < p) (g F : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, g n * F n * (omegaP P n : ℂ)
      = ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), g (p * m) * F (p * m) := by
  simp_rw [omegaP_eq]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter_dvd N p (hP0 p hp) (fun n => g n * F n), sum_filter]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma err_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (g F : ℕ → ℂ) (hg : IsBddMult g)
    (hF : ∀ n, ‖F n‖ ≤ 1) (N : ℕ) :
    ‖∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), g (p * m) * F (p * m)
      - ∑ p ∈ P, g p * ∑ m ∈ Icc 1 (N / p), g m * F (p * m)‖
      ≤ 2 * N * ∑ p ∈ P, (1 : ℝ) / p ^ 2 := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum, ← sum_sub_distrib]
  have hterm : ∀ m ∈ Icc 1 (N / p),
      ‖g (p * m) * F (p * m) - g p * (g m * F (p * m))‖ ≤ if p ∣ m then (2 : ℝ) else 0 := by
    intro m _
    by_cases hd : p ∣ m
    · rw [if_pos hd]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖g (p * m) * F (p * m)‖ ≤ 1 := by
        rw [norm_mul]; exact mul_le_one₀ (hg.2 _) (norm_nonneg _) (hF _)
      have h2 : ‖g p * (g m * F (p * m))‖ ≤ 1 := by
        rw [norm_mul, norm_mul]
        exact mul_le_one₀ (hg.2 _) (by positivity)
          (mul_le_one₀ (hg.2 _) (norm_nonneg _) (hF _))
      linarith
    · rw [if_neg hd, hg.1 p m ((Nat.Prime.coprime_iff_not_dvd (hP p hp)).2 hd)]
      simp [mul_assoc]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, card_filter_dvd, nsmul_eq_mul,
    Nat.div_div_eq_div_mul]
  have := natdiv_le N (p * p)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
  rw [Nat.cast_mul] at this
  calc ((N / (p * p) : ℕ) : ℝ) * 2 ≤ N / (p * p) * 2 := by linarith
    _ = 2 * N * (1 / p ^ 2) := by field_simp

/-- the inner prime sum S(m) = Σ_{p∈P, pm≤N} g(p) F(pm). -/
noncomputable def dilSum (P : Finset ℕ) (g F : ℕ → ℂ) (N m : ℕ) : ℂ :=
  ∑ p ∈ P, if p * m ≤ N then g p * F (p * m) else 0

lemma main_rewrite (P : Finset ℕ) (hP0 : ∀ p ∈ P, 0 < p) (g F : ℕ → ℂ) (N : ℕ) :
    ∑ p ∈ P, g p * ∑ m ∈ Icc 1 (N / p), g m * F (p * m)
      = ∑ m ∈ Icc 1 N, g m * dilSum P g F N m := by
  have : ∀ p ∈ P, g p * ∑ m ∈ Icc 1 (N / p), g m * F (p * m)
      = ∑ m ∈ Icc 1 N, if p * m ≤ N then g m * (g p * F (p * m)) else 0 := by
    intro p hp
    rw [Icc_div_eq_filter N p (hP0 p hp), sum_filter, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [dilSum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

lemma second_moment (P : Finset ℕ) (hP0 : ∀ p ∈ P, 0 < p) (g F : ℕ → ℂ) (hg : IsBddMult g)
    (hF : ∀ n, ‖F n‖ ≤ 1) (N : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (H : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ‖∑ m ∈ Icc 1 (N / max p q), F (p * m) * conj (F (q * m))‖ ≤ τ * N) :
    ∑ m ∈ Icc 1 N, ‖dilSum P g F N m‖ ^ 2
      ≤ (N : ℝ) * recipSum P + (P.card : ℝ) ^ 2 * τ * N := by
  -- expand Σ_m |S(m)|² as a double sum over primes
  have hexp : ∑ m ∈ Icc 1 N, dilSum P g F N m * conj (dilSum P g F N m)
      = ∑ p ∈ P, ∑ q ∈ P, (g p * conj (g q)) *
          ∑ m ∈ Icc 1 (N / max p q), F (p * m) * conj (F (q * m)) := by
    simp only [dilSum, map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [Icc_div_eq_filter N _ (lt_max_of_lt_left (hP0 p hp)), sum_filter, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hmax : max p q * m ≤ N ↔ p * m ≤ N ∧ q * m ≤ N := by
      rw [max_mul_of_nonneg _ _ (Nat.zero_le m), max_le_iff]
    by_cases h1 : p * m ≤ N <;> by_cases h2 : q * m ≤ N <;> simp [h1, h2, hmax]
    ring
  have hre : (∑ m ∈ Icc 1 N, ‖dilSum P g F N m‖ ^ 2 : ℝ)
      = (∑ m ∈ Icc 1 N, dilSum P g F N m * conj (dilSum P g F N m)).re := by
    simp_rw [Complex.mul_conj']
    norm_cast
  rw [hre, hexp]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum fun p _ => norm_sum_le _ _).trans ?_
  have hb : ∀ p ∈ P, ∀ q ∈ P, ‖(g p * conj (g q)) *
      ∑ m ∈ Icc 1 (N / max p q), F (p * m) * conj (F (q * m))‖
        ≤ (if p = q then (N : ℝ) * (1 / p) else 0) + τ * N := by
    intro p hp q hq
    have hc : ‖g p * conj (g q)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]; exact mul_le_one₀ (hg.2 _) (norm_nonneg _) (hg.2 _)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
    have hτN : (0 : ℝ) ≤ τ * N := by positivity
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl, max_self]
      have h1 : ‖∑ m ∈ Icc 1 (N / p), F (p * m) * conj (F (p * m))‖ ≤ ((N / p : ℕ) : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have := sum_le_sum (s := Icc 1 (N / p)) (fun m _ =>
          (show ‖F (p * m) * conj (F (p * m))‖ ≤ 1 by
            rw [norm_mul, Complex.norm_conj]; exact mul_le_one₀ (hF _) (norm_nonneg _) (hF _)))
        simpa using this
      have h2 := natdiv_le N p
      rw [mul_one_div]; linarith
    · rw [if_neg hpq, zero_add]; exact H p hp q hq hpq
  refine (sum_le_sum fun p hp => sum_le_sum fun q hq => hb p hp q hq).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_diag_eq P N, sum_const, nsmul_eq_mul]
  ring

/-- **(S1) Finitary KBSZ inequality** (single Cauchy–Schwarz form). -/
theorem kbsz (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (g F : ℕ → ℂ) (hg : IsBddMult g)
    (hF : ∀ n, ‖F n‖ ≤ 1) (N : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (H : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ‖∑ m ∈ Icc 1 (N / max p q), F (p * m) * conj (F (q * m))‖ ≤ τ * N) :
    recipSum P * ‖∑ n ∈ Icc 1 N, g n * F n‖
      ≤ Real.sqrt (N * (N * recipSum P + 2 * recipSum P * P.card))
        + 2 * N * ∑ p ∈ P, (1 : ℝ) / p ^ 2
        + Real.sqrt (N * (N * recipSum P + (P.card : ℝ) ^ 2 * τ * N)) := by
  have hP0 : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  have hA : 0 ≤ recipSum P := sum_nonneg fun p _ => by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set A := recipSum P
  -- A·Σ gF = Σ gFω − Σ gF(ω − A)
  have hdec : (A : ℂ) * ∑ n ∈ Icc 1 N, g n * F n
      = ∑ n ∈ Icc 1 N, g n * F n * (omegaP P n : ℂ)
        - ∑ n ∈ Icc 1 N, g n * F n * ((omegaP P n - A : ℝ) : ℂ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    push_cast; ring
  have hL : A * ‖∑ n ∈ Icc 1 N, g n * F n‖ = ‖(A : ℂ) * ∑ n ∈ Icc 1 N, g n * F n‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hA]
  -- Turán–Kubilius term
  have hTK : ‖∑ n ∈ Icc 1 N, g n * F n * ((omegaP P n - A : ℝ) : ℂ)‖
      ≤ Real.sqrt (N * (N * A + 2 * A * P.card)) := by
    have := norm_sum_mul_le_sqrt (Icc 1 N) (fun n => g n * F n)
      (fun n => ((omegaP P n - A : ℝ) : ℂ)) (fun n _ => by
        rw [norm_mul]; exact mul_le_one₀ (hg.2 _) (norm_nonneg _) (hF _))
    refine this.trans (Real.sqrt_le_sqrt ?_)
    rw [card_Icc_one]
    refine mul_le_mul_of_nonneg_left ?_ hN
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact turan_kubilius P hP N
  -- ω term = error + main
  have hmain : ‖∑ m ∈ Icc 1 N, g m * dilSum P g F N m‖
      ≤ Real.sqrt (N * (N * A + (P.card : ℝ) ^ 2 * τ * N)) := by
    refine (norm_sum_mul_le_sqrt (Icc 1 N) g _ (fun n _ => hg.2 n)).trans (Real.sqrt_le_sqrt ?_)
    rw [card_Icc_one]
    exact mul_le_mul_of_nonneg_left (second_moment P hP0 g F hg hF N τ hτ H) hN
  have herr := err_bound P hP g F hg hF N
  rw [sum_gF_omega P hP0 g F N] at hdec
  rw [main_rewrite P hP0 g F N] at herr
  have hω : ‖∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), g (p * m) * F (p * m)‖
      ≤ 2 * N * ∑ p ∈ P, (1 : ℝ) / p ^ 2 + Real.sqrt (N * (N * A + (P.card : ℝ) ^ 2 * τ * N)) := by
    have := norm_add_le (∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), g (p * m) * F (p * m)
      - ∑ m ∈ Icc 1 N, g m * dilSum P g F N m) (∑ m ∈ Icc 1 N, g m * dilSum P g F N m)
    rw [sub_add_cancel] at this
    linarith
  rw [hL, hdec]
  refine (norm_sub_le _ _).trans ?_
  linarith

end IPMult
