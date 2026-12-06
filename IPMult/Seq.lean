/-
  Seq.lean — the single-sequence corollary: a(m) = IP_{k(m)}(m), k(m) = ⌊log₂ m⌋/2 + 1,
  satisfies Σ_{m ≤ X} g(m) a(m) = o(X) for every 1-bounded multiplicative g.
-/
import Mathlib
import IPMult.Statement
import IPMult.Dilates
import IPMult.Main

open Finset Filter Topology

namespace IPMult

lemma kappa_eq_iff {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    Nat.log 2 m / 2 + 1 = j ↔ 2 ^ (2 * j - 2) ≤ m ∧ m < 2 ^ (2 * j) := by
  rw [← Nat.le_log_iff_pow_le (by norm_num) (by omega), ← Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]
  omega

lemma norm_sum_le_card (s : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖∑ m ∈ s, f m‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun m _ => hf m).trans ?_
  simp

lemma sum_Icc_split (f : ℕ → ℂ) {L Y : ℕ} (hL : 1 ≤ L) (hLY : L ≤ Y) :
    ∑ m ∈ Icc L Y, f m = ∑ m ∈ Icc 1 Y, f m - ∑ m ∈ Icc 1 L, f m + f L := by
  have h1 : Icc 1 Y = Icc 1 (L - 1) ∪ Icc L Y := by
    ext m; simp only [mem_union, mem_Icc]; omega
  have h2 : Disjoint (Icc 1 (L - 1)) (Icc L Y) := by
    rw [disjoint_left]; intro m h h'; simp only [mem_Icc] at h h'; omega
  have h3 : Icc 1 L = Icc 1 (L - 1) ∪ {L} := by
    ext m; simp only [mem_union, mem_Icc, mem_singleton]; omega
  have h4 : Disjoint (Icc 1 (L - 1)) {L} := by
    rw [disjoint_singleton_right]; simp only [mem_Icc]; omega
  rw [h1, sum_union h2, h3, sum_union h4, sum_singleton]
  ring

lemma geom4_le : ∀ J : ℕ, ∑ j ∈ Icc 1 J, (2 : ℝ) ^ (2 * j) ≤ 4 / 3 * 2 ^ (2 * J)
  | 0 => by norm_num
  | J + 1 => by
    rw [sum_Icc_succ_top (by omega), mul_add, pow_add]
    have := geom4_le J
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * J)]

/-- **Single-sequence corollary** (same statement as `seq_uncorrelated_multiplicative`). -/
theorem seq_uncorrelated_multiplicative_proved (g : ℕ → ℂ) (hg : IsBddMult g) :
    Tendsto (fun X : ℕ => ‖∑ m ∈ Finset.Icc 1 X, g m * (a m : ℂ)‖ / (X : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / 32
  have hε' : 0 < ε' := by positivity
  obtain ⟨k₀, hk₀⟩ := IP_uncorrelated_multiplicative_proved ε' hε'
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε' (by norm_num : (1 / 2 : ℝ) < 1)
  set j₀ := k₀ + N + 1
  set C : ℝ := j₀ * 2 ^ (2 * j₀)
  have hC : 0 ≤ C := by positivity
  have hterm : ∀ m, ‖g m * (IP (Nat.log 2 m / 2 + 1) m : ℂ)‖ ≤ 1 := fun m => by
    rw [norm_mul, norm_IP]; simpa using hg.2 m
  have hterm' : ∀ j m, ‖g m * (IP j m : ℂ)‖ ≤ 1 := fun j m => by
    rw [norm_mul, norm_IP]; simpa using hg.2 m
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨X₀ + 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  set J := Nat.log 2 X / 2 + 1
  have hJ1 : 1 ≤ J := by omega
  have hXJ : 2 ^ (2 * J - 2) ≤ X ∧ X < 2 ^ (2 * J) := (kappa_eq_iff hX1 hJ1).mp rfl
  -- fiberwise decomposition by the scale k(m)
  have hmaps : ∀ m ∈ Icc 1 X, Nat.log 2 m / 2 + 1 ∈ Icc 1 J := by
    intro m hm
    rw [mem_Icc] at hm ⊢
    exact ⟨by omega, by have := Nat.log_mono_right (b := 2) hm.2; omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  -- bound each block
  have hblock : ∀ j ∈ Icc 1 J,
      ‖∑ m ∈ (Icc 1 X).filter (fun m => Nat.log 2 m / 2 + 1 = j), g m * (a m : ℂ)‖
        ≤ (if j < j₀ then (2 : ℝ) ^ (2 * j₀) else 0) + 3 * ε' * 2 ^ (2 * j) := by
    intro j hj
    rw [mem_Icc] at hj
    set L := 2 ^ (2 * j - 2)
    set Y := min X (2 ^ (2 * j) - 1)
    have hL1 : 1 ≤ L := Nat.one_le_two_pow
    have hLX : L ≤ X := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hXJ.1
    have hL4 : L < 2 ^ (2 * j) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hLY : L ≤ Y := le_min hLX (by omega)
    have hY : Y ≤ 2 ^ (2 * j) := by omega
    have hfilt : (Icc 1 X).filter (fun m => Nat.log 2 m / 2 + 1 = j) = Icc L Y := by
      ext m
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := (kappa_eq_iff h1 hj.1).mp h3
        exact ⟨this.1, le_min h2 (by omega)⟩
      · rintro ⟨h1, h2⟩
        have hm1 : 1 ≤ m := le_trans hL1 h1
        refine ⟨⟨hm1, le_trans h2 (min_le_left _ _)⟩, (kappa_eq_iff hm1 hj.1).mpr ⟨h1, ?_⟩⟩
        have := min_le_right X (2 ^ (2 * j) - 1); omega
    rw [hfilt]
    have hsame : ∑ m ∈ Icc L Y, g m * (a m : ℂ) = ∑ m ∈ Icc L Y, g m * (IP j m : ℂ) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      have : Nat.log 2 m / 2 + 1 = j := (kappa_eq_iff (le_trans hL1 hm.1) hj.1).mpr ⟨hm.1, by omega⟩
      simp only [a, this]
    rw [hsame]
    by_cases hj0 : j < j₀
    · rw [if_pos hj0]
      have h1 := norm_sum_le_card (Icc L Y) _ (hterm' j)
      have h2 : ((Icc L Y).card : ℝ) ≤ 2 ^ (2 * j₀) := by
        have : (Icc L Y).card ≤ 2 ^ (2 * j₀) := by
          rw [Nat.card_Icc]
          have : 2 ^ (2 * j) ≤ 2 ^ (2 * j₀) := Nat.pow_le_pow_right two_pos (by omega)
          omega
        exact_mod_cast this
      have h3 : (0 : ℝ) ≤ 3 * ε' * 2 ^ (2 * j) := by positivity
      linarith
    · rw [if_neg hj0, zero_add, sum_Icc_split _ hL1 hLY]
      have hjk : j ≥ k₀ := by omega
      have hY1 := hk₀ j hjk g hg Y (by omega) hY
      have hL2 := hk₀ j hjk g hg L le_rfl hL4.le
      have hone : (1 : ℝ) ≤ ε' * 2 ^ (2 * j) := by
        have h1 : (1 / 2 : ℝ) ^ (2 * j) ≤ (1 / 2) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2 : (1 : ℝ) = (1 / 2) ^ (2 * j) * 2 ^ (2 * j) := by rw [← mul_pow]; norm_num
        rw [h2]
        exact mul_le_mul_of_nonneg_right (h1.trans hN.le) (by positivity)
      have hYr : (Y : ℝ) ≤ 2 ^ (2 * j) := by exact_mod_cast hY
      have hLr : (L : ℝ) ≤ 2 ^ (2 * j) := by exact_mod_cast hL4.le
      have hfL := hterm' j L
      calc ‖∑ m ∈ Icc 1 Y, g m * (IP j m : ℂ) - ∑ m ∈ Icc 1 L, g m * (IP j m : ℂ)
            + g L * (IP j L : ℂ)‖
          ≤ ‖∑ m ∈ Icc 1 Y, g m * (IP j m : ℂ)‖ + ‖∑ m ∈ Icc 1 L, g m * (IP j m : ℂ)‖
            + ‖g L * (IP j L : ℂ)‖ := by
            refine (norm_add_le _ _).trans ?_
            gcongr
            exact norm_sub_le _ _
        _ ≤ ε' * Y + ε' * L + 1 := by linarith
        _ ≤ 3 * ε' * 2 ^ (2 * j) := by nlinarith
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hblock)
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hfirst : ∑ j ∈ Icc 1 J, (if j < j₀ then (2 : ℝ) ^ (2 * j₀) else 0) ≤ C := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : ((Icc 1 J).filter (fun j => j < j₀)).card ≤ j₀ := by
      calc ((Icc 1 J).filter (fun j => j < j₀)).card ≤ (range j₀).card := by
            apply card_le_card
            intro j hj; simp only [mem_filter] at hj; exact mem_range.mpr hj.2
        _ = j₀ := card_range _
    have : (((Icc 1 J).filter (fun j => j < j₀)).card : ℝ) ≤ j₀ := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hgeom := geom4_le J
  have hJX : (2 : ℝ) ^ (2 * J) ≤ 4 * X := by
    have e : 2 * J = (2 * J - 2) + 2 := by omega
    have : (2 : ℝ) ^ (2 * J - 2) ≤ X := by exact_mod_cast hXJ.1
    rw [e, pow_add]; norm_num; linarith
  have htot : ‖∑ j ∈ Icc 1 J, ∑ m ∈ (Icc 1 X).filter (fun m => Nat.log 2 m / 2 + 1 = j),
      g m * (a m : ℂ)‖ ≤ C + ε / 2 * X := by
    have h3 : 3 * ε' * ∑ j ∈ Icc 1 J, (2 : ℝ) ^ (2 * j) ≤ 3 * ε' * (4 / 3 * (4 * X)) := by
      apply mul_le_mul_of_nonneg_left (hgeom.trans (by linarith)) (by positivity)
    have : 3 * ε' * (4 / 3 * (4 * (X : ℝ))) = ε / 2 * X := by simp only [ε']; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hXpos]
  have hCX : C < ε / 2 * X := by
    have h1 : (X₀ : ℝ) < X := by exact_mod_cast (show X₀ < X by omega)
    have h2 : 2 * C / ε < X := lt_trans hX₀ h1
    rw [div_lt_iff₀ hε] at h2
    linarith
  linarith

end IPMult
