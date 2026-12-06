/-
  Bits.lean — bit-level lemmas for (S2):
  * carry-free insertion into a zero window;
  * zero windows survive multiplication by a small p;
  * the sign rule: inserting c at j and d at j+k multiplies IP_k by (-1)^{#common bits of c,d};
  * the non-degeneracy witness for a pair of primes p < q.
-/
import Mathlib
import IPMult.Statement

open Finset

namespace IPMult

/-- `y` has zero bits on the window `[j, j+w)`. -/
def ZeroOn (y j w : ℕ) : Prop := ∀ i, j ≤ i → i < j + w → y.testBit i = false

lemma eq_of_zeroOn {y j w : ℕ} (hy : ZeroOn y j w) :
    y = 2 ^ (j + w) * (y / 2 ^ (j + w)) + y % 2 ^ j := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hl : y % 2 ^ j < 2 ^ (j + w) :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right two_pos (by omega))
  rw [Nat.testBit_two_pow_mul_add _ hl]
  split_ifs with hi
  · rw [Nat.testBit_mod_two_pow]
    by_cases hij : i < j
    · simp [hij]
    · simp only [hij, decide_false, Bool.false_and]
      exact hy i (by omega) hi
  · rw [Nat.testBit_div_two_pow]; congr 1; omega

lemma testBit_low {y i j : ℕ} (hi : i < j) : y.testBit i = (y % 2 ^ j).testBit i := by
  rw [Nat.testBit_mod_two_pow]; simp [hi]

lemma testBit_high {y i n : ℕ} (hi : n ≤ i) : y.testBit i = (y / 2 ^ n).testBit (i - n) := by
  rw [Nat.testBit_div_two_pow]; congr 1; omega

/-- Carry-free insertion of `c < 2^w` into a zero window `[j, j+w)`. -/
lemma testBit_insert {y j w c : ℕ} (hy : ZeroOn y j w) (hc : c < 2 ^ w) (i : ℕ) :
    (y + c * 2 ^ j).testBit i
      = if j ≤ i ∧ i < j + w then c.testBit (i - j) else y.testBit i := by
  have hy' := eq_of_zeroOn hy
  set l := y % 2 ^ j with hl_def
  set h := y / 2 ^ (j + w) with hh_def
  have hl : l < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hsum : y + c * 2 ^ j = 2 ^ (j + w) * h + (2 ^ j * c + l) := by
    conv_lhs => rw [hy']
    ring
  have hcl : 2 ^ j * c + l < 2 ^ (j + w) := by
    calc 2 ^ j * c + l < 2 ^ j * c + 2 ^ j := by omega
      _ = 2 ^ j * (c + 1) := by ring
      _ ≤ 2 ^ j * 2 ^ w := Nat.mul_le_mul_left _ hc
      _ = 2 ^ (j + w) := by rw [pow_add]
  rw [hsum, Nat.testBit_two_pow_mul_add h hcl]
  by_cases h1 : i < j
  · rw [if_pos (by omega), Nat.testBit_two_pow_mul_add c hl, if_pos h1, if_neg (by omega),
      hl_def, Nat.testBit_mod_two_pow]
    simp [h1]
  · by_cases h2 : i < j + w
    · rw [if_pos h2, Nat.testBit_two_pow_mul_add c hl, if_neg h1, if_pos ⟨by omega, h2⟩]
    · rw [if_neg h2, if_neg (by omega), hh_def, Nat.testBit_div_two_pow]
      congr 1; omega

/-- Zero windows survive multiplication by `p < 2^ℓ`. -/
lemma zeroOn_mul {m j w ℓ p : ℕ} (hm : ZeroOn m (j - ℓ) (ℓ + w)) (hℓ : ℓ ≤ j)
    (hp : p < 2 ^ ℓ) : ZeroOn (p * m) j w := by
  have hm' := eq_of_zeroOn hm
  have e : j - ℓ + (ℓ + w) = j + w := by omega
  rw [e] at hm'
  set l := m % 2 ^ (j - ℓ)
  set h := m / 2 ^ (j + w)
  have hl : l < 2 ^ (j - ℓ) := Nat.mod_lt _ (by positivity)
  have hpl : p * l < 2 ^ j := by
    calc p * l < 2 ^ ℓ * 2 ^ (j - ℓ) := Nat.mul_lt_mul_of_lt_of_lt hp hl
      _ = 2 ^ j := by rw [← pow_add]; congr 1; omega
  have hsum : p * m = 2 ^ (j + w) * (p * h) + p * l := by
    conv_lhs => rw [hm']
    ring
  intro i hi1 hi2
  have hpl' : p * l < 2 ^ (j + w) :=
    lt_of_lt_of_le hpl (Nat.pow_le_pow_right two_pos (by omega))
  rw [hsum, Nat.testBit_two_pow_mul_add _ hpl', if_pos hi2]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hpl (Nat.pow_le_pow_right two_pos hi1))

/-- number of common 1-bits of `c` and `d` below `w`. -/
def andCount (c d w : ℕ) : ℕ :=
  ((range w).filter (fun i => (c.testBit i && d.testBit i) = true)).card

/-- **Sign rule.** Inserting `c` at `j` and `d` at `j + k` into zero windows multiplies `IP k`
by `(-1)^{andCount c d w}`. -/
lemma IP_insert {k y j w c d : ℕ} (hjw : j + w ≤ k) (h1 : ZeroOn y j w)
    (h2 : ZeroOn y (j + k) w) (hc : c < 2 ^ w) (hd : d < 2 ^ w) :
    IP k (y + c * 2 ^ j + d * 2 ^ (j + k)) = IP k y * (-1) ^ andCount c d w := by
  have h2' : ZeroOn (y + c * 2 ^ j) (j + k) w := by
    intro i hi1 hi2
    rw [testBit_insert h1 hc, if_neg (by omega)]
    exact h2 i hi1 hi2
  have hb : ∀ i, (y + c * 2 ^ j + d * 2 ^ (j + k)).testBit i
      = if j + k ≤ i ∧ i < j + k + w then d.testBit (i - (j + k))
        else if j ≤ i ∧ i < j + w then c.testBit (i - j) else y.testBit i := by
    intro i
    rw [testBit_insert h2' hd, testBit_insert h1 hc]
  set y2 := y + c * 2 ^ j + d * 2 ^ (j + k)
  set W := (range w).filter (fun i => (c.testBit i && d.testBit i) = true)
  have hset : (range k).filter (fun i => (y2.testBit i && y2.testBit (i + k)) = true)
      = (range k).filter (fun i => (y.testBit i && y.testBit (i + k)) = true)
        ∪ W.map (addRightEmbedding j) := by
    ext i
    simp only [mem_union, mem_filter, mem_range, mem_map, addRightEmbedding_apply, hb, W]
    constructor
    · rintro ⟨hik, hbits⟩
      by_cases hw : j ≤ i ∧ i < j + w
      · right
        refine ⟨i - j, ⟨by omega, ?_⟩, by omega⟩
        rw [if_neg (by omega), if_pos hw, if_pos (by omega)] at hbits
        have e : i + k - (j + k) = i - j := by omega
        rw [e] at hbits
        exact hbits
      · left
        refine ⟨hik, ?_⟩
        rw [if_neg (by omega), if_neg hw, if_neg (by omega), if_neg (by omega)] at hbits
        exact hbits
    · rintro (⟨hik, hbits⟩ | ⟨a, ⟨ha, hbits⟩, rfl⟩)
      · by_cases hw : j ≤ i ∧ i < j + w
        · exfalso
          rw [h1 i hw.1 hw.2] at hbits
          simp at hbits
        · refine ⟨hik, ?_⟩
          rw [if_neg (by omega), if_neg hw, if_neg (by omega), if_neg (by omega)]
          exact hbits
      · refine ⟨by omega, ?_⟩
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
        have e1 : a + j - j = a := by omega
        have e2 : a + j + k - (j + k) = a := by omega
        rw [e1, e2]
        exact hbits
  have hdisj : Disjoint ((range k).filter (fun i => (y.testBit i && y.testBit (i + k)) = true))
      (W.map (addRightEmbedding j)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [mem_filter, mem_range, mem_map, addRightEmbedding_apply, W] at hi hi'
    obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hi'
    rw [h1 (a + j) (by omega) (by omega)] at hi
    simp at hi
  unfold IP
  rw [hset, card_union_of_disjoint hdisj, card_map, pow_add]
  rfl

/-- **Non-degeneracy witness** for primes `p < q`: the pattern `(2^u, B)` gives sign `+1` for `p`
and `-1` for `q`. -/
lemma witness {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∃ u B w : ℕ, p * 2 ^ u < 2 ^ w ∧ q * 2 ^ u < 2 ^ w ∧ p * B < 2 ^ w ∧ q * B < 2 ^ w ∧
      andCount (p * 2 ^ u) (p * B) w = 0 ∧ andCount (q * 2 ^ u) (q * B) w = 1 := by
  have hp2 := hp.two_le
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  set M := p * q
  have hM : M < 2 ^ M := Nat.lt_two_pow_self
  set B := 2 ^ M / q + 1
  have hq0 : 0 < q := by omega
  have hqB : 2 ^ M < q * B := by
    have := Nat.lt_div_mul_add (a := 2 ^ M) hq0
    simp only [B]; nlinarith [this]
  have hpB : p * B < 2 ^ M := by
    have h1 : 2 ^ M / q * q ≤ 2 ^ M := Nat.div_mul_le_self _ _
    have h2 : q * (p * B) < q * 2 ^ M := by
      simp only [B]
      have h3 : (q - p) * 2 ^ M > p * q := by
        have : 0 < q - p := by omega
        calc p * q < 2 ^ M := hM
          _ ≤ (q - p) * 2 ^ M := Nat.le_mul_of_pos_left _ this
      have h4 : q * 2 ^ M = (q - p) * 2 ^ M + p * 2 ^ M := by
        rw [← add_mul, Nat.sub_add_cancel hpq.le]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h2
  set u := Nat.log 2 (q * B)
  have hqB0 : q * B ≠ 0 := by omega
  have hu1 : 2 ^ u ≤ q * B := Nat.pow_log_le_self 2 hqB0
  have hu2 : q * B < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hMu : M ≤ u := Nat.le_log_of_pow_le (by norm_num) hqB.le
  have hpBu : p * B < 2 ^ u := lt_of_lt_of_le hpB (Nat.pow_le_pow_right two_pos hMu)
  have hqq : q < 2 ^ q := Nat.lt_two_pow_self
  refine ⟨u, B, u + q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_add, mul_comm (2 ^ u)]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · rw [pow_add, mul_comm (2 ^ u)]; exact Nat.mul_lt_mul_of_pos_right hqq (by positivity)
  · exact lt_of_lt_of_le hpBu (Nat.pow_le_pow_right two_pos (by omega))
  · exact lt_of_lt_of_le hu2 (Nat.pow_le_pow_right two_pos (by omega))
  · rw [andCount, card_eq_zero, filter_eq_empty_iff]
    intro i _
    rw [Nat.testBit_mul_two_pow]
    by_cases hi : u ≤ i
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hpBu (Nat.pow_le_pow_right two_pos hi))]
      simp
    · simp [hi]
  · rw [andCount, card_eq_one]
    refine ⟨u, ?_⟩
    ext i
    simp only [mem_filter, mem_range, mem_singleton, Nat.testBit_mul_two_pow]
    constructor
    · rintro ⟨_, h⟩
      by_contra hne
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hui, _⟩, hb⟩ := h
      have : u + 1 ≤ i := by omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu2 (Nat.pow_le_pow_right two_pos this))] at hb
      exact absurd hb (by simp)
    · rintro rfl
      refine ⟨by omega, ?_⟩
      simp [hqodd, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hu1 hu2]

end IPMult
