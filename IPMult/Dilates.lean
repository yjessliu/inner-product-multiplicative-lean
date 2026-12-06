/-
  Dilates.lean — (S2) Proposition 3.3 of PROOF_IP: for fixed primes p ≠ q,
    Σ_{m ≤ M} IP_k(pm) IP_k(qm) = o(2^{2k})   uniformly in M ≤ 2^{2k}.
-/
import Mathlib
import IPMult.Statement
import IPMult.Bits
import IPMult.Involution

open Filter ComplexConjugate

open Finset

namespace IPMult

/-! ### Bridge: integers below `2^R` ↔ subsets of `range R` -/

/-- the integer whose 1-bits are `S`. -/
def val (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i

lemma testBit_val (S : Finset ℕ) (b : ℕ) : (val S).testBit b = decide (b ∈ S) := by
  have h := Finset.toFinset_bitIndices_sum_two_pow S
  have : b ∈ S ↔ (val S).testBit b := by
    rw [← Nat.mem_bitIndices, val]
    conv_lhs => rw [← h]
    exact List.mem_toFinset
  by_cases hb : b ∈ S
  · simp [hb, this.mp hb]
  · simp only [hb, decide_false]
    exact Bool.eq_false_iff.mpr (fun h' => hb (this.mpr h'))

lemma val_lt {S : Finset ℕ} {R : ℕ} (hS : S ⊆ range R) : val S < 2 ^ R :=
  Nat.geomSum_lt (le_refl 2) (fun k hk => mem_range.mp (hS hk))

lemma val_union {S T : Finset ℕ} (h : Disjoint S T) : val (S ∪ T) = val S + val T := by
  simp [val, sum_union h]

lemma sum_range_pow_eq_sum_powerset (R : ℕ) (h : ℕ → ℂ) :
    ∑ x ∈ range (2 ^ R), h x = ∑ S ∈ (range R).powerset, h (val S) := by
  symm
  refine sum_nbij' (fun S => val S) (fun x => x.bitIndices.toFinset) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_powerset] at hS
    rw [mem_range]
    exact val_lt hS
  · intro x hx
    rw [mem_range] at hx
    rw [mem_powerset]
    intro b hb
    rw [List.mem_toFinset, Nat.mem_bitIndices] at hb
    rw [mem_range]
    by_contra hbR
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (by omega)))] at hb
    exact absurd hb (by simp)
  · intro S _; exact Finset.toFinset_bitIndices_sum_two_pow S
  · intro x _; exact Finset.sum_toFinset_bitIndices_two_pow x
  · intro S _; rfl

/-! ### Geometry of the sites -/

/-- zone of site `i`: `[iD, iD + D) ∪ [k + iD, k + iD + D)`. -/
def zone (k D i : ℕ) : Finset ℕ := Ico (i * D) (i * D + D) ∪ Ico (k + i * D) (k + i * D + D)

/-- the toggle pattern of site `i` (as a number). -/
def patt (k D ℓ u B i : ℕ) : ℕ := 2 ^ (i * D + ℓ + u) + B * 2 ^ (i * D + ℓ + k)

/-- the toggle pattern of site `i` (as a set of bit positions). -/
def pattSet (k D ℓ u B i : ℕ) : Finset ℕ := (patt k D ℓ u B i).bitIndices.toFinset

lemma val_pattSet (k D ℓ u B i : ℕ) : val (pattSet k D ℓ u B i) = patt k D ℓ u B i :=
  Finset.sum_toFinset_bitIndices_two_pow _

lemma mem_pattSet {k D ℓ u B i b : ℕ} :
    b ∈ pattSet k D ℓ u B i ↔ (patt k D ℓ u B i).testBit b := by
  rw [pattSet, List.mem_toFinset, Nat.mem_bitIndices]

lemma pattSet_subset_zone {k D ℓ u B w i : ℕ} (hD : D = ℓ + w) (hu : 2 ^ u < 2 ^ w)
    (hB : B < 2 ^ w) (hk : i * D + D ≤ k) :
    pattSet k D ℓ u B i ⊆ zone k D i := by
  intro b hb
  rw [mem_pattSet] at hb
  -- patt = 2^(iD+ℓ) * (2^u + 2^k * B)
  have hlt : u < w := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hu
  have e : patt k D ℓ u B i = 2 ^ (i * D + ℓ) * (2 ^ k * B + 2 ^ u) := by
    simp only [patt]; ring_nf
  rw [e, Nat.testBit_two_pow_mul] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hu' : 2 ^ u < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [Nat.testBit_two_pow_mul_add _ hu'] at hb2
  simp only [zone, mem_union, mem_Ico]
  split_ifs at hb2 with h
  · rw [Nat.testBit_two_pow] at hb2
    simp only [decide_eq_true_eq] at hb2
    left; constructor <;> omega
  · right
    have : b - (i * D + ℓ) - k < w := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hB (Nat.pow_le_pow_right two_pos (by omega)))]
        at hb2
      exact absurd hb2 (by simp)
    constructor <;> omega

lemma pattSet_nonempty (k D ℓ u B i : ℕ) : (pattSet k D ℓ u B i).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  have := val_pattSet k D ℓ u B i
  rw [h, val, sum_empty, patt] at this
  have : 0 < 2 ^ (i * D + ℓ + u) := by positivity
  omega

lemma zone_subset {k D K i : ℕ} (hi : i < K) (hK : K * D ≤ k) :
    zone k D i ⊆ range (k + K * D) := by
  intro b hb
  simp only [zone, mem_union, mem_Ico] at hb
  rw [mem_range]
  have : i * D + D ≤ K * D := by
    calc i * D + D = (i + 1) * D := by ring
      _ ≤ K * D := Nat.mul_le_mul_right _ hi
  omega

lemma zone_disjoint {k D K i j : ℕ} (hi : i < K) (hj : j < K) (hK : K * D ≤ k) (hij : i ≠ j) :
    Disjoint (zone k D i) (zone k D j) := by
  rw [disjoint_left]
  intro b hb hb'
  simp only [zone, mem_union, mem_Ico] at hb hb'
  have hiK : i * D + D ≤ K * D := by
    calc i * D + D = (i + 1) * D := by ring
      _ ≤ K * D := Nat.mul_le_mul_right _ hi
  have hjK : j * D + D ≤ K * D := by
    calc j * D + D = (j + 1) * D := by ring
      _ ≤ K * D := Nat.mul_le_mul_right _ hj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : i * D + D ≤ j * D := by
      calc i * D + D = (i + 1) * D := by ring
        _ ≤ j * D := Nat.mul_le_mul_right _ h
    omega
  · have : j * D + D ≤ i * D := by
      calc j * D + D = (j + 1) * D := by ring
        _ ≤ i * D := Nat.mul_le_mul_right _ h
    omega

lemma zone_card_le (k D i : ℕ) : (zone k D i).card ≤ 2 * D := by
  calc (zone k D i).card ≤ (Ico (i * D) (i * D + D)).card + (Ico (k + i * D) (k + i * D + D)).card :=
        card_union_le _ _
    _ = 2 * D := by simp; ring

/-! ### The toggle flips the sign of Φ(m) = IP(pm) IP(qm) -/

lemma norm_IP (k m : ℕ) : ‖(IP k m : ℂ)‖ = 1 := by
  simp [IP]

/-- `Φ(m) = IP_k(pm) IP_k(qm)`. -/
noncomputable def Phi (k p q m : ℕ) : ℂ := (IP k (p * m) : ℂ) * (IP k (q * m) : ℂ)

lemma norm_Phi (k p q m : ℕ) : ‖Phi k p q m‖ ≤ 1 := by
  rw [Phi, norm_mul, norm_IP, norm_IP]; norm_num

lemma zeroOn_block {k D i t R : ℕ} {S : Finset ℕ} (hSR : S ⊆ range R)
    (hZR : zone k D i ⊆ range R) (hS : S ∩ zone k D i = ∅) :
    ZeroOn (t * 2 ^ R + val S) (i * D) D ∧ ZeroOn (t * 2 ^ R + val S) (k + i * D) D := by
  have hbit : ∀ b ∈ zone k D i, (t * 2 ^ R + val S).testBit b = false := by
    intro b hb
    have hbR : b < R := mem_range.mp (hZR hb)
    rw [mul_comm, Nat.testBit_two_pow_mul_add _ (val_lt hSR), if_pos hbR, testBit_val]
    simp only [decide_eq_false_iff_not]
    intro hbS
    have : b ∈ S ∩ zone k D i := mem_inter.mpr ⟨hbS, hb⟩
    rw [hS] at this; simp at this
  constructor
  · intro b h1 h2; exact hbit b (by simp only [zone, mem_union, mem_Ico]; left; omega)
  · intro b h1 h2; exact hbit b (by simp only [zone, mem_union, mem_Ico]; right; omega)

lemma IP_toggle {k D ℓ u B w i r m : ℕ} (hD : D = ℓ + w) (hk : i * D + D ≤ k)
    (hr : r < 2 ^ ℓ) (hc : r * 2 ^ u < 2 ^ w) (hd : r * B < 2 ^ w)
    (hm1 : ZeroOn m (i * D) D) (hm2 : ZeroOn m (k + i * D) D) :
    IP k (r * (m + patt k D ℓ u B i)) = IP k (r * m) * (-1) ^ andCount (r * 2 ^ u) (r * B) w := by
  have e1 : i * D + ℓ - ℓ = i * D := by omega
  have e2 : i * D + ℓ + k - ℓ = k + i * D := by omega
  have z1 : ZeroOn (r * m) (i * D + ℓ) w :=
    zeroOn_mul (by rw [e1, ← hD]; exact hm1) (by omega) hr
  have z2 : ZeroOn (r * m) (i * D + ℓ + k) w :=
    zeroOn_mul (by rw [e2, ← hD]; exact hm2) (by omega) hr
  have hsum : r * (m + patt k D ℓ u B i)
      = r * m + r * 2 ^ u * 2 ^ (i * D + ℓ) + r * B * 2 ^ (i * D + ℓ + k) := by
    simp only [patt, pow_add]; ring
  rw [hsum]
  exact IP_insert (by omega) z1 z2 hc hd

/-- data for a pair of primes `p < q`: the witness and derived sizes. -/
structure PairData (p q : ℕ) where
  u : ℕ
  B : ℕ
  w : ℕ
  hpu : p * 2 ^ u < 2 ^ w
  hqu : q * 2 ^ u < 2 ^ w
  hpB : p * B < 2 ^ w
  hqB : q * B < 2 ^ w
  hcp : andCount (p * 2 ^ u) (p * B) w = 0
  hcq : andCount (q * 2 ^ u) (q * B) w = 1

lemma PairData.hu {p q : ℕ} (d : PairData p q) (hq : 1 ≤ q) : 2 ^ d.u < 2 ^ d.w :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hq) d.hqu

lemma PairData.hB {p q : ℕ} (d : PairData p q) (hq : 1 ≤ q) : d.B < 2 ^ d.w :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hq) d.hqB

noncomputable def pairData {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : PairData p q :=
  let h := witness hp hq hpq
  { u := h.choose, B := h.choose_spec.choose, w := h.choose_spec.choose_spec.choose
    hpu := h.choose_spec.choose_spec.choose_spec.1
    hqu := h.choose_spec.choose_spec.choose_spec.2.1
    hpB := h.choose_spec.choose_spec.choose_spec.2.2.1
    hqB := h.choose_spec.choose_spec.choose_spec.2.2.2.1
    hcp := h.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    hcq := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2 }

/-- the toggle at site `i` flips the sign of `Φ`. -/
lemma Phi_toggle {p q : ℕ} (hpq : p < q) (d : PairData p q) {k K t i : ℕ}
    (hK : K * (q + d.w) ≤ k) (hi : i < K) {S : Finset ℕ}
    (hSR : S ⊆ range (k + K * (q + d.w)))
    (hS : S ∩ zone k (q + d.w) i = ∅) :
    Phi k p q (t * 2 ^ (k + K * (q + d.w)) + val (S ∪ pattSet k (q + d.w) q d.u d.B i))
      = - Phi k p q (t * 2 ^ (k + K * (q + d.w)) + val S) := by
  set D := q + d.w
  set R := k + K * D
  have hq1 : 1 ≤ q := by omega
  have hiD : i * D + D ≤ K * D := by
    calc i * D + D = (i + 1) * D := by ring
      _ ≤ K * D := Nat.mul_le_mul_right _ hi
  have hk : i * D + D ≤ k := le_trans hiD hK
  have hZR : zone k D i ⊆ range R := zone_subset hi hK
  have hPZ : pattSet k D q d.u d.B i ⊆ zone k D i :=
    pattSet_subset_zone rfl (d.hu hq1) (d.hB hq1) hk
  have hdisj : Disjoint S (pattSet k D q d.u d.B i) := by
    rw [disjoint_iff_inter_eq_empty]
    apply eq_empty_of_forall_notMem
    intro x hx
    rw [mem_inter] at hx
    have : x ∈ S ∩ zone k D i := mem_inter.mpr ⟨hx.1, hPZ hx.2⟩
    rw [hS] at this; simp at this
  rw [val_union hdisj, val_pattSet, ← add_assoc]
  obtain ⟨hm1, hm2⟩ := zeroOn_block (t := t) hSR hZR hS
  have hqℓ : q < 2 ^ q := Nat.lt_two_pow_self
  have hpℓ : p < 2 ^ q := lt_trans hpq hqℓ
  simp only [Phi]
  rw [IP_toggle rfl hk hpℓ d.hpu d.hpB hm1 hm2, IP_toggle rfl hk hqℓ d.hqu d.hqB hm1 hm2,
    d.hcp, d.hcq]
  push_cast; ring

/-- **Block bound.** -/
lemma block_bound {p q : ℕ} (hpq : p < q) (d : PairData p q) {k K : ℕ}
    (hK : K * (q + d.w) ≤ k) (t : ℕ) :
    ‖∑ x ∈ range (2 ^ (k + K * (q + d.w))), Phi k p q (t * 2 ^ (k + K * (q + d.w)) + x)‖
      ≤ 2 ^ (k + K * (q + d.w)) * (1 - 2 / 2 ^ (2 * (q + d.w))) ^ K := by
  set D := q + d.w
  set R := k + K * D
  have hq1 : 1 ≤ q := by omega
  rw [sum_range_pow_eq_sum_powerset]
  have hiK : ∀ i < K, i * D + D ≤ k := fun i hi => by
    have : i * D + D ≤ K * D := by
      calc i * D + D = (i + 1) * D := by ring
        _ ≤ K * D := Nat.mul_le_mul_right _ hi
    omega
  have hZU : ∀ i < K, zone k D i ⊆ range R := fun i hi => zone_subset hi hK
  have hdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (zone k D i) (zone k D j) :=
    fun i hi j hj hij => zone_disjoint hi hj hK hij
  have hPZ : ∀ i < K, pattSet k D q d.u d.B i ⊆ zone k D i :=
    fun i hi => pattSet_subset_zone rfl (d.hu hq1) (d.hB hq1) (hiK i hi)
  have hPne : ∀ i < K, (pattSet k D q d.u d.B i).Nonempty := fun i _ => pattSet_nonempty _ _ _ _ _ _
  rw [sum_eq_sum_closed hZU hdisj hPZ hPne (fun S => Phi k p q (t * 2 ^ R + val S))
    (fun i hi S hS hSZ => Phi_toggle hpq d hK hi (mem_powerset.mp (mem_powerset.mpr hS)) hSZ)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun S _ => norm_Phi k p q _)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  have := card_closed_le (range R) (zone k D) (pattSet k D q d.u d.B) (2 * D) K hZU hdisj hPZ hPne
    (fun i _ => zone_card_le k D i)
  simpa using this

/-! ### From blocks to initial segments -/

lemma sum_range_blocks (f : ℕ → ℂ) (R : ℕ) : ∀ T : ℕ,
    ∑ x ∈ range (2 ^ R * T), f x = ∑ t ∈ range T, ∑ x ∈ range (2 ^ R), f (t * 2 ^ R + x) := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm]

lemma sum_range_succ_eq_Icc (f : ℕ → ℂ) : ∀ M : ℕ,
    ∑ m ∈ range (M + 1), f m = f 0 + ∑ m ∈ Icc 1 M, f m := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]
    ring

lemma sum_Icc_bound (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) (R : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hblock : ∀ t, ‖∑ x ∈ range (2 ^ R), f (t * 2 ^ R + x)‖ ≤ 2 ^ R * β) (M : ℕ) :
    ‖∑ m ∈ Icc 1 M, f m‖ ≤ 1 + 2 ^ R + (M + 1) * β := by
  have h1 : ∑ m ∈ Icc 1 M, f m = ∑ m ∈ range (M + 1), f m - f 0 := by
    rw [sum_range_succ_eq_Icc]; ring
  set T := (M + 1) / 2 ^ R
  set r := (M + 1) % 2 ^ R
  have hM : M + 1 = 2 ^ R * T + r := (Nat.div_add_mod _ _).symm
  have hr : r < 2 ^ R := Nat.mod_lt _ (by positivity)
  have hTR : ((2 ^ R * T : ℕ) : ℝ) ≤ M + 1 := by
    have : 2 ^ R * T ≤ M + 1 := by omega
    exact_mod_cast this
  rw [h1, hM, sum_range_add, sum_range_blocks]
  have hA : ‖∑ t ∈ range T, ∑ x ∈ range (2 ^ R), f (t * 2 ^ R + x)‖ ≤ T * (2 ^ R * β) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun t _ => hblock t).trans ?_
    simp
  have hB : ‖∑ x ∈ range r, f (2 ^ R * T + x)‖ ≤ 2 ^ R := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun x _ => hf _).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast hr.le
  have h0 := hf 0
  calc ‖∑ t ∈ range T, ∑ x ∈ range (2 ^ R), f (t * 2 ^ R + x)
        + ∑ x ∈ range r, f (2 ^ R * T + x) - f 0‖
      ≤ ‖∑ t ∈ range T, ∑ x ∈ range (2 ^ R), f (t * 2 ^ R + x)‖
        + ‖∑ x ∈ range r, f (2 ^ R * T + x)‖ + ‖f 0‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ T * (2 ^ R * β) + 2 ^ R + 1 := by linarith
    _ ≤ 1 + 2 ^ R + (M + 1) * β := by
        have : (T : ℝ) * (2 ^ R * β) = ((2 ^ R * T : ℕ) : ℝ) * β := by push_cast; ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_right hTR hβ]

/-! ### (S2) Dilates decorrelate -/

theorem dilates_small_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ M ≤ 2 ^ (2 * k), ‖∑ m ∈ Icc 1 M, Phi k p q m‖ ≤ δ * 2 ^ (2 * k) := by
  set d := pairData hp hq hpq
  set D := q + d.w
  have hD : 1 ≤ D := by have := hq.two_le; omega
  set ρ : ℝ := 1 - 2 / 2 ^ (2 * D)
  have h2D : (2 : ℝ) ≤ 2 ^ (2 * D) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * D) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hρ0 : 0 ≤ ρ := by
    have : (2 : ℝ) / 2 ^ (2 * D) ≤ 1 := by rw [div_le_one (by positivity)]; exact h2D
    simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by
    have : (0 : ℝ) < 2 / 2 ^ (2 * D) := by positivity
    simp only [ρ]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < δ / 3)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < δ / 6) hρ1
  filter_upwards [eventually_ge_atTop (2 * N₁ + 2 * D * N₂)] with k hk M hM
  set K := k / (2 * D)
  have hK2 : K * (2 * D) ≤ k := Nat.div_mul_le_self _ _
  have hK : K * D ≤ k := by nlinarith
  have hKN : N₂ ≤ K := by
    rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  set R := k + K * D
  have hbound := sum_Icc_bound (Phi k p q) (norm_Phi k p q) R (ρ ^ K) (pow_nonneg hρ0 _)
    (fun t => block_bound hpq d hK t) M
  have hpow : (0 : ℝ) < 2 ^ (2 * k) := by positivity
  -- (a) the constant 1
  have ha : (1 : ℝ) ≤ δ / 3 * 2 ^ (2 * k) := by
    have h1 : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2) ^ N₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 : ℝ) = (1 / 2) ^ (2 * k) * 2 ^ (2 * k) := by
      rw [← mul_pow]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right (h1.trans hN₁.le) hpow.le
  -- (b) the partial block 2^R
  have hb : (2 : ℝ) ^ R ≤ δ / 3 * 2 ^ (2 * k) := by
    have hRk : R + k / 2 ≤ 2 * k := by
      have : K * D * 2 ≤ k := by nlinarith
      omega
    have h1 : (2 : ℝ) ^ R * 2 ^ (k / 2) ≤ 2 ^ (2 * k) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hRk
    have h2 : (1 / 2 : ℝ) ^ (k / 2) ≤ (1 / 2) ^ N₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ R = 2 ^ R * 2 ^ (k / 2) * (1 / 2) ^ (k / 2) := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [h3]
    calc (2 : ℝ) ^ R * 2 ^ (k / 2) * (1 / 2) ^ (k / 2) ≤ 2 ^ (2 * k) * (δ / 3) := by
          apply mul_le_mul h1 (h2.trans hN₁.le) (by positivity) hpow.le
      _ = δ / 3 * 2 ^ (2 * k) := by ring
  -- (c) the full blocks
  have hc : ((M : ℝ) + 1) * ρ ^ K ≤ δ / 3 * 2 ^ (2 * k) := by
    have hM' : (M : ℝ) + 1 ≤ 2 * 2 ^ (2 * k) := by
      have : (M : ℝ) ≤ 2 ^ (2 * k) := by exact_mod_cast hM
      have : (1 : ℝ) ≤ 2 ^ (2 * k) := one_le_pow₀ (by norm_num)
      linarith
    have hρK : ρ ^ K ≤ δ / 6 := (pow_le_pow_of_le_one hρ0 hρ1.le hKN).trans hN₂.le
    calc ((M : ℝ) + 1) * ρ ^ K ≤ (2 * 2 ^ (2 * k)) * (δ / 6) :=
          mul_le_mul hM' hρK (pow_nonneg hρ0 _) (by positivity)
      _ = δ / 3 * 2 ^ (2 * k) := by ring
  linarith

/-- **(S2)** in the form used by the KBSZ inequality. -/
theorem dilates_small {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ M ≤ 2 ^ (2 * k),
      ‖∑ m ∈ Icc 1 M, (IP k (p * m) : ℂ) * conj ((IP k (q * m) : ℂ))‖ ≤ δ * 2 ^ (2 * k) := by
  have hconj : ∀ k m, conj ((IP k m : ℂ)) = (IP k m : ℂ) := fun k m => map_intCast _ _
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · filter_upwards [dilates_small_lt hp hq h δ hδ] with k hk M hM
    simp only [hconj]
    exact hk M hM
  · filter_upwards [dilates_small_lt hq hp h δ hδ] with k hk M hM
    simp only [hconj]
    have := hk M hM
    simp only [Phi] at this
    rwa [sum_congr rfl (fun m _ => mul_comm (IP k (p * m) : ℂ) (IP k (q * m) : ℂ))]

end IPMult
