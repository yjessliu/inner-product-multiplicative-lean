/-
  Involution.lean — Lemma 3.1 of PROOF_IP in the language of finite sets of bit positions.
  A point is a set S ⊆ U (the 1-bits). Site i has zone Z i and nonempty pattern P i ⊆ Z i;
  it is *open* for S if S ∩ Z i ∈ {∅, P i}. If inserting P i into an empty zone flips the sign of Ψ,
  then the open points cancel (sign-reversing involution), and the closed points are few.
-/
import Mathlib

open Finset

namespace IPMult

/-- site `i` is open for `S`. -/
abbrev IsOpenSite (Z P : ℕ → Finset ℕ) (i : ℕ) (S : Finset ℕ) : Prop :=
  S ∩ Z i = ∅ ∨ S ∩ Z i = P i

/-- the closed points: no site `i < K` is open. -/
def closedSet (U : Finset ℕ) (Z P : ℕ → Finset ℕ) (K : ℕ) : Finset (Finset ℕ) :=
  U.powerset.filter (fun S => ∀ i < K, ¬ IsOpenSite Z P i S)

lemma inter_symmDiff_eq (S T Z : Finset ℕ) :
    symmDiff S T ∩ Z = symmDiff (S ∩ Z) (T ∩ Z) := by
  ext x; simp only [mem_inter, mem_symmDiff]; tauto

lemma sd_empty (A : Finset ℕ) : symmDiff A ∅ = A := by ext; simp [mem_symmDiff]
lemma empty_sd (A : Finset ℕ) : symmDiff ∅ A = A := by ext; simp [mem_symmDiff]

section involution

variable (U : Finset ℕ) (Z P : ℕ → Finset ℕ) (K : ℕ)

/-- the set of open sites of `S`. -/
def openSites (S : Finset ℕ) : Finset ℕ := (range K).filter (fun i => IsOpenSite Z P i S)

/-- the first open site (0 if none). -/
noncomputable def firstOpen (S : Finset ℕ) : ℕ :=
  if h : (openSites Z P K S).Nonempty then (openSites Z P K S).min' h else 0

variable {U Z P K}

lemma openSites_toggle (hdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (Z i) (Z j))
    (hPZ : ∀ i < K, P i ⊆ Z i) {S : Finset ℕ} {i : ℕ} (hi : i ∈ openSites Z P K S) :
    openSites Z P K (symmDiff S (P i)) = openSites Z P K S := by
  have hiK : i < K := by simp [openSites] at hi; exact hi.1
  have hio : IsOpenSite Z P i S := by simp [openSites] at hi; exact hi.2
  ext j
  simp only [openSites, mem_filter, mem_range]
  constructor <;> rintro ⟨hj, hjo⟩ <;> refine ⟨hj, ?_⟩
  · by_cases hij : i = j
    · subst hij; exact hio
    · have hPj : P i ∩ Z j = ∅ :=
        disjoint_iff_inter_eq_empty.mp ((hdisj i hiK j hj hij).mono_left (hPZ i hiK))
      rw [IsOpenSite, inter_symmDiff_eq, hPj, sd_empty] at hjo
      exact hjo
  · by_cases hij : i = j
    · subst hij
      rw [IsOpenSite, inter_symmDiff_eq, inter_eq_left.mpr (hPZ i hiK)]
      rcases hio with h | h
      · right; rw [h, empty_sd]
      · left; rw [h, symmDiff_self]; rfl
    · have hPj : P i ∩ Z j = ∅ :=
        disjoint_iff_inter_eq_empty.mp ((hdisj i hiK j hj hij).mono_left (hPZ i hiK))
      rw [IsOpenSite, inter_symmDiff_eq, hPj, sd_empty]
      exact hjo

/-- **Involution lemma.** The sum of Ψ over all `S ⊆ U` equals its sum over the closed points. -/
theorem sum_eq_sum_closed (hZU : ∀ i < K, Z i ⊆ U)
    (hdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (Z i) (Z j))
    (hPZ : ∀ i < K, P i ⊆ Z i) (hPne : ∀ i < K, (P i).Nonempty)
    (Ψ : Finset ℕ → ℂ) (hΨ : ∀ i < K, ∀ S ⊆ U, S ∩ Z i = ∅ → Ψ (S ∪ P i) = - Ψ S) :
    ∑ S ∈ U.powerset, Ψ S = ∑ S ∈ closedSet U Z P K, Ψ S := by
  rw [closedSet, ← sum_filter_add_sum_filter_not U.powerset (fun S => ∀ i < K, ¬ IsOpenSite Z P i S)]
  rw [add_eq_left]
  set s := U.powerset.filter (fun S => ¬ ∀ i < K, ¬ IsOpenSite Z P i S)
  have hne : ∀ S ∈ s, (openSites Z P K S).Nonempty := by
    intro S hS
    simp only [s, mem_filter, not_forall, not_not] at hS
    obtain ⟨_, i, hi, ho⟩ := hS
    exact ⟨i, by simp [openSites, hi, ho]⟩
  have hfirst : ∀ S ∈ s, firstOpen Z P K S ∈ openSites Z P K S := by
    intro S hS
    rw [firstOpen, dif_pos (hne S hS)]
    exact min'_mem _ _
  have hfK : ∀ S ∈ s, firstOpen Z P K S < K := by
    intro S hS; have := hfirst S hS; simp [openSites] at this; exact this.1
  have hsame : ∀ S ∈ s, firstOpen Z P K (symmDiff S (P (firstOpen Z P K S))) = firstOpen Z P K S := by
    intro S hS
    have := openSites_toggle hdisj hPZ (hfirst S hS)
    conv_lhs => rw [firstOpen, this]
    rfl
  have hsub : ∀ S ∈ s, S ⊆ U := by
    intro S hS; simp only [s, mem_filter, mem_powerset] at hS; exact hS.1
  have hmem : ∀ S ∈ s, symmDiff S (P (firstOpen Z P K S)) ∈ s := by
    intro S hS
    have hi := hfirst S hS
    have hiK := hfK S hS
    simp only [s, mem_filter, mem_powerset, not_forall, not_not]
    refine ⟨?_, firstOpen Z P K S, hiK, ?_⟩
    · intro x hx
      rw [mem_symmDiff] at hx
      rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact hsub S hS hx
      · exact hZU _ hiK (hPZ _ hiK hx)
    · have := openSites_toggle hdisj hPZ hi
      have h2 : firstOpen Z P K S ∈ openSites Z P K (symmDiff S (P (firstOpen Z P K S))) := by
        rw [this]; exact hi
      simp [openSites] at h2; exact h2.2
  refine sum_involution (fun S _ => symmDiff S (P (firstOpen Z P K S))) ?_ ?_ hmem ?_
  · -- signs cancel
    intro S hS
    set i := firstOpen Z P K S
    have hiK := hfK S hS
    have hio : IsOpenSite Z P i S := by
      have := hfirst S hS; simp [openSites] at this; exact this.2
    rcases hio with h | h
    · have hd : Disjoint S (P i) := by
        rw [disjoint_iff_inter_eq_empty]
        apply eq_empty_of_forall_notMem
        intro x hx
        rw [mem_inter] at hx
        have : x ∈ S ∩ Z i := mem_inter.mpr ⟨hx.1, hPZ i hiK hx.2⟩
        rw [h] at this; simp at this
      show Ψ S + Ψ (symmDiff S (P i)) = 0
      rw [hd.symmDiff_eq_sup, sup_eq_union, hΨ i hiK S (hsub S hS) h]; ring
    · set T := symmDiff S (P i)
      have hPS : P i ⊆ S := fun x hx => by
        have : x ∈ S ∩ Z i := by rw [h]; exact hx
        exact (mem_inter.mp this).1
      have hT : T ∩ Z i = ∅ := by
        rw [inter_symmDiff_eq, h, inter_eq_left.mpr (hPZ i hiK), symmDiff_self]; rfl
      have hTU : T ⊆ U := hsub _ (hmem S hS)
      have hTS : T ∪ P i = S := by
        ext x; simp only [T, mem_union, mem_symmDiff]
        have := @hPS x
        tauto
      show Ψ S + Ψ T = 0
      have := hΨ i hiK T hTU hT
      rw [hTS] at this
      rw [this]; ring
  · -- no fixed points
    intro S hS _ heq
    set i := firstOpen Z P K S
    have hiK := hfK S hS
    obtain ⟨x, hx⟩ := hPne i hiK
    have : x ∈ symmDiff S (P i) ↔ x ∈ S := by rw [heq]
    rw [mem_symmDiff] at this
    tauto
  · -- involutive
    intro S hS
    show symmDiff (symmDiff S (P (firstOpen Z P K S)))
      (P (firstOpen Z P K (symmDiff S (P (firstOpen Z P K S))))) = S
    rw [hsame S hS, symmDiff_symmDiff_cancel_right]

end involution

/-! ### Counting the closed points -/

lemma mem_closedSet {U : Finset ℕ} {Z P : ℕ → Finset ℕ} {K : ℕ} {S : Finset ℕ} :
    S ∈ closedSet U Z P K ↔ S ⊆ U ∧ ∀ i < K, ¬ IsOpenSite Z P i S := by
  simp [closedSet]

theorem card_closed_succ (U : Finset ℕ) (Z P : ℕ → Finset ℕ) (K : ℕ)
    (hZU : ∀ i < K + 1, Z i ⊆ U)
    (hdisj : ∀ i < K + 1, ∀ j < K + 1, i ≠ j → Disjoint (Z i) (Z j))
    (hPZ : ∀ i < K + 1, P i ⊆ Z i) (hPne : ∀ i < K + 1, (P i).Nonempty) :
    (closedSet U Z P (K + 1)).card * 2 ^ (Z K).card
      = (closedSet U Z P K).card * (2 ^ (Z K).card - 2) := by
  set Zk := Z K
  set V := U \ Zk
  set c := (closedSet V Z P K).card
  have hdK : ∀ i < K, ∀ x, x ∈ Z i → x ∉ Zk := by
    intro i hi x hx hxk
    exact disjoint_left.mp (hdisj i (by omega) K (by omega) (by omega)) hx hxk
  -- every fiber has `c` elements
  have hfib : ∀ T ⊆ Zk, ((closedSet U Z P K).filter (fun S => S ∩ Zk = T)).card = c := by
    intro T hT
    refine card_nbij' (fun S => S \ Zk) (fun S' => S' ∪ T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_closedSet] at hS ⊢
      obtain ⟨⟨hSU, hcl⟩, _⟩ := hS
      refine ⟨fun x hx => ?_, fun i hi => ?_⟩
      · rw [mem_sdiff] at hx ⊢; exact ⟨hSU hx.1, hx.2⟩
      · have e : (S \ Zk) ∩ Z i = S ∩ Z i := by
          ext x; simp only [mem_inter, mem_sdiff]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hdK i hi x h2⟩, h2⟩
        simp only [IsOpenSite, e]; exact hcl i hi
    · intro S' hS'
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_closedSet] at hS' ⊢
      obtain ⟨hS'V, hcl⟩ := hS'
      refine ⟨⟨fun x hx => ?_, fun i hi => ?_⟩, ?_⟩
      · rw [mem_union] at hx
        rcases hx with hx | hx
        · exact (mem_sdiff.mp (hS'V hx)).1
        · exact hZU K (by omega) (hT hx)
      · have e : (S' ∪ T) ∩ Z i = S' ∩ Z i := by
          ext x; simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact ⟨h1, h2⟩
            · exact absurd (hT h1) (hdK i hi x h2)
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
        simp only [IsOpenSite, e]; exact hcl i hi
      · ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h2 (mem_sdiff.mp (hS'V h1)).2
          · exact h1
        · intro h1; exact ⟨Or.inr h1, hT h1⟩
    · intro S hS
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe] at hS
      obtain ⟨_, hST⟩ := hS
      ext x; simp only [mem_union, mem_sdiff]
      constructor
      · rintro (⟨h1, _⟩ | h1)
        · exact h1
        · have : x ∈ S ∩ Zk := by rw [hST]; exact h1
          exact (mem_inter.mp this).1
      · intro h1
        by_cases h2 : x ∈ Zk
        · right; rw [← hST]; exact mem_inter.mpr ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
    · intro S' hS'
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_closedSet] at hS'
      ext x; simp only [mem_union, mem_sdiff]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd (hT h1) h2
      · intro h1; exact ⟨Or.inl h1, (mem_sdiff.mp (hS'.1 h1)).2⟩
  -- total count
  have hK : (closedSet U Z P K).card = 2 ^ Zk.card * c := by
    rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ Zk) (t := Zk.powerset)
      (fun S _ => mem_powerset.mpr inter_subset_right)]
    rw [sum_congr rfl (fun T hT => hfib T (mem_powerset.mp hT)), sum_const, card_powerset,
      smul_eq_mul]
  have hPk : P K ∈ Zk.powerset := mem_powerset.mpr (hPZ K (by omega))
  have hPk0 : P K ≠ ∅ := (hPne K (by omega)).ne_empty
  set t := Zk.powerset \ {∅, P K}
  have ht : t.card = 2 ^ Zk.card - 2 := by
    rw [card_sdiff_of_subset, card_powerset, card_pair (Ne.symm hPk0)]
    intro T hT
    simp only [mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact empty_mem_powerset _
    · exact hPk
  have hK1 : (closedSet U Z P (K + 1)).card = t.card * c := by
    rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ Zk) (t := t)]
    · rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun T hT => ?_
      have hTZ : T ⊆ Zk := mem_powerset.mp (mem_sdiff.mp hT).1
      rw [← hfib T hTZ]
      congr 1
      ext S
      simp only [mem_filter, mem_closedSet]
      have hT2 : T ≠ ∅ ∧ T ≠ P K := by
        have := (mem_sdiff.mp hT).2
        simp only [mem_insert, mem_singleton, not_or] at this
        exact this
      constructor
      · rintro ⟨⟨hSU, hcl⟩, hST⟩
        exact ⟨⟨hSU, fun i hi => hcl i (by omega)⟩, hST⟩
      · rintro ⟨⟨hSU, hcl⟩, hST⟩
        refine ⟨⟨hSU, fun i hi => ?_⟩, hST⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hcl i hi
        · simp only [IsOpenSite]
          change ¬ (S ∩ Zk = ∅ ∨ S ∩ Zk = P i)
          rw [hST]; tauto
    · intro S hS
      rw [mem_coe, mem_closedSet] at hS
      rw [mem_coe]
      refine mem_sdiff.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
      have := hS.2 K (by omega)
      simp only [IsOpenSite, not_or] at this
      simp only [mem_insert, mem_singleton, not_or]
      exact this
  rw [hK1, hK, ht]
  ring

theorem card_closed_le (U : Finset ℕ) (Z P : ℕ → Finset ℕ) (L : ℕ) :
    ∀ K : ℕ, (∀ i < K, Z i ⊆ U) → (∀ i < K, ∀ j < K, i ≠ j → Disjoint (Z i) (Z j)) →
      (∀ i < K, P i ⊆ Z i) → (∀ i < K, (P i).Nonempty) → (∀ i < K, (Z i).card ≤ L) →
      ((closedSet U Z P K).card : ℝ) ≤ 2 ^ U.card * (1 - 2 / 2 ^ L) ^ K := by
  intro K
  induction K with
  | zero =>
    intros
    simp [closedSet]
  | succ K ih =>
    intro hZU hdisj hPZ hPne hL
    have ih' := ih (fun i hi => hZU i (by omega))
      (fun i hi j hj => hdisj i (by omega) j (by omega))
      (fun i hi => hPZ i (by omega)) (fun i hi => hPne i (by omega)) (fun i hi => hL i (by omega))
    have hrec := card_closed_succ U Z P K hZU hdisj hPZ hPne
    set z := (Z K).card
    have hz1 : 1 ≤ z := by
      obtain ⟨x, hx⟩ := hPne K (by omega)
      exact card_pos.mpr ⟨x, hPZ K (by omega) hx⟩
    have hzL : z ≤ L := hL K (by omega)
    have h2z : 2 ≤ 2 ^ z := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz1
    have hrecR : ((closedSet U Z P (K + 1)).card : ℝ) * 2 ^ z
        = ((closedSet U Z P K).card : ℝ) * (2 ^ z - 2) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hrec
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
      rw [this, Nat.cast_sub h2z]; simp
    have hpz : (0 : ℝ) < 2 ^ z := by positivity
    have hpL : (2 : ℝ) ^ z ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hzL
    have hρ : (1 : ℝ) - 2 / 2 ^ z ≤ 1 - 2 / 2 ^ L := by
      have : (2 : ℝ) / 2 ^ L ≤ 2 / 2 ^ z := div_le_div_of_nonneg_left (by norm_num) hpz hpL
      linarith
    have hρ0 : (0 : ℝ) ≤ 1 - 2 / 2 ^ z := by
      have : (2 : ℝ) ≤ 2 ^ z := by exact_mod_cast h2z
      rw [sub_nonneg, div_le_one hpz]; exact this
    have hcard : ((closedSet U Z P (K + 1)).card : ℝ)
        = ((closedSet U Z P K).card : ℝ) * (1 - 2 / 2 ^ z) := by
      field_simp
      linarith [hrecR]
    rw [hcard, pow_succ, ← mul_assoc]
    have hc0 : (0 : ℝ) ≤ (closedSet U Z P K).card := Nat.cast_nonneg _
    calc ((closedSet U Z P K).card : ℝ) * (1 - 2 / 2 ^ z)
        ≤ (2 ^ U.card * (1 - 2 / 2 ^ L) ^ K) * (1 - 2 / 2 ^ z) :=
          mul_le_mul_of_nonneg_right ih' hρ0
      _ ≤ (2 ^ U.card * (1 - 2 / 2 ^ L) ^ K) * (1 - 2 / 2 ^ L) :=
          mul_le_mul_of_nonneg_left hρ (le_trans hc0 ih')

end IPMult
