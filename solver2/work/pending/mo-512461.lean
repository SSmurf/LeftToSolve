import OMAStatements.S_mo_512461
import Mathlib

namespace OMA.Aux512461

open Polynomial OMA.S_mo_512461 Filter

lemma fam_facts {n : ℕ} {p : ℝ[X]} (hp : p ∈ family n) :
    p.natDegree = n ∧ (p.leadingCoeff = 1 ∨ p.leadingCoeff = -1) := by
  unfold family at hp
  rw [Finset.mem_image] at hp
  obtain ⟨a, -, rfl⟩ := hp
  have hc : (ofFn (n + 1) (fun i => if a i then (1 : ℝ) else -1)).coeff n
      = if a ⟨n, Nat.lt_succ_self n⟩ then 1 else -1 :=
    ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self n)
  have hc0 : (ofFn (n + 1) (fun i => if a i then (1 : ℝ) else -1)).coeff n ≠ 0 := by
    rw [hc]
    split_ifs <;> norm_num
  have hdeg : (ofFn (n + 1) (fun i => if a i then (1 : ℝ) else -1)).natDegree = n := by
    have h1 : (ofFn (n + 1) (fun i => if a i then (1 : ℝ) else -1)).natDegree < n + 1 :=
      ofFn_natDegree_lt (Nat.succ_le_succ (Nat.zero_le n))
        (fun i : Fin (n + 1) => if a i then (1 : ℝ) else -1)
    have h2 := le_natDegree_of_ne_zero hc0
    omega
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hc]
  split_ifs
  · left
    rfl
  · right
    rfl

lemma char {n : ℕ} {p : ℝ[X]} (hp : p ∈ family n) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) ↔
      (0 ≤ p.eval 0 ∧ 0 ≤ p.leadingCoeff) ∧ (badCriticalPoints p).card = 0 := by
  obtain ⟨hdeg, hlc⟩ := fam_facts hp
  constructor
  · intro h
    refine ⟨⟨h 0 le_rfl, ?_⟩, ?_⟩
    · by_contra hneg
      have hl : p.leadingCoeff = -1 := by
        rcases hlc with h1 | h1
        · rw [h1] at hneg
          norm_num at hneg
        · exact h1
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have h0 := h 0 le_rfl
        rw [← coeff_zero_eq_eval_zero] at h0
        have hlc' : p.leadingCoeff = p.coeff 0 := by rw [leadingCoeff, hdeg, hn]
        rw [hl] at hlc'
        linarith
      · have hd : 0 < p.degree := natDegree_pos_iff_degree_pos.1 (by omega)
        have ht := tendsto_atBot_of_leadingCoeff_nonpos p hd (by rw [hl]; norm_num)
        obtain ⟨x, hx1, hx2⟩ :=
          ((ht.eventually (eventually_lt_atBot 0)).and (eventually_ge_atTop 0)).exists
        linarith [h x hx2]
    · rw [Finset.card_eq_zero]
      unfold badCriticalPoints
      rw [Finset.filter_eq_empty_iff]
      rintro x - ⟨hx0, hxneg⟩
      linarith [h x hx0.le]
  · rintro ⟨⟨h0, hlc0⟩, hbad⟩ x₀ hx₀
    by_contra hneg
    rw [not_le] at hneg
    have hx₀pos : 0 < x₀ := by
      rcases hx₀.eq_or_lt with h | h
      · rw [← h] at hneg
        linarith
      · exact h
    have hnpos : 0 < n := by
      by_contra hn
      have hn0 : p.natDegree = 0 := by omega
      have hC := eq_C_of_natDegree_eq_zero hn0
      rw [hC, eval_C] at hneg
      rw [← coeff_zero_eq_eval_zero] at h0
      linarith
    have hd : 0 < p.degree := natDegree_pos_iff_degree_pos.1 (by omega)
    have ht := tendsto_atTop_of_leadingCoeff_nonneg p hd hlc0
    obtain ⟨M, hM1, hM2⟩ :=
      ((ht.eventually (eventually_ge_atTop 0)).and (eventually_gt_atTop x₀)).exists
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc 0 M) := p.continuous.continuousOn
    obtain ⟨c, hc, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by linarith)) hcont
    have hcx : p.eval c ≤ p.eval x₀ := isMinOn_iff.1 hmin x₀ ⟨hx₀, hM2.le⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      linarith
    have hcM : c ≠ M := by
      rintro rfl
      linarith
    have hcpos : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
    have hcltM : c < M := lt_of_le_of_ne hc.2 hcM
    have hloc : IsLocalMin (fun x => p.eval x) c := hmin.isLocalMin (Icc_mem_nhds hcpos hcltM)
    have hder : p.derivative.eval c = 0 := by
      rw [← Polynomial.deriv]
      exact hloc.deriv_eq_zero
    have hp' : p.derivative ≠ 0 := by
      intro h
      have := Polynomial.derivative_eq_zero.1 h
      omega
    have hmem : c ∈ badCriticalPoints p := by
      unfold badCriticalPoints
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp']
      exact ⟨hder, hcpos, by linarith⟩
    rw [Finset.card_eq_zero] at hbad
    rw [hbad] at hmem
    exact absurd hmem (Finset.notMem_empty _)

end OMA.Aux512461

open OMA.Aux512461 OMA.S_mo_512461 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_512461.main := by
  intro n
  have hset : {p : ℝ[X] | p ∈ family n ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x}
      = ↑((endpointCandidates n).filter fun p => (badCriticalPoints p).card = 0) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_filter]
    change (p ∈ family n ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) ↔ _
    unfold endpointCandidates
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨⟨hp, ((char hp).1 h).1⟩, ((char hp).1 h).2⟩
    · rintro ⟨⟨hp, h1⟩, h2⟩
      exact ⟨hp, (char hp).2 ⟨h1, h2⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : (badCriticalPoints p).card = 0 <;> simp [h]
