import OMAStatements.S_arxiv_2303_05626
import Mathlib

namespace OMA.Aux230305626

open Module OMA.S_arxiv_2303_05626

variable {A : Type} [AddCommGroup A] [DecidableEq A] (S : Finset A)

theorem rank_lt (φ : (S → ℤ) →ₗ[ℤ] ℤ) (e : S → ℤ) (he : φ e ≠ 0)
    (M : Submodule ℤ (S → ℤ)) (hM : ∀ m ∈ M, φ m = 0) :
    finrank ℤ M < Fintype.card S := by
  let ψ : (M × ℤ) →ₗ[ℤ] (S → ℤ) := M.subtype.coprod (LinearMap.toSpanSingleton ℤ _ e)
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨m, k⟩ h
    have h' : (m : S → ℤ) + k • e = 0 := by simpa [ψ] using h
    have h2 := congrArg φ h'
    rw [map_add, map_smul, hM m m.2, zero_add, smul_eq_mul, map_zero] at h2
    have hk : k = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h he
    subst hk
    have hm : (m : S → ℤ) = 0 := by simpa using h'
    have hm' : m = 0 := Subtype.ext hm
    rw [hm']; rfl
  have h3 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h3
  omega

theorem rank_eq (M : Submodule ℤ (S → ℤ)) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ s : S, (n : ℤ) • (Pi.single s (1 : ℤ) : S → ℤ) ∈ M) :
    finrank ℤ M = Fintype.card S := by
  have hx : ∀ x : S → ℤ, ((n : ℤ) • LinearMap.id (R := ℤ) (M := S → ℤ)) x ∈ M := by
    intro x
    have hxs : ((n : ℤ) • LinearMap.id (R := ℤ) (M := S → ℤ)) x
        = ∑ s : S, x s • ((n : ℤ) • (Pi.single s (1 : ℤ) : S → ℤ)) := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [hxs]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (h s)
  apply le_antisymm
  · have := Submodule.finrank_le M
    rwa [Module.finrank_fintype_fun_eq_card] at this
  · let ψ : (S → ℤ) →ₗ[ℤ] M := LinearMap.codRestrict M ((n : ℤ) • LinearMap.id) hx
    have hinj : Function.Injective ψ := by
      intro x y hxy
      have h1 : (n : ℤ) • x = (n : ℤ) • y := by
        have := congrArg Subtype.val hxy
        simpa [ψ] using this
      exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) h1
    have h3 := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at h3

theorem sum_single_smul (u : S) :
    ∑ s : S, (Pi.single u (1 : ℤ) : S → ℤ) s • (s : A) = (u : A) := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lowMem (d n : ℕ) (s : S) (h : n • (s : A) = 0) (hd : n ≤ d) :
    (n : ℤ) • (Pi.single s (1 : ℤ) : S → ℤ) ∈ lowDegree S d := by
  refine ⟨?_, ?_, ?_⟩
  · change ∑ u : S, ((n : ℤ) • (Pi.single s (1 : ℤ) : S → ℤ)) u • (u : A) = 0
    have : ∀ u : S, ((n : ℤ) • (Pi.single s (1 : ℤ) : S → ℤ)) u • (u : A)
        = (n : ℤ) • ((Pi.single s (1 : ℤ) : S → ℤ) u • (u : A)) := by
      intro u; rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [Finset.sum_congr rfl fun u _ => this u, ← Finset.smul_sum, sum_single_smul]
    rw [natCast_zsmul]; exact h
  · intro u
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hu : u = s
    · subst hu; simp
    · simp [hu]
  · have : ∑ u : S, ((n : ℤ) • (Pi.single s (1 : ℤ) : S → ℤ)) u = n := by
      simp [Pi.single_apply]
    rw [this]; exact_mod_cast hd

theorem peel (a : S → ℤ) (h0 : ∀ s, 0 ≤ a s) (ha : a ≠ 0) :
    ∃ u : S, (∀ s, 0 ≤ (a - (Pi.single u (1 : ℤ) : S → ℤ)) s) ∧
      ∑ s : S, (a - (Pi.single u (1 : ℤ) : S → ℤ)) s = ∑ s : S, a s - 1 := by
  have : ∃ u, a u ≠ 0 := by
    by_contra hc
    exact ha (funext fun u => not_not.1 (not_exists.1 hc u))
  obtain ⟨u, hu⟩ := this
  have hu1 : 1 ≤ a u := by have := h0 u; omega
  refine ⟨u, ?_, ?_⟩
  · intro s
    by_cases hs : s = u
    · subst hs; rw [Pi.sub_apply, Pi.single_eq_same]; omega
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hs]; have := h0 s; omega
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    congr 1
    simp

theorem struct0 (a : S → ℤ) (h0 : ∀ s, 0 ≤ a s) (hs : ∑ s : S, a s ≤ 0) : a = 0 := by
  have h1 : ∑ s : S, a s = 0 := le_antisymm hs (Finset.sum_nonneg fun s _ => h0 s)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => h0 s).1 h1
  funext s
  exact h2 s (Finset.mem_univ _)

theorem struct1 (a : S → ℤ) (h0 : ∀ s, 0 ≤ a s) (hs : ∑ s : S, a s ≤ 1) :
    a = 0 ∨ ∃ u : S, a = Pi.single u 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · obtain ⟨u, hu0, hus⟩ := peel S a h0 ha
    right
    refine ⟨u, ?_⟩
    have := struct0 S _ hu0 (by rw [hus]; omega)
    exact sub_eq_zero.1 this

theorem struct2 (a : S → ℤ) (h0 : ∀ s, 0 ≤ a s) (hs : ∑ s : S, a s ≤ 2) :
    a = 0 ∨ (∃ u : S, a = Pi.single u 1) ∨ ∃ u v : S, a = Pi.single u 1 + Pi.single v 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · obtain ⟨u, hu0, hus⟩ := peel S a h0 ha
    rcases struct1 S _ hu0 (by rw [hus]; omega) with h | ⟨v, hv⟩
    · exact Or.inr (Or.inl ⟨u, sub_eq_zero.1 h⟩)
    · refine Or.inr (Or.inr ⟨v, u, ?_⟩)
      rw [← hv]; abel

theorem latt_single (h0 : (0 : A) ∉ S) (u : S) :
    (Pi.single u (1 : ℤ) : S → ℤ) ∉ lattice S := by
  intro h
  have h1 : ∑ s : S, (Pi.single u (1 : ℤ) : S → ℤ) s • (s : A) = 0 := h
  rw [sum_single_smul] at h1
  exact h0 (h1 ▸ u.2)

theorem latt_pair (u v : S)
    (h : (Pi.single u (1 : ℤ) + Pi.single v (1 : ℤ) : S → ℤ) ∈ lattice S) :
    (u : A) + (v : A) = 0 := by
  have h1 : ∑ s : S, (Pi.single u (1 : ℤ) + Pi.single v (1 : ℤ) : S → ℤ) s • (s : A) = 0 := h
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_single_smul] at h1
  exact h1

/-- The functional with coefficients `c`. -/
def fn (c : S → ℤ) : (S → ℤ) →ₗ[ℤ] ℤ where
  toFun a := ∑ s : S, c s * a s
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' k a := by simp [Finset.mul_sum, mul_left_comm]

theorem fn_single (c : S → ℤ) (u : S) : fn S c (Pi.single u 1) = c u := by
  change ∑ s : S, c s * (Pi.single u (1 : ℤ) : S → ℤ) s = c u
  simp [Pi.single_apply]

end OMA.Aux230305626

open Module OMA.S_arxiv_2303_05626 OMA.Aux230305626 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05626.main := by
  intro A _ _ S hne h0
  classical
  have hcard : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have hL : finrank ℤ (Submodule.span ℤ (lattice S)) = Fintype.card S := by
    refine rank_eq S _ (Nat.card A) hcard fun s => Submodule.subset_span ?_
    exact (lowMem S (Nat.card A) (Nat.card A) s (card_nsmul_eq_zero') le_rfl).1
  have hbig : HasFullRankDegreeLE S (Nat.card A) := by
    unfold HasFullRankDegreeLE
    rw [hL]
    refine rank_eq S _ (Nat.card A) hcard fun s => Submodule.subset_span ?_
    exact lowMem S (Nat.card A) (Nat.card A) s (card_nsmul_eq_zero') le_rfl
  obtain ⟨t, ht⟩ := hne
  have h01 : ∀ d, d ≤ 1 → ¬ HasFullRankDegreeLE S d := by
    intro d hd hfull
    unfold HasFullRankDegreeLE at hfull
    rw [hL] at hfull
    have hlt := rank_lt S (fn S (Pi.single ⟨t, ht⟩ 1)) (Pi.single ⟨t, ht⟩ 1)
      (by rw [fn_single]; simp) (Submodule.span ℤ (lowDegree S d)) (by
        intro m hm
        have hle : Submodule.span ℤ (lowDegree S d) ≤ LinearMap.ker (fn S (Pi.single ⟨t, ht⟩ 1)) := by
          rw [Submodule.span_le]
          rintro a ⟨haL, ha0, has⟩
          have has' : ∑ s : S, a s ≤ 1 := by
            have : ((d : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hd
            omega
          rcases struct1 S a ha0 has' with h | ⟨u, hu⟩
          · rw [h]; exact Submodule.zero_mem _
          · rw [hu] at haL
            exact absurd haL (latt_single S h0 u)
        exact hle hm)
    omega
  have h2 : (¬ ∀ s ∈ S, 2 • s = 0) → ¬ HasFullRankDegreeLE S 2 := by
    intro hnot hfull
    push Not at hnot
    obtain ⟨r, hr, hr2⟩ := hnot
    unfold HasFullRankDegreeLE at hfull
    rw [hL] at hfull
    let c : S → ℤ := fun s => if (s : A) = r then 1 else if (s : A) = -r then -1 else 0
    have hrne : r ≠ -r := by
      intro h
      apply hr2
      rw [two_nsmul]
      nth_rewrite 2 [h]
      exact add_neg_cancel r
    have hlt := rank_lt S (fn S c) (Pi.single ⟨r, hr⟩ 1)
      (by rw [fn_single]; simp [c]) (Submodule.span ℤ (lowDegree S 2)) (by
        intro m hm
        have hle : Submodule.span ℤ (lowDegree S 2) ≤ LinearMap.ker (fn S c) := by
          rw [Submodule.span_le]
          rintro a ⟨haL, ha0, has⟩
          have has' : ∑ s : S, a s ≤ 2 := by exact_mod_cast has
          rcases struct2 S a ha0 has' with h | ⟨u, hu⟩ | ⟨u, v, huv⟩
          · rw [h]; exact Submodule.zero_mem _
          · rw [hu] at haL
            exact absurd haL (latt_single S h0 u)
          · rw [huv] at haL
            have huv0 := latt_pair S u v haL
            have hv : (v : A) = -(u : A) := (neg_eq_of_add_eq_zero_right huv0).symm
            rw [huv, SetLike.mem_coe, LinearMap.mem_ker, map_add, fn_single, fn_single]
            simp only [c, hv]
            by_cases h1 : (u : A) = r
            · rw [h1]; simp [hrne.symm]
            · by_cases h3 : (u : A) = -r
              · rw [h3]; simp [hrne.symm]
              · have h4 : -(u : A) ≠ r := fun h => h3 (by rw [← h, neg_neg])
                have h5 : -(u : A) ≠ -r := fun h => h1 (neg_injective h)
                simp [h1, h3, h4, h5]
        exact hle hm)
    omega
  have h2' : (∀ s ∈ S, 2 • s = 0) → HasFullRankDegreeLE S 2 := by
    intro hall
    unfold HasFullRankDegreeLE
    rw [hL]
    refine rank_eq S _ 2 (by norm_num) fun s => Submodule.subset_span ?_
    exact lowMem S 2 2 s (hall s s.2) le_rfl
  have hmem : fullRankDegree S ∈ {d | HasFullRankDegreeLE S d} := Nat.sInf_mem ⟨_, hbig⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    by_contra hnot
    rw [h] at hmem
    exact h2 hnot hmem
  · intro hall
    have hle : fullRankDegree S ≤ 2 := Nat.sInf_le (h2' hall)
    have hge : ¬ fullRankDegree S ≤ 1 := fun h => h01 _ h hmem
    omega
  · intro hnot
    by_contra hlt
    have hle : fullRankDegree S ≤ 2 := by omega
    by_cases h1 : fullRankDegree S ≤ 1
    · exact h01 _ h1 hmem
    · have : fullRankDegree S = 2 := by omega
      rw [this] at hmem
      exact h2 hnot hmem
