import OMAStatements.S_arxiv_1810_00915

namespace P181000915

open OMA.S_arxiv_1810_00915

theorem sum_degree {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) (t : ℕ) :
    ∑ S ∈ (Finset.univ.erase i).powersetCard t, degree F S =
      ∑ A ∈ F, (A.erase i).card.choose t := by
  unfold degree
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.card_filter, ← Finset.card_powersetCard]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
  constructor
  · rintro ⟨⟨⟨_, hiS⟩, hcard⟩, hSA⟩
    exact ⟨⟨hSA, hiS⟩, hcard⟩
  · rintro ⟨⟨hSA, hiS⟩, hcard⟩
    exact ⟨⟨⟨Finset.subset_univ _, hiS⟩, hcard⟩, hSA⟩

end P181000915

open OMA.S_arxiv_1810_00915

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00915.main := by
  intro n k t htk htn F hF _ hineq
  classical
  by_cases hkn : n < k
  · have hFe : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have h1 := hF A hA
      have h2 := Finset.card_le_univ A
      rw [Fintype.card_fin] at h2
      omega
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (show t ≤ (Finset.univ : Finset (Fin n)).card by rw [Finset.card_univ, Fintype.card_fin]; exact htn)
    refine ⟨S, hS, ?_⟩
    simp [degree, hFe]
  have hkn' : k ≤ n := not_lt.1 hkn
  have hn : 0 < n := by omega
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => degree F {i})
  have hΔ : maxDegree F = degree F {i} := hi
  set Δ := degree F {i} with hΔdef
  have hΔF : (F.filter (fun A => i ∈ A)).card = Δ := by
    rw [hΔdef]
    unfold degree
    simp only [Finset.singleton_subset_iff]
  have hγF : (F.filter (fun A => i ∉ A)).card = F.card - Δ := by
    have := Finset.card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
    omega
  -- the hypothesis over ℕ
  have hkt : (0 : ℝ) < (k : ℝ) - t := by
    have : (t : ℝ) < k := by exact_mod_cast htk
    linarith
  have h1 : ((k : ℝ) - t) * (maxDegree F : ℝ) + k * (diversity F : ℝ) ≤
      ((k : ℝ) - t) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hineq hkt.le
    have e : ((k : ℝ) - t) * ((k : ℝ) / ((k : ℝ) - t) * (diversity F : ℝ)) =
        k * (diversity F : ℝ) := by
      field_simp
    rw [mul_add, e] at this
    exact this
  have h1' : (k - t) * maxDegree F + k * diversity F ≤ (k - t) * (n - 1).choose (k - 1) := by
    rw [← Nat.cast_sub htk.le] at h1
    exact_mod_cast h1
  rw [hΔ] at h1'
  have hdiv : diversity F = F.card - Δ := by
    unfold diversity
    rw [hΔ]
  rw [hdiv] at h1'
  -- the binomial identities
  have e2 : (k - 1).choose t * k = k.choose t * (k - t) := by
    have := Nat.choose_mul_succ_eq (k - 1) t
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  have e3 : (n - 1).choose (k - 1) * (k - 1).choose t =
      (n - 1).choose t * (n - 1 - t).choose (k - 1 - t) :=
    Nat.choose_mul (by omega)
  -- the double count
  have hsum : ∑ S ∈ (Finset.univ.erase i).powersetCard t, degree F S =
      Δ * (k - 1).choose t + (F.card - Δ) * k.choose t := by
    rw [P181000915.sum_degree, ← Finset.sum_filter_add_sum_filter_not F (fun A => i ∈ A)]
    rw [Finset.sum_congr rfl (g := fun _ => (k - 1).choose t), Finset.sum_const, smul_eq_mul, hΔF,
      Finset.sum_congr rfl (g := fun _ => k.choose t), Finset.sum_const, smul_eq_mul, hγF]
    · intro A hA
      rw [Finset.mem_filter] at hA
      rw [Finset.erase_eq_of_notMem hA.2, hF A hA.1]
    · intro A hA
      rw [Finset.mem_filter] at hA
      rw [Finset.card_erase_of_mem hA.2, hF A hA.1]
  have hbound : Δ * (k - 1).choose t + (F.card - Δ) * k.choose t ≤
      (n - 1).choose t * (n - 1 - t).choose (k - 1 - t) := by
    have hpos : 0 < k - t := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (k - t) * (Δ * (k - 1).choose t + (F.card - Δ) * k.choose t)
        = (k - 1).choose t * ((k - t) * Δ) + (F.card - Δ) * (k.choose t * (k - t)) := by ring
      _ = (k - 1).choose t * ((k - t) * Δ + k * (F.card - Δ)) := by rw [← e2]; ring
      _ ≤ (k - 1).choose t * ((k - t) * (n - 1).choose (k - 1)) := Nat.mul_le_mul_left _ h1'
      _ = (k - t) * ((n - 1).choose (k - 1) * (k - 1).choose t) := by ring
      _ = (k - t) * ((n - 1).choose t * (n - 1 - t).choose (k - 1 - t)) := by rw [e3]
  have hcardS : ((Finset.univ.erase i).powersetCard t).card = (n - 1).choose t := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hne : ((Finset.univ.erase i).powersetCard t).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hle : ∑ S ∈ (Finset.univ.erase i).powersetCard t, degree F S ≤
      ∑ S ∈ (Finset.univ.erase i).powersetCard t, (n - t - 1).choose (k - t - 1) := by
    rw [Finset.sum_const, smul_eq_mul, hcardS, hsum,
      show n - t - 1 = n - 1 - t by omega, show k - t - 1 = k - 1 - t by omega]
    exact hbound
  obtain ⟨S, hS, hSle⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨S, (Finset.mem_powersetCard.1 hS).2, hSle⟩
