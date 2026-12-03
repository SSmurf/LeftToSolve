import OMAStatements.S_mo_473264
import Mathlib

open OMA.S_mo_473264 in
theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  classical
  intro μ n t j A B hA hB hcard σ hσ
  have hrow : ∀ x : Fin n, rowOf (actOn σ t) x = rowOf t (σ.symm x) := fun x => rfl
  have hcol : ∀ (k : ℕ) (x : Fin n), x ∈ column t k → σ.symm x ∈ column t k := by
    intro k x hx
    have h1 : x ∈ (column t k).image σ := by rw [hσ k]; exact hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h1
    rw [Equiv.symm_apply_apply]
    exact hy
  have hmem : ∀ x ∈ A ∪ B, (rowOf t (σ.symm x), j) ∈ μ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · have h1 := hcol j x (hA h)
      have h2 : colOf t (σ.symm x) = j := (Finset.mem_filter.1 h1).2
      have h3 := (t.symm (σ.symm x)).2
      have h4 : (t.symm (σ.symm x)).1 = (rowOf t (σ.symm x), j) := by
        rw [← h2]
        rfl
      rw [← h4]
      exact h3
    · have h1 := hcol (j + 1) x (hB h)
      have h2 : colOf t (σ.symm x) = j + 1 := (Finset.mem_filter.1 h1).2
      have h3 := (t.symm (σ.symm x)).2
      have h4 : (t.symm (σ.symm x)).1 = (rowOf t (σ.symm x), j + 1) := by
        rw [← h2]
        rfl
      rw [h4] at h3
      exact μ.up_left_mem le_rfl (Nat.le_succ j) h3
  set f : Fin n → Fin n := fun x =>
    if h : (rowOf t (σ.symm x), j) ∈ μ then t ⟨(rowOf t (σ.symm x), j), h⟩ else x with hf
  have hmaps : ∀ x ∈ A ∪ B, f x ∈ column t j := by
    intro x hx
    simp only [hf, dif_pos (hmem x hx)]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp [colOf, cellOf]
  obtain ⟨a, ha, b, hb, hne, hab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨a, ha, b, hb, hne, ?_⟩
  rw [hrow, hrow]
  simp only [hf, dif_pos (hmem a ha), dif_pos (hmem b hb)] at hab
  have := t.injective hab
  exact (Prod.ext_iff.1 (Subtype.ext_iff.1 this)).1
