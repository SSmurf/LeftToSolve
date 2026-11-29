import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R2
-- Credit: @SSmurf
-- Shift A by one into [1, N]; the shifted set is still free of k-term progressions.

namespace OMA.SS10fb06

theorem r_card_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end OMA.SS10fb06

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro k N hk A hA hfree
  have hS : A.image (· + 1) ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (hA hy)
    rw [Finset.mem_Icc]; omega
  have hfree' : ((A.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    rw [OMA.SS10fb06.apFree_iff hk]
    rintro ⟨a, d, hd, h⟩
    apply hfree
    have mem : ∀ i, i < k → ∃ z ∈ A, z + 1 = a + i * d := fun i hi => by
      have := h i hi
      rw [Finset.coe_image, Set.mem_image] at this
      obtain ⟨z, hz, hz'⟩ := this
      exact ⟨z, hz, hz'⟩
    obtain ⟨y, -, hy⟩ := mem 0 (by omega)
    refine ⟨a - 1, d, hd, fun i hi => ?_⟩
    obtain ⟨z, hz, hz'⟩ := mem i hi
    have hz2 : a - 1 + i * d = z := by omega
    rw [hz2]; exact hz
  calc A.card = (A.image (· + 1)).card :=
        (Finset.card_image_of_injective _ (add_left_injective 1)).symm
    _ ≤ Erdos142.r k N := OMA.SS10fb06.r_card_le hS hfree'
