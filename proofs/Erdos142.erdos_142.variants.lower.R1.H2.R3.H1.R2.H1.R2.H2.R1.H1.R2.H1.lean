import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
# Progression-free subsets of range N have at most r_k(N) elements

Step H1 of reduction R1.H2.R3.H1.R2.H1.R2.H2.R1.H1.R1 of Erdős 142 (reduction by @SSmurf).

Proof. x ↦ x + 1 maps A injectively into [1, N], and a progression a + i d (d > 0) in the image
gives the progression (a - 1) + i d in A (a ≥ 1 since every element of the image is ≥ 1).

The lemmas `apFree_iff`, `card_le_r` and `modbound` follow the step proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1.R3.H1` already on main
(credit @mucoucah for `apFree_iff` and `card_le_r`).
-/

namespace SSmurfTransferB

open Erdos142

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
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem shiftbound (k N : ℕ) (hk : 2 ≤ k) (A : Finset ℕ) (hA : A ⊆ Finset.range N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) :
    A.card ≤ Erdos142.r k N := by
  classical
  have hcard : (A.image (· + 1)).card = A.card :=
    Finset.card_image_of_injective _ (fun x y h => by simpa using h)
  have hS : A.image (· + 1) ⊆ Finset.Icc 1 N := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    have := Finset.mem_range.mp (hA hx)
    rw [Finset.mem_Icc]; omega
  have hf : ((A.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have h0 := hterms 0 (by omega)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at h0
    obtain ⟨x0, -, hx0⟩ := h0
    apply hfree
    refine ⟨a - 1, d, hd, fun i hi => ?_⟩
    have h := hterms i hi
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at h
    obtain ⟨x, hx, hxe⟩ := h
    have : x = a - 1 + i * d := by omega
    rw [← this]; exact hx
  rw [← hcard]
  exact card_le_r hS hf

end SSmurfTransferB

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2.H1 :=
  fun k N hk A hA hfree => SSmurfTransferB.shiftbound k N hk A hA hfree
