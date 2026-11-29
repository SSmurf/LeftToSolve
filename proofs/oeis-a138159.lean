import OMAStatements.S_oeis_a138159
import Mathlib

namespace OMA.A138159Aux

open Finset

lemma fiber {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Fin n) :
    ((univ.filter (fun t : Fin n × Fin n × Fin n =>
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ p t.2.2 < p t.2.1 ∧ p t.2.1 < p t.1)).filter
        (fun t => t.2.1 = b)).card =
      OMA.S_oeis_a138159.L p b * OMA.S_oeis_a138159.R p b := by
  unfold OMA.S_oeis_a138159.L OMA.S_oeis_a138159.R
  rw [← Finset.card_product]
  apply Finset.card_nbij' (fun t => (t.1, t.2.2)) (fun u => (u.1, b, u.2))
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      coe_product, Set.mem_prod] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
    exact ⟨⟨h1, h4⟩, h2, h3⟩
  · rintro ⟨x, z⟩ h
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      coe_product, Set.mem_prod] at h ⊢
    obtain ⟨⟨h1, h4⟩, h2, h3⟩ := h
    exact ⟨⟨h1, h2, h3, h4⟩, trivial⟩
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨x, z⟩ _
    rfl

lemma card_lt {n : ℕ} (x : Fin n) : (univ.filter (fun v : Fin n => v < x)).card = x.val := by
  have : univ.filter (fun v : Fin n => v < x) = Finset.Iio x := by
    ext v; simp
  rw [this, Fin.card_Iio]

lemma card_val_lt {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (univ.filter (fun j : Fin n => p j < p i)).card = (p i).val := by
  rw [← card_lt (p i)]
  apply Finset.card_nbij' (fun j => p j) (fun v => p.symm v)
  · intro j h; simpa using h
  · intro v h; simpa using h
  · intro j _; simp
  · intro v _; simp

end OMA.A138159Aux

open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a138159.main := by
  intro n p
  refine ⟨?_, ?_⟩
  · unfold OMA.S_oeis_a138159.occ321
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.2.1)
      (t := univ) (fun _ _ => mem_univ _)]
    exact Finset.sum_congr rfl fun b _ => OMA.A138159Aux.fiber p b
  · intro i
    have hA := OMA.A138159Aux.card_lt i
    have hB := OMA.A138159Aux.card_val_lt p i
    rw [← Finset.card_filter_add_card_filter_not (p := fun j : Fin n => p j < p i)] at hA
    rw [← Finset.card_filter_add_card_filter_not (p := fun j : Fin n => j < i)] at hB
    rw [Finset.filter_filter, Finset.filter_filter] at hA hB
    have eL : (univ.filter (fun j : Fin n => j < i ∧ ¬ p j < p i)) =
        univ.filter (fun j : Fin n => j < i ∧ p i < p j) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, lt_of_le_of_ne h2 fun h => ?_⟩
        exact (ne_of_lt h1) (p.injective h.symm)
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le⟩
    have eR : (univ.filter (fun j : Fin n => p j < p i ∧ ¬ j < i)) =
        univ.filter (fun j : Fin n => i < j ∧ p j < p i) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne h2 fun h => ?_, h1⟩
        subst h; exact lt_irrefl _ h1
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.le⟩
    have eM : (univ.filter (fun j : Fin n => p j < p i ∧ j < i)) =
        univ.filter (fun j : Fin n => j < i ∧ p j < p i) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [eL] at hA
    rw [eR, eM] at hB
    unfold OMA.S_oeis_a138159.L OMA.S_oeis_a138159.R
    omega
