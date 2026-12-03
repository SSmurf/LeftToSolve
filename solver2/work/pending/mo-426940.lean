import OMAStatements.S_mo_426940
import Mathlib

namespace OMA.Aux426940
open OMA.S_mo_426940

lemma mem_layer {r m : ℕ} (x : Finset (Fin r)) : x ∈ layer r m ↔ x.card = m := by
  unfold layer
  simp

lemma mem_L_layer {r m : ℕ} (hm : m ≤ r) (x : Finset (Fin r)) :
    x ∈ L (layer r m) ↔ x.card ≤ m := by
  unfold L
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, y, hy, hxy⟩
    rw [mem_layer] at hy
    rw [← hy]
    exact Finset.card_le_card hxy
  · intro hx
    obtain ⟨t, hxt, ht⟩ := Finset.exists_superset_card_eq hx (by simpa using hm)
    exact ⟨Finset.mem_univ _, t, (mem_layer t).mpr ht, hxt⟩

lemma step_low {r m : ℕ} (hm : m ≤ r) : plus (layer r m) = layer r (m + 1) := by
  ext x
  unfold plus
  rw [Finset.mem_filter, Finset.mem_sdiff, mem_layer, mem_L_layer hm]
  constructor
  · rintro ⟨⟨-, hx⟩, hmin⟩
    by_contra hne
    have hx2 : m + 2 ≤ x.card := by omega
    have hne' : x.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne'
    have hy := hmin (x.erase a) (by
      rw [Finset.mem_sdiff, mem_L_layer hm, Finset.card_erase_of_mem ha]
      exact ⟨Finset.mem_univ _, by omega⟩) (Finset.erase_subset a x)
    have : a ∈ x.erase a := by rw [hy]; exact ha
    exact (Finset.notMem_erase a x) this
  · intro hx
    refine ⟨⟨Finset.mem_univ _, by omega⟩, ?_⟩
    intro y hy hyx
    rw [Finset.mem_sdiff, mem_L_layer hm] at hy
    apply Finset.eq_of_subset_of_card_le hyx
    omega

lemma layer_top (r : ℕ) : layer r (r+1) = ∅ := by
  ext x
  rw [mem_layer]
  have := Finset.card_le_univ x
  rw [Fintype.card_fin] at this
  constructor
  · intro h; omega
  · intro h; exact absurd h (Finset.notMem_empty x)

lemma step_top (r : ℕ) : plus (layer r (r+1)) = layer r 0 := by
  have hL : L (∅ : Finset (Finset (Fin r))) = ∅ := by
    unfold L
    ext x
    simp
  rw [layer_top]
  ext x
  unfold plus
  rw [hL, Finset.sdiff_empty, Finset.mem_filter, mem_layer, Finset.card_eq_zero]
  constructor
  · rintro ⟨-, h⟩
    exact (h ∅ (Finset.mem_univ _) (Finset.empty_subset x)).symm
  · rintro rfl
    exact ⟨Finset.mem_univ _, fun y _ hy => Finset.subset_empty.mp hy⟩

end OMA.Aux426940

open OMA.S_mo_426940 OMA.Aux426940 in
theorem OMA.solution : type_of% @OMA.S_mo_426940.main := by
  intro r k hk n
  induction n with
  | zero =>
    show layer r k = layer r ((k + 0) % (r + 2))
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmod : (k + (n + 1)) % (r + 2) = ((k + n) % (r + 2) + 1) % (r + 2) := by
      rw [← Nat.add_assoc, Nat.add_mod (k+n) 1, Nat.mod_eq_of_lt (show 1 < r + 2 by omega)]
    rw [hmod]
    have hj : (k + n) % (r + 2) < r + 2 := Nat.mod_lt _ (by omega)
    obtain ⟨j, hjdef⟩ : ∃ j, j = (k + n) % (r + 2) := ⟨_, rfl⟩
    rw [← hjdef] at hj ⊢
    by_cases hjr : j ≤ r
    · rw [step_low hjr, Nat.mod_eq_of_lt (by omega)]
    · have : j = r + 1 := by omega
      rw [this, step_top, Nat.mod_self]
