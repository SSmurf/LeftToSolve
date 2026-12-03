import OMAStatements.S_mo_281390
import Mathlib

namespace OMA.S_mo_281390.Proof

open OMA.S_mo_281390

theorem ce_refl {n : ℕ} (S : Finset (Permutation n)) : CayleyEquivalent S S :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem ce_symm {n : ℕ} {S T : Finset (Permutation n)} (h : CayleyEquivalent S T) :
    CayleyEquivalent T S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y => ?_⟩
  rw [he (e.symm x) (e.symm y)]
  simp

theorem ce_trans {n : ℕ} {S T U : Finset (Permutation n)} (h1 : CayleyEquivalent S T)
    (h2 : CayleyEquivalent T U) : CayleyEquivalent S U := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  exact ⟨e1.trans e2, fun x y => (he1 x y).trans (he2 _ _)⟩

theorem keep_cons {n : ℕ} (S : Finset (Permutation n)) (rest : List (Finset (Permutation n))) :
    keepRepresentatives (S :: rest) =
      if (keepRepresentatives rest).any (fun T => decide (CayleyEquivalent S T)) then
        keepRepresentatives rest else S :: keepRepresentatives rest := by
  rw [keepRepresentatives]

theorem keep_spec {n : ℕ} (L : List (Finset (Permutation n))) :
    (∀ T ∈ keepRepresentatives L, T ∈ L) ∧
    (keepRepresentatives L).Pairwise (fun S T => ¬ CayleyEquivalent S T) ∧
    ∀ S ∈ L, ∃ T ∈ keepRepresentatives L, CayleyEquivalent S T := by
  induction L with
  | nil => simp [keepRepresentatives]
  | cons S rest ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [keep_cons]
    by_cases h : (keepRepresentatives rest).any (fun T => decide (CayleyEquivalent S T)) = true
    · rw [if_pos h]
      rw [List.any_eq_true] at h
      obtain ⟨T, hT, hST⟩ := h
      rw [decide_eq_true_iff] at hST
      refine ⟨fun T hT => List.mem_cons_of_mem _ (ih1 T hT), ih2, ?_⟩
      intro S' hS'
      rcases List.mem_cons.1 hS' with rfl | hS'
      · exact ⟨T, hT, hST⟩
      · exact ih3 S' hS'
    · rw [if_neg h]
      have h' : ∀ T ∈ keepRepresentatives rest, ¬ CayleyEquivalent S T := by
        intro T hT hST
        apply h
        rw [List.any_eq_true]
        exact ⟨T, hT, decide_eq_true hST⟩
      refine ⟨?_, List.pairwise_cons.2 ⟨h', ih2⟩, ?_⟩
      · intro T hT
        rcases List.mem_cons.1 hT with rfl | hT
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih1 T hT)
      · intro S' hS'
        rcases List.mem_cons.1 hS' with rfl | hS'
        · exact ⟨S', List.mem_cons_self, ce_refl S'⟩
        · obtain ⟨T, hT, hST⟩ := ih3 S' hS'
          exact ⟨T, List.mem_cons_of_mem _ hT, hST⟩

theorem perms_nodup (n : ℕ) : (permsOfList (List.finRange n)).Nodup :=
  nodup_permsOfList (List.nodup_finRange n)

theorem card_of_mem_candidates {n k : ℕ} {T : Finset (Permutation n)} (hT : T ∈ candidates n k) :
    T.card = k := by
  unfold candidates at hT
  rw [List.mem_map] at hT
  obtain ⟨l, hl, rfl⟩ := hT
  rw [List.mem_sublistsLen] at hl
  rw [List.toFinset_card_of_nodup (hl.1.nodup (perms_nodup n))]
  exact hl.2

theorem mem_candidates {n k : ℕ} (S : Finset (Permutation n)) (hS : S.card = k) :
    S ∈ candidates n k := by
  unfold candidates
  rw [List.mem_map]
  have hfs : ((permsOfList (List.finRange n)).filter (fun p => decide (p ∈ S))).toFinset = S := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨mem_permsOfList_of_mem (fun x _ => List.mem_finRange x), h⟩
  refine ⟨(permsOfList (List.finRange n)).filter (fun p => decide (p ∈ S)), ?_, hfs⟩
  rw [List.mem_sublistsLen]
  refine ⟨List.filter_sublist, ?_⟩
  rw [← List.toFinset_card_of_nodup ((perms_nodup n).filter _), hfs, hS]

end OMA.S_mo_281390.Proof

open OMA.S_mo_281390 OMA.S_mo_281390.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_281390.main := by
  intro n k
  obtain ⟨h1, h2, h3⟩ := keep_spec (candidates n k)
  have hsymm : Std.Symm (fun S T : Finset (Permutation n) => ¬ CayleyEquivalent S T) :=
    ⟨fun _ _ h h' => h (ce_symm h')⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold representatives
    exact h2.imp (fun {a b} hab (he : a = b) => hab (he ▸ ce_refl a))
  · intro T hT
    exact card_of_mem_candidates (h1 T hT)
  · intro S hS
    obtain ⟨T, hT, hST⟩ := h3 S (mem_candidates S hS)
    refine ⟨T, ⟨hT, hST⟩, ?_⟩
    rintro T' ⟨hT', hST'⟩
    by_contra hne
    exact h2.forall hT' hT hne (ce_trans (ce_symm hST') hST)
