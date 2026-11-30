import OMAStatements.S_mo_219608
import Mathlib

namespace OMA.S_mo_219608.Proof

theorem gen (K : Type) [Field K] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ V : Finset (Fin ℓ → K), ℓ < V.card ∧
      ∀ S : Finset (Fin ℓ → K), S ⊆ V → S.card = ℓ →
        LinearIndependent K (fun v : S => (v : Fin ℓ → K)) := by
  classical
  let e : Fin ℓ → (Fin ℓ → K) := fun i => Pi.single i 1
  let ones : Fin ℓ → K := fun _ => 1
  have hones : ∀ j, e j ≠ ones := by
    intro j h
    obtain ⟨j', hj'⟩ : ∃ j' : Fin ℓ, j' ≠ j := by
      by_cases h0 : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 (by rw [← h])⟩
    have := congrFun h j'
    simp [e, ones, hj'] at this
  have he : Function.Injective e := by
    intro i j h
    by_contra hij
    have := congrFun h i
    simp [e, hij] at this
  have hB : LinearIndepOn K id (Set.range e) :=
    (Pi.linearIndependent_single_one (Fin ℓ) K).linearIndepOn_id
  have hcard : (insert ones (Finset.univ.image e)).card = ℓ + 1 := by
    rw [Finset.card_insert_of_notMem (by
        intro h
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact hones j hj),
      Finset.card_image_of_injective _ he]
    simp
  refine ⟨insert ones (Finset.univ.image e), by omega, ?_⟩
  intro S hSV hScard
  obtain ⟨w, hwV, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [hScard, hcard]; omega : S.card < (insert ones (Finset.univ.image e)).card)
  have hgoal : LinearIndepOn K id (S : Set (Fin ℓ → K)) := by
    rw [Finset.mem_insert] at hwV
    rcases hwV with hw0 | hw
    · rw [hw0] at hwS
      refine hB.mono ?_
      intro v hv
      have hvV := hSV hv
      rw [Finset.mem_insert] at hvV
      rcases hvV with h | h
      · rw [h] at hv; exact absurd hv hwS
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hw
      rw [← hk] at hwS
      have h1 : LinearIndepOn K id (Set.range e \ {e k}) := hB.mono Set.sdiff_subset
      have h2 : ones ∉ Submodule.span K (Set.range e \ {e k}) := by
        intro hmem
        have hle : Submodule.span K (Set.range e \ {e k}) ≤
            LinearMap.ker (LinearMap.proj k : (Fin ℓ → K) →ₗ[K] K) := by
          rw [Submodule.span_le]
          rintro _ ⟨⟨j, rfl⟩, hj⟩
          have hjk : k ≠ j := fun h => hj (by rw [h]; rfl)
          simp [e, hjk]
        have := LinearMap.mem_ker.1 (hle hmem)
        simp [ones] at this
      refine (h1.id_insert h2).mono ?_
      intro v hv
      have hvV := hSV hv
      rw [Finset.mem_insert] at hvV
      rcases hvV with h | h
      · rw [h]; exact Set.mem_insert _ _
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        refine Set.mem_insert_of_mem _ ⟨⟨j, hj⟩, ?_⟩
        intro hvk
        rw [Set.mem_singleton_iff] at hvk
        rw [hvk] at hv
        exact hwS hv
  exact hgoal

end OMA.S_mo_219608.Proof

open OMA.S_mo_219608.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_219608.main :=
  fun σ ℓ _ hℓ => gen (GaloisField 2 σ) ℓ hℓ
