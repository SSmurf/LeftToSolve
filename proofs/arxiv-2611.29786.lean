import OMAStatements.S_arxiv_2611_29786
import Mathlib

namespace OMA.S_arxiv_2611_29786.Proof

open OMA.S_arxiv_2611_29786

theorem phi_mono {V : Type*} (E : V → V → Prop) (c : V → Bool) (Q : Set V) {T T' : Set V}
    (h : T ⊆ T') : Phi E c Q T ⊆ Phi E c Q T' := by
  rintro x ⟨hxQ, hc, hx⟩
  exact ⟨hxQ, hc, fun y hy hE => let ⟨z, hz, hyz⟩ := hx y hy hE; ⟨z, h hz, hyz⟩⟩

theorem tset_sub {V : Type*} (E : V → V → Prop) (c : V → Bool) (Q : Set V) :
    TSet E c Q ⊆ Phi E c Q (TSet E c Q) := by
  rintro x ⟨T, ⟨hT1, hT2⟩, hxT⟩
  have hsub : T ⊆ TSet E c Q := fun w hw => ⟨T, ⟨hT1, hT2⟩, hw⟩
  exact phi_mono E c Q hsub (hT2 hxT)

theorem kernel {V : Type*} (E : V → V → Prop) (c : V → Bool) (hE : ∀ x y, E x y → c x ≠ c y)
    (Q : Set V) : IsKernel E Q (kappa E c Q) := by
  have hT := tset_sub E c Q
  have hTw : ∀ x ∈ TSet E c Q, x ∈ Q ∧ c x = false := by
    intro x hx
    have := hT hx
    exact ⟨this.1, this.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact (hTw x hx).1
    · exact hx.1
  · rintro x (hx | hx) y (hy | hy) hxy
    · exact hE x y hxy (by rw [(hTw x hx).2, (hTw y hy).2])
    · obtain ⟨z, hz, hyz⟩ := (hT hx).2.2 y hy.1 hxy
      exact hy.2.2 z hz hyz
    · exact hx.2.2 y hy hxy
    · exact hE x y hxy (by rw [hx.2.1, hy.2.1])
  · intro x hxQ hxK
    cases hcx : c x with
    | true =>
      by_contra hno
      apply hxK
      right
      exact ⟨hxQ, hcx, fun z hz hxz => hno ⟨z, Or.inl hz, hxz⟩⟩
    | false =>
      by_contra hno
      apply hxK
      left
      have hall : ∀ y ∈ Q, E x y → ∃ z ∈ TSet E c Q, E y z := by
        intro y hy hxy
        by_contra hnz
        apply hno
        refine ⟨y, Or.inr ⟨hy, ?_, fun z hz hyz => hnz ⟨z, hz, hyz⟩⟩, hxy⟩
        have hne := hE x y hxy
        rw [hcx] at hne
        cases hcy : c y with
        | true => rfl
        | false => exact absurd hcy.symm hne
      refine ⟨insert x (TSet E c Q), ⟨?_, ?_⟩, Set.mem_insert _ _⟩
      · intro w hw
        rcases hw with hw | hw
        · rw [hw]; exact ⟨hxQ, hcx⟩
        · exact hTw w hw
      · intro w hw
        rcases hw with hw | hw
        · rw [hw]
          exact ⟨hxQ, hcx, fun y hy hxy =>
            let ⟨z, hz, hyz⟩ := hall y hy hxy; ⟨z, Set.mem_insert_of_mem _ hz, hyz⟩⟩
        · exact phi_mono E c Q (Set.subset_insert _ _) (hT hw)

end OMA.S_arxiv_2611_29786.Proof

open OMA.S_arxiv_2611_29786 OMA.S_arxiv_2611_29786.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29786.main := by
  intro V E c hE
  exact ⟨fun Q => kernel E c hE Q, fun Q => ⟨_, kernel E c hE Q⟩⟩
