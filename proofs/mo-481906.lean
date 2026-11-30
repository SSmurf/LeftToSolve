import OMAStatements.S_mo_481906
import Mathlib

namespace OMA.Aux481906

open OMA.S_mo_481906

variable {K : Type} [Field K] {n m : ℕ}

lemma rowRank_mono {I J : Type} (A : Matrix I (Fin m) K) (B : Matrix J (Fin m) K)
    (s : Finset I) (t : Finset J)
    (h : ∀ i ∈ s, A i ∈ Submodule.span K (B '' (t : Set J))) : rowRank A s ≤ rowRank B t := by
  unfold rowRank
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

lemma fwd (A : Matrix (Fin n) (Fin m) K) (z : ℕ) (s : Finset (Fin n)) :
    ∃ s' : Finset (Fin n ⊕ Fin z), s'.card = s.card + z ∧
      rowRank (pad A z) s' ≤ rowRank A s := by
  refine ⟨s.disjSum Finset.univ, by simp, ?_⟩
  apply rowRank_mono
  intro x hx
  rw [Finset.mem_disjSum] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨j, -, rfl⟩
  · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · change (0 : Fin m → K) ∈ _
    exact Submodule.zero_mem _

lemma bwd (A : Matrix (Fin n) (Fin m) K) (z a : ℕ) (s' : Finset (Fin n ⊕ Fin z))
    (hs' : s'.card = a + z) :
    ∃ s : Finset (Fin n), s.card = a ∧ rowRank A s ≤ rowRank (pad A z) s' := by
  have h1 := Finset.card_toLeft_add_card_toRight (u := s')
  have h2 : s'.toRight.card ≤ z := by simpa using Finset.card_le_univ s'.toRight
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (s := s'.toLeft) (n := a) (by omega)
  refine ⟨s, hcard, ?_⟩
  apply rowRank_mono
  intro i hi
  have hmem := Finset.mem_toLeft.1 (hsub hi)
  exact Submodule.subset_span ⟨Sum.inl i, hmem, rfl⟩

end OMA.Aux481906

open OMA.Aux481906 OMA.S_mo_481906 in
theorem OMA.solution : type_of% @OMA.S_mo_481906.main := by
  intro K _ n m a r A
  have iffle : ∀ z r', (∃ s : Finset (Fin n), s.card = a ∧ rowRank A s ≤ r') ↔
      ∃ s' : Finset (Fin n ⊕ Fin z), s'.card = a + z ∧ rowRank (pad A z) s' ≤ r' := by
    intro z r'
    constructor
    · rintro ⟨s, hs, hr⟩
      obtain ⟨s', hc, hle⟩ := fwd A z s
      exact ⟨s', by rw [hc, hs], hle.trans hr⟩
    · rintro ⟨s', hs', hr⟩
      obtain ⟨s, hc, hle⟩ := bwd A z a s' hs'
      exact ⟨s, hc, hle.trans hr⟩
  refine ⟨fun z => iffle z r, ?_⟩
  intro hn
  dsimp only
  obtain ⟨z0, hz0⟩ : ∃ z0, n - (2 * a + 2) = z0 + 4 := ⟨n - (2 * a + 6), by omega⟩
  rw [hz0]
  have hn' : n = 2 * a + 6 + z0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hn']
    nlinarith [Nat.zero_le a, Nat.zero_le z0]
  · omega
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      constructor
      · rintro ⟨s, -, h⟩
        exact absurd h (Nat.not_lt_zero _)
      · rintro ⟨s, -, h⟩
        exact absurd h (Nat.not_lt_zero _)
    · have key := iffle (z0 + 4) (a - 1)
      have e : ∀ k : ℕ, k < a ↔ k ≤ a - 1 := fun k => by omega
      simp only [e]
      exact key
