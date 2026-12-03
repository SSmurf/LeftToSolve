import OMAStatements.S_arxiv_2206_10321
import Mathlib

namespace OMA.Aux220610321

open OMA.S_arxiv_2206_10321

lemma fib_sum {V W : Type*} [Finite V] (S : Set V) (g : V → W) (T : Finset W)
    (hST : ∀ a ∈ S, g a ∈ T) : S.ncard = ∑ w ∈ T, (S ∩ g ⁻¹' {w}).ncard := by
  classical
  cases nonempty_fintype V
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := g) (t := T)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp
  · intro a ha
    exact hST a (by simpa using ha)

lemma odd_sum_of_odd {W : Type*} (T : Finset W) (f : W → ℕ) (h : ∀ w ∈ T, Odd (f w)) :
    Odd (∑ w ∈ T, f w) ↔ Odd T.card := by
  rw [Nat.odd_iff, Nat.odd_iff, Finset.sum_nat_mod]
  have : ∑ w ∈ T, f w % 2 = T.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun w hw => Nat.odd_iff.1 (h w hw)
  rw [this]

lemma even_sum_of_even {W : Type*} (T : Finset W) (f : W → ℕ) (h : ∀ w ∈ T, Even (f w)) :
    Even (∑ w ∈ T, f w) := by
  rw [Nat.even_iff, Finset.sum_nat_mod]
  have : ∑ w ∈ T, f w % 2 = 0 :=
    Finset.sum_eq_zero fun w hw => Nat.even_iff.1 (h w hw)
  rw [this]

lemma cnt {V W X : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (ψ₁ : V → W) (ψ₂ : W → X) (hom : ∀ a b, F.Adj a b → G.Adj (ψ₁ a) (ψ₁ b)) (a : V) (x : X) :
    (F.neighborSet a ∩ (ψ₂ ∘ ψ₁) ⁻¹' {x}).ncard
      = ∑ w ∈ (Set.toFinite (G.neighborSet (ψ₁ a) ∩ ψ₂ ⁻¹' {x})).toFinset,
          (F.neighborSet a ∩ ψ₁ ⁻¹' {w}).ncard := by
  have hST : ∀ b ∈ F.neighborSet a ∩ (ψ₂ ∘ ψ₁) ⁻¹' {x},
      ψ₁ b ∈ (Set.toFinite (G.neighborSet (ψ₁ a) ∩ ψ₂ ⁻¹' {x})).toFinset := by
    intro b hb
    rw [Set.Finite.mem_toFinset]
    exact ⟨hom a b hb.1, hb.2⟩
  rw [fib_sum (F.neighborSet a ∩ (ψ₂ ∘ ψ₁) ⁻¹' {x}) ψ₁ _ hST]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Set.Finite.mem_toFinset] at hw
  congr 1
  ext b
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [h3]
    exact hw.2

lemma compEven {V W X : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (ψ₁ : V → W) (ψ₂ : W → X) (hom : ∀ a b, F.Adj a b → G.Adj (ψ₁ a) (ψ₁ b)) (a : V)
    (he : IsEvenVertex F G ψ₁ a) (x : X) :
    Even (F.neighborSet a ∩ (ψ₂ ∘ ψ₁) ⁻¹' {x}).ncard := by
  rw [cnt F G ψ₁ ψ₂ hom a x]
  refine even_sum_of_even _ _ fun w hw => ?_
  rw [Set.Finite.mem_toFinset] at hw
  exact he w hw.1

lemma compOdd {V W X : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (ψ₁ : V → W) (ψ₂ : W → X) (hom : ∀ a b, F.Adj a b → G.Adj (ψ₁ a) (ψ₁ b)) (a : V)
    (ho : IsOddVertex F G ψ₁ a) (x : X) :
    Odd (F.neighborSet a ∩ (ψ₂ ∘ ψ₁) ⁻¹' {x}).ncard
      ↔ Odd (G.neighborSet (ψ₁ a) ∩ ψ₂ ⁻¹' {x}).ncard := by
  have h : ∀ w ∈ (Set.toFinite (G.neighborSet (ψ₁ a) ∩ ψ₂ ⁻¹' {x})).toFinset,
      Odd (F.neighborSet a ∩ ψ₁ ⁻¹' {w}).ncard := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    exact ho w hw.1
  rw [cnt F G ψ₁ ψ₂ hom a x, odd_sum_of_odd _ _ h, ← Set.ncard_eq_toFinset_card]

lemma odd_iff {V W X : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (H : SimpleGraph X) (ψ₁ : V → W) (ψ₂ : W → X) (h1 : IsOddomorphism F G ψ₁)
    (h2 : IsOddomorphism G H ψ₂) (a : V) :
    IsOddVertex F H (ψ₂ ∘ ψ₁) a ↔ IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a) := by
  constructor
  · intro h
    by_cases hx : ∃ x', H.Adj (ψ₂ (ψ₁ a)) x'
    · obtain ⟨x', hadj⟩ := hx
      rcases h1.2.1 a with ho | he
      · exact ⟨ho, fun x'' hadj'' => (compOdd F G ψ₁ ψ₂ h1.1 a ho x'').1 (h x'' hadj'')⟩
      · exact absurd (h x' hadj) (Nat.not_odd_iff_even.2 (compEven F G ψ₁ ψ₂ h1.1 a he x'))
    · exact ⟨fun w hw => (hx ⟨ψ₂ w, h2.1 _ _ hw⟩).elim, fun x' hadj => (hx ⟨x', hadj⟩).elim⟩
  · rintro ⟨ho, ho2⟩ x' hadj
    exact (compOdd F G ψ₁ ψ₂ h1.1 a ho x').2 (ho2 x' hadj)

lemma comp_odd {V W X : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (H : SimpleGraph X) (ψ₁ : V → W) (ψ₂ : W → X) (h1 : IsOddomorphism F G ψ₁)
    (h2 : IsOddomorphism G H ψ₂) : IsOddomorphism F H (ψ₂ ∘ ψ₁) := by
  refine ⟨fun a b hab => h2.1 _ _ (h1.1 _ _ hab), fun a => ?_, fun x => ?_⟩
  · rcases h1.2.1 a with ho | he
    · rcases h2.2.1 (ψ₁ a) with ho2 | he2
      · left
        exact (odd_iff F G H ψ₁ ψ₂ h1 h2 a).2 ⟨ho, ho2⟩
      · right
        intro x' hadj
        rw [← Nat.not_odd_iff_even, compOdd F G ψ₁ ψ₂ h1.1 a ho x', Nat.not_odd_iff_even]
        exact he2 x' hadj
    · right
      exact fun x' _ => compEven F G ψ₁ ψ₂ h1.1 a he x'
  · have hset : {a | (ψ₂ ∘ ψ₁) a = x ∧ IsOddVertex F H (ψ₂ ∘ ψ₁) a}
        = {a | ψ₂ (ψ₁ a) = x ∧ IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a)} := by
      ext a
      simp only [Set.mem_ofPred_eq, Function.comp_apply, odd_iff F G H ψ₁ ψ₂ h1 h2 a]
    rw [hset]
    have hT : ∀ a ∈ {a | ψ₂ (ψ₁ a) = x ∧ IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a)},
        ψ₁ a ∈ (Set.toFinite {w | ψ₂ w = x ∧ IsOddVertex G H ψ₂ w}).toFinset := by
      intro a ha
      rw [Set.Finite.mem_toFinset]
      exact ⟨ha.1, ha.2.2⟩
    have hterm : ∀ w ∈ (Set.toFinite {w | ψ₂ w = x ∧ IsOddVertex G H ψ₂ w}).toFinset,
        Odd ({a | ψ₂ (ψ₁ a) = x ∧ IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a)}
          ∩ ψ₁ ⁻¹' {w}).ncard := by
      intro w hw
      rw [Set.Finite.mem_toFinset] at hw
      have : ({a | ψ₂ (ψ₁ a) = x ∧ IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a)}
          ∩ ψ₁ ⁻¹' {w}) = {a | ψ₁ a = w ∧ IsOddVertex F G ψ₁ a} := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨-, h, -⟩, hw'⟩
          exact ⟨hw', h⟩
        · rintro ⟨hw', h⟩
          subst hw'
          exact ⟨⟨hw.1, h, hw.2⟩, rfl⟩
      rw [this]
      exact h1.2.2 w
    rw [fib_sum _ ψ₁ _ hT, odd_sum_of_odd _ _ hterm, ← Set.ncard_eq_toFinset_card]
    exact h2.2.2 x

lemma id_odd {W : Type*} [Finite W] (G : SimpleGraph W) : IsOddomorphism G G id := by
  have hodd : ∀ a, IsOddVertex G G id a := by
    intro a v hav
    have : G.neighborSet a ∩ id ⁻¹' {v} = {v} := by
      ext b
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_preimage, id_eq,
        Set.mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨hav, rfl⟩
    rw [this, Set.ncard_singleton]
    exact odd_one
  refine ⟨fun a b h => h, fun a => Or.inl (hodd a), fun v => ?_⟩
  have : {a | id a = v ∧ IsOddVertex G G id a} = {v} := by
    ext a
    simp only [Set.mem_ofPred_eq, id_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hodd a⟩⟩
  rw [this, Set.ncard_singleton]
  exact odd_one

lemma cov_odd {V W : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (ψ : V → W) (h : IsOddCoveringMap F G ψ) : IsOddomorphism F G ψ := by
  obtain ⟨-, hbij, hfib⟩ := h
  have hodd : ∀ a, IsOddVertex F G ψ a := by
    intro a v hav
    obtain ⟨b, hb, hbv⟩ := (hbij a).surjOn hav
    have : F.neighborSet a ∩ ψ ⁻¹' {v} = {b} := by
      ext c
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc, hcv⟩
        exact (hbij a).injOn hc hb (hcv.trans hbv.symm)
      · rintro rfl
        exact ⟨hb, hbv⟩
    rw [this, Set.ncard_singleton]
    exact odd_one
  refine ⟨fun a b hab => (hbij a).mapsTo hab, fun a => Or.inl (hodd a), fun v => ?_⟩
  have : {a | ψ a = v ∧ IsOddVertex F G ψ a} = ψ ⁻¹' {v} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hodd a⟩⟩
  rw [this]
  exact hfib v

lemma deg_le {V W : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (ψ : V → W) (a : V) (ho : IsOddVertex F G ψ a) :
    (G.neighborSet (ψ a)).ncard ≤ (F.neighborSet a).ncard := by
  have hsub : G.neighborSet (ψ a) ⊆ ψ '' F.neighborSet a := by
    intro v hv
    have hne : (F.neighborSet a ∩ ψ ⁻¹' {v}).Nonempty := by
      rw [← Set.ncard_pos]
      exact (ho v hv).pos
    obtain ⟨b, hb, hbv⟩ := hne
    exact ⟨b, hb, hbv⟩
  calc (G.neighborSet (ψ a)).ncard ≤ (ψ '' F.neighborSet a).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (F.neighborSet a).ncard := Set.ncard_image_le (Set.toFinite _)

end OMA.Aux220610321

open OMA.Aux220610321 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10321.main := by
  intro V W X _ _ _ F G H
  exact ⟨id_odd G, cov_odd F G, fun ψ a _ ho => deg_le F G ψ a ho,
    fun ψ₁ ψ₂ h1 h2 => comp_odd F G H ψ₁ ψ₂ h1 h2⟩
