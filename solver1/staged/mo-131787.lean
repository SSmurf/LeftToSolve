import OMAStatements.S_mo_131787

namespace P131787

open OMA.S_mo_131787

variable {α : Type} [DecidableEq α] [SemilatticeInf α]

theorem memT (S : Finset α) (v : α) : v ∈ lcaStep S ↔ ∃ a ∈ S, ∃ b ∈ S, a ⊓ b = v := by
  unfold lcaStep
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro (h | ⟨a, b, ⟨ha, hb⟩, rfl⟩)
    · exact ⟨v, h, v, h, inf_idem v⟩
    · exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Or.inr ⟨a, b, ⟨ha, hb⟩, rfl⟩

omit [DecidableEq α] in
theorem L3 (htree : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (a b c : α) :
    a ⊓ b ⊓ c = a ⊓ b ∨ a ⊓ b ⊓ c = a ⊓ c := by
  rcases (htree a).total (show a ⊓ b ∈ Set.Iic a from inf_le_left)
      (show a ⊓ c ∈ Set.Iic a from inf_le_left) with h | h
  · left
    exact inf_eq_left.2 (h.trans inf_le_right)
  · right
    exact le_antisymm (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (le_inf h inf_le_right)

omit [DecidableEq α] in
theorem K (htree : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (x s t : α) (h : x ⊓ s ≤ x ⊓ t) :
    x ⊓ s = t ⊓ s ∨ x ⊓ s = x ⊓ t := by
  rcases (htree t).total (show t ⊓ s ∈ Set.Iic t from inf_le_left)
      (show x ⊓ t ∈ Set.Iic t from inf_le_right) with h1 | h1
  · left
    apply le_antisymm
    · exact le_inf (h.trans inf_le_right) inf_le_right
    · exact le_inf (h1.trans inf_le_left) inf_le_right
  · right
    exact le_antisymm h (le_inf inf_le_left (h1.trans inf_le_right))

theorem idem (htree : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) :
    lcaStep (lcaStep S) = lcaStep S := by
  have key : ∀ p ∈ lcaStep S, ∀ c ∈ S, p ⊓ c ∈ lcaStep S := by
    intro p hp c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := (memT S p).1 hp
    rcases L3 htree a b c with h | h
    · rw [h]
      exact (memT S _).2 ⟨a, ha, b, hb, rfl⟩
    · rw [h]
      exact (memT S _).2 ⟨a, ha, c, hc, rfl⟩
  refine Finset.Subset.antisymm ?_ (fun v hv => (memT _ v).2 ⟨v, hv, v, hv, inf_idem v⟩)
  intro v hv
  obtain ⟨p, hp, q, hq, rfl⟩ := (memT _ v).1 hv
  obtain ⟨c, hc, d, hd, rfl⟩ := (memT S q).1 hq
  rw [← inf_assoc]
  exact key _ (key p hp c hc) d hd

theorem step (htree : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) (x : α) :
    (lcaStep (insert x S)).card ≤ (lcaStep S).card + 1 + min 1 S.card := by
  set A := lcaStep S with hA
  set B := S.image (fun s => x ⊓ s) with hB
  have hsub : lcaStep (insert x S) ⊆ insert x (A ∪ (B \ A)) := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := (memT _ v).1 hv
    rw [Finset.mem_insert] at ha hb
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · left
      exact inf_idem _
    · right
      by_cases h : a ⊓ b ∈ A
      · left
        exact h
      · right
        exact ⟨Finset.mem_image.2 ⟨b, hb, rfl⟩, h⟩
    · right
      rw [inf_comm]
      by_cases h : b ⊓ a ∈ A
      · left
        exact h
      · right
        exact ⟨Finset.mem_image.2 ⟨a, ha, rfl⟩, h⟩
    · right
      left
      exact (memT S _).2 ⟨a, ha, b, hb, rfl⟩
  have hD : (B \ A).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rw [Finset.mem_sdiff, Finset.mem_image] at hp hq
    obtain ⟨⟨s, hs, rfl⟩, hpA⟩ := hp
    obtain ⟨⟨t, ht, rfl⟩, hqA⟩ := hq
    rcases (htree x).total (show x ⊓ s ∈ Set.Iic x from inf_le_left)
        (show x ⊓ t ∈ Set.Iic x from inf_le_left) with h | h
    · rcases K htree x s t h with h' | h'
      · exact (hpA (by rw [h']; exact (memT S _).2 ⟨t, ht, s, hs, rfl⟩)).elim
      · exact h'
    · rcases K htree x t s h with h' | h'
      · exact (hqA (by rw [h']; exact (memT S _).2 ⟨s, hs, t, ht, rfl⟩)).elim
      · exact h'.symm
  have hD2 : (B \ A).card ≤ S.card :=
    (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le x (A ∪ (B \ A))
  have h3 := Finset.card_union_le A (B \ A)
  omega

theorem bound (htree : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) :
    (lcaStep S).card ≤ 2 * S.card - 1 := by
  induction S using Finset.induction_on with
  | empty => simp [lcaStep]
  | @insert x S hx ih =>
    have := step htree S x
    rw [Finset.card_insert_of_notMem hx]
    omega

end P131787

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ htree S hS m
  cases m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have := hS.card_pos
    omega
  | succ m =>
    rw [Function.iterate_succ_apply, Function.iterate_fixed (P131787.idem htree S)]
    exact P131787.bound htree S
