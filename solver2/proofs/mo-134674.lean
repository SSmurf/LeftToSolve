import OMAStatements.S_mo_134674
import Mathlib

namespace OMA.Aux134674

open OMA.S_mo_134674

/-- Block sizes. -/
def a (n : ℕ) (X : Fin 3) : ℕ := (Finset.univ.filter fun x : Fin n => block x = X).card

lemma sum_a (n : ℕ) : ∑ X, a n X = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin n => block x)
    (s := Finset.univ) (t := Finset.univ) (fun x _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma sum_ab (n : ℕ) : ∑ i : Fin n, a n (block i) = ∑ X, a n X * a n X := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun i : Fin n => block i)
    (f := fun i => a n (block i))]
  refine Finset.sum_congr rfl fun X _ => ?_
  have h : ∀ i ∈ Finset.univ.filter (fun i : Fin n => block i = X), a n (block i) = a n X := by
    intro i hi
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
  rfl

lemma a_zero (n : ℕ) (hn : 0 < n) : n < 3 * a n 0 := by
  have hle : n / 3 + 1 ≤ n := by omega
  have h : (Finset.univ : Finset (Fin (n / 3 + 1))).card ≤ a n 0 := by
    apply Finset.card_le_card_of_injOn (fun x => Fin.castLE hle x)
    · intro x _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp [block, x.2]
    · intro x _ y _ hxy
      exact Fin.castLE_injective hle hxy
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

lemma ind_row (n : ℕ) (X : Fin 3) :
    (∑ j : Fin n, if X = block j then 1 else 0) = a n X := by
  unfold a
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : X = block j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma three (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (h1 : ¬ (P ∧ Q))
    (h2 : ¬ (P ∧ R)) (h3 : ¬ (Q ∧ R)) :
    (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) ≤ 1 := by
  split_ifs <;> first | omega | (exfalso; tauto)

end OMA.Aux134674

open OMA.Aux134674 OMA.S_mo_134674 in
theorem OMA.solution : type_of% @OMA.S_mo_134674.main := by
  intro n hn L hrow hcol
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hpt : ∀ i j : Fin n, (if block i = block j then 1 else 0)
      + (if block i = block (L i j) then 1 else 0)
      + (if block j = block (L i j) then 1 else 0) ≤ 1 := by
    intro i j
    apply three
    · rintro ⟨h1, h2⟩
      exact hno i j h1 (h1.symm.trans h2)
    · rintro ⟨h1, h3⟩
      exact hno i j h1 h3
    · rintro ⟨h2, h3⟩
      exact hno i j (h2.trans h3.symm) h3
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ((if block i = block j then 1 else 0)
      + (if block i = block (L i j) then 1 else 0)
      + (if block j = block (L i j) then 1 else 0)) ≤ n * n := by
    calc ∑ i : Fin n, ∑ j : Fin n, ((if block i = block j then 1 else 0)
          + (if block i = block (L i j) then 1 else 0)
          + (if block j = block (L i j) then 1 else 0))
        ≤ ∑ i : Fin n, ∑ j : Fin n, 1 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = n * n := by simp
  have e1 : ∑ i : Fin n, ∑ j : Fin n, (if block i = block j then 1 else 0)
      = ∑ i : Fin n, a n (block i) := Finset.sum_congr rfl fun i _ => ind_row n (block i)
  have e2 : ∑ i : Fin n, ∑ j : Fin n, (if block i = block (L i j) then 1 else 0)
      = ∑ i : Fin n, a n (block i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ind_row n (block i)]
    exact Equiv.sum_comp (Equiv.ofBijective (L i) (Finite.injective_iff_bijective.1 (hrow i)))
      (fun v => if block i = block v then 1 else 0)
  have e3 : ∑ i : Fin n, ∑ j : Fin n, (if block j = block (L i j) then 1 else 0)
      = ∑ j : Fin n, a n (block j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ind_row n (block j)]
    exact Equiv.sum_comp
      (Equiv.ofBijective (fun i => L i j) (Finite.injective_iff_bijective.1 (hcol j)))
      (fun v => if block j = block v then 1 else 0)
  simp only [Finset.sum_add_distrib] at hsum
  rw [e1, e2, e3, sum_ab] at hsum
  have hs := sum_a n
  have h0 := a_zero n hn
  rw [Fin.sum_univ_three] at hsum hs
  generalize a n 0 = x at hsum hs h0
  generalize a n 1 = y at hsum hs
  generalize a n 2 = z at hsum hs
  zify at hsum hs h0
  have hsq : ((x : ℤ) - y) ^ 2 + ((x : ℤ) - z) ^ 2 + ((y : ℤ) - z) ^ 2 ≤ 0 := by
    rw [← hs] at hsum
    nlinarith
  have h1 : ((x : ℤ) - y) ^ 2 = 0 := by
    linarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((x : ℤ) - z), sq_nonneg ((y : ℤ) - z)]
  have h2 : ((x : ℤ) - z) ^ 2 = 0 := by
    linarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((x : ℤ) - z), sq_nonneg ((y : ℤ) - z)]
  have h1' : (x : ℤ) - y = 0 := by simpa using h1
  have h2' : (x : ℤ) - z = 0 := by simpa using h2
  linarith
