import OMAStatements.S_mo_396913
import Mathlib

namespace OMA.Aux396913
open OMA.S_mo_396913

lemma part1 (m : ℕ) (hm : 2 ≤ m) :
    ∀ c ≤ m, ∀ v : Fin m ⊕ Fin m, ∃ w, w ≠ v ∧ col m v w = c := by
  have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  intro c hc v
  rcases Nat.lt_or_ge c m with hlt | hge
  · have hex : ∀ a : ℕ, ∃ b : Fin m, (a + 1 + ((b : ℕ) + 1)) % m = c := by
      intro a
      refine ⟨⟨(c + (m - 1) * (a + 2)) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
      show (a + 1 + ((c + (m - 1) * (a + 2)) % m + 1)) % m = c
      have e1 : a + 1 + ((c + (m - 1) * (a + 2)) % m + 1)
          = (a + 2) + (c + (m - 1) * (a + 2)) % m := by ring
      have e2 : (m - 1) * (a + 2) + (a + 2) = m * (a + 2) := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have e3 : (a + 2) + (c + (m - 1) * (a + 2)) = c + m * (a + 2) := by omega
      rw [e1, Nat.add_mod_mod, e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rcases v with a | b
    · obtain ⟨b, hb⟩ := hex a
      exact ⟨Sum.inr b, by simp, hb⟩
    · obtain ⟨a, ha⟩ := hex b
      refine ⟨Sum.inl a, by simp, ?_⟩
      show ((a : ℕ) + 1 + ((b : ℕ) + 1)) % m = c
      rw [← ha]
      congr 1
      omega
  · have hcm : c = m := by omega
    subst hcm
    rcases v with a | b
    · obtain ⟨a', ha'⟩ := exists_ne a
      exact ⟨Sum.inl a', by simpa using ha', rfl⟩
    · obtain ⟨b', hb'⟩ := exists_ne b
      exact ⟨Sum.inr b', by simpa using hb', rfl⟩

lemma part2 (m : ℕ) (hm : 2 ≤ m) (hev : Even m) :
    ¬ ∃ σ : Equiv.Perm (Fin m ⊕ Fin m), (∀ v, σ v ≠ v) ∧ (∀ v, σ (σ v) = v) ∧
        ∀ v w, col m v (σ v) = col m w (σ w) → w = v ∨ w = σ v := by
  rintro ⟨σ, hfix, hinv, hrb⟩
  have hLR : ∀ i : Fin m, ∃ j : Fin m, σ (Sum.inl i) = Sum.inr j := by
    intro i
    rcases hσ : σ (Sum.inl i) with i' | j
    · exfalso
      have hRR : ∃ j j' : Fin m, σ (Sum.inr j) = Sum.inr j' := by
        by_contra hno
        push_neg at hno
        have hg : ∀ j : Fin m, ∃ g : Fin m, σ (Sum.inr j) = Sum.inl g := by
          intro j
          rcases h : σ (Sum.inr j) with g | j'
          · exact ⟨g, rfl⟩
          · exact absurd h (hno j j')
        choose g hg using hg
        have ginj : Function.Injective g := by
          intro a b hab
          have : σ (Sum.inr a) = σ (Sum.inr b) := by rw [hg, hg, hab]
          exact Sum.inr_injective (σ.injective this)
        obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp ginj) i
        have h1 : σ (Sum.inl i) = Sum.inr j := by rw [← hj, ← hg j, hinv]
        rw [hσ] at h1
        exact Sum.inl_ne_inr h1
      obtain ⟨j, j', hj⟩ := hRR
      have := hrb (Sum.inl i) (Sum.inr j) (by rw [hσ, hj]; rfl)
      rw [hσ] at this
      rcases this with h | h <;> exact Sum.inr_ne_inl h
    · exact ⟨j, rfl⟩
  choose π hπ using hLR
  have hm0 : 0 < m := by omega
  have cinj : Function.Injective
      (fun i : Fin m => (⟨((i : ℕ) + 1 + ((π i : ℕ) + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m)) := by
    intro a b hab
    have hab' : ((a : ℕ) + 1 + ((π a : ℕ) + 1)) % m = ((b : ℕ) + 1 + ((π b : ℕ) + 1)) % m :=
      congrArg Fin.val hab
    have := hrb (Sum.inl a) (Sum.inl b) (by rw [hπ, hπ]; exact hab')
    rw [hπ] at this
    rcases this with h | h
    · exact (Sum.inl_injective h).symm
    · exact absurd h Sum.inl_ne_inr
  have πinj : Function.Injective π := by
    intro a b hab
    have : σ (Sum.inl a) = σ (Sum.inl b) := by rw [hπ, hπ, hab]
    exact Sum.inl_injective (σ.injective this)
  have hc := Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp cinj)
    (fun j : Fin m => (j : ℕ))
  have hp := Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp πinj)
    (fun j : Fin m => (j : ℕ))
  simp only at hc hp
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin m, (i : ℕ) := ⟨_, rfl⟩
  have hS2 : S * 2 = m * (m - 1) := by
    rw [hS, Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id_mul_two]
  have hsum : ∑ i : Fin m, ((i : ℕ) + 1 + ((π i : ℕ) + 1)) = S + (S + 2 * m) := by
    have : ∀ i : Fin m, ((i : ℕ) + 1 + ((π i : ℕ) + 1)) = (i : ℕ) + ((π i : ℕ) + 2) :=
      fun i => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hp, ← hS]
    simp [mul_comm]
  have hmod : (S + (S + 2 * m)) % m = S % m := by
    rw [← hsum, Finset.sum_nat_mod, hc, ← hS]
  have hdvd : m ∣ S + 2 * m := by
    have h1 : S + (S + 2 * m) ≡ S + 0 [MOD m] := by simpa [Nat.ModEq] using hmod
    have h2 := Nat.ModEq.add_left_cancel' S h1
    exact (Nat.modEq_zero_iff_dvd).mp h2
  obtain ⟨q, hq⟩ := hdvd
  have e : m * (2 * q) = m * (m - 1 + 4) := by
    have e1 : m * (2 * q) = 2 * (m * q) := by ring
    have e2 : m * (m - 1 + 4) = m * (m - 1) + 4 * m := by ring
    rw [e1, e2, ← hq, ← hS2]
    ring
  have e' := Nat.eq_of_mul_eq_mul_left hm0 e
  obtain ⟨t, ht⟩ := hev
  omega

end OMA.Aux396913

open OMA.Aux396913 in
theorem OMA.solution : type_of% @OMA.S_mo_396913.main :=
  fun m hm hev => ⟨part1 m hm, part2 m hm hev⟩
