import OMAStatements.S_arxiv_1906_06657

open OMA.S_arxiv_1906_06657

namespace P190606657

lemma wsum_update {k : ℕ} {R : Type*} [CommRing R] (m f : Fin k → R) (a : Fin k) (b : R) :
    ∑ i, m i * Function.update f a b i = ∑ i, m i * f i + m a * (b - f a) := by
  have h : ∀ i, m i * Function.update f a b i =
      m i * f i + (if i = a then m a * (b - f a) else 0) := by
    intro i
    by_cases hi : i = a
    · subst hi
      rw [Function.update_self, if_pos rfl]
      ring
    · rw [Function.update_of_ne hi, if_neg hi, add_zero]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

end P190606657

open P190606657

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06657.main := by
  intro k p hk hkp hp w S hS α β hQ
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, slot, y, hy, hE⟩ := hQ
  have hsum : ∀ j : Fin 3, ∑ i, x i + (y j - x (slot j)) = α := by
    intro j
    have h := (hE j).1
    have e := wsum_update (fun _ => (1 : ZMod p)) x (slot j) (y j)
    simp only [one_mul] at e
    rw [e] at h
    exact h
  have hs2 : ∀ j : Fin 3, ∃ s ∈ S, ∑ i, (((w i).val + 1 : ℕ) : ZMod p) * x i +
      (((w (slot j)).val + 1 : ℕ) : ZMod p) * (y j - x (slot j)) = s + β := by
    intro j
    obtain ⟨s, hsS, hs⟩ := (hE j).2
    refine ⟨s, hsS, ?_⟩
    have e := wsum_update (fun i => (((w i).val + 1 : ℕ) : ZMod p)) x (slot j) (y j)
    rw [e] at hs
    exact hs
  have hδ1 : y 1 - x (slot 1) = y 0 - x (slot 0) := by
    have h0 := hsum 0
    have h1 := hsum 1
    linear_combination h1 - h0
  have hδ2 : y 2 - x (slot 2) = y 0 - x (slot 0) := by
    have h0 := hsum 0
    have h2 := hsum 2
    linear_combination h2 - h0
  have hδ0 : y 0 - x (slot 0) ≠ 0 := sub_ne_zero.2 (hy 0)
  obtain ⟨s0, hs0S, hs0⟩ := hs2 0
  obtain ⟨s1, hs1S, hs1⟩ := hs2 1
  obtain ⟨s2, hs2S, hs2'⟩ := hs2 2
  rw [hδ1] at hs1
  rw [hδ2] at hs2'
  obtain ⟨C, hC⟩ : ∃ C : Fin 3 → ℤ, ∀ j, C j = ((w (slot j)).val : ℤ) + 1 := ⟨_, fun j => rfl⟩
  have hCm : ∀ j, ((C j : ℤ) : ZMod p) = (((w (slot j)).val + 1 : ℕ) : ZMod p) := by
    intro j
    rw [hC j]
    push_cast
    ring
  have hCb : ∀ j, 1 ≤ C j ∧ C j ≤ k := by
    intro j
    have := (w (slot j)).isLt
    rw [hC j]
    omega
  have hCne : ∀ i j, i ≠ j → C i ≠ C j := by
    intro i j hij hc
    apply hij
    apply slot.injective
    apply w.injective
    apply Fin.ext
    rw [hC i, hC j] at hc
    omega
  rw [← hCm 0] at hs0
  rw [← hCm 1] at hs1
  rw [← hCm 2] at hs2'
  have b0 := hCb 0
  have b1 := hCb 1
  have b2 := hCb 2
  have n01 := hCne 0 1 (by decide)
  have n12 := hCne 1 2 (by decide)
  have n20 := hCne 2 0 (by decide)
  have key := hS (C 1 - C 2) (C 2 - C 0) (C 0 - C 1)
    ⟨by omega, by omega, sub_ne_zero.2 n12⟩ ⟨by omega, by omega, sub_ne_zero.2 n20⟩
    ⟨by omega, by omega, sub_ne_zero.2 n01⟩ s0 s1 s2 hs0S hs1S hs2S
    (by push_cast; ring)
    (by
      push_cast
      linear_combination (-((C 1 : ZMod p) - C 2)) * hs0 + (-((C 2 : ZMod p) - C 0)) * hs1 +
        (-((C 0 : ZMod p) - C 1)) * hs2')
  have hz : ((C 0 - C 1 : ℤ) : ZMod p) * (y 0 - x (slot 0)) = 0 := by
    push_cast
    linear_combination hs0 - hs1 + key.1
  rcases mul_eq_zero.1 hz with h | h
  · have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h
    have hlt : |C 0 - C 1| < (p : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    exact n01 (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd hlt))
  · exact hδ0 h
