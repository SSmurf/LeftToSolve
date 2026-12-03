import OMAStatements.S_mo_456203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hp2 hns
  have hfact : Fact p.Prime := ⟨hp⟩
  have h3 : p % 4 = 3 := by
    by_contra h
    exact hns (ZMod.exists_sq_eq_neg_one_iff.2 h)
  constructor
  · have hfact2 : Fact (p + 2).Prime := ⟨hp2⟩
    exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  · have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      omega
    have hneg : quadraticChar (ZMod p) (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hns
    have hJ : ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - x) = 1 := by
      have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
      rw [(quadraticChar_isQuadratic (ZMod p)).inv, hneg] at h
      simpa [jacobiSum] using h
    have hS1 : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := quadraticChar_sum_zero hF
    have hS2 : ∑ x : ZMod p, quadraticChar (ZMod p) (1 - x) = 0 := by
      rw [← hS1]
      exact Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) (fun x => quadraticChar (ZMod p) x)
    have hcount : ∀ a : ZMod p, ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card : ℤ)
        = quadraticChar (ZMod p) a + 1 := by
      intro a
      have h := quadraticChar_card_sqrts hF a
      simpa using h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun ab : ZMod p × ZMod p => ab.1 ^ 2 + ab.2 ^ 2 = 1))
      (t := Finset.univ) (f := fun ab => ab.1 ^ 2) (fun _ _ => Finset.mem_univ _)
    have hprod : ∀ x : ZMod p,
        (Finset.univ.filter (fun ab : ZMod p × ZMod p => ab.1 ^ 2 + ab.2 ^ 2 = 1)).filter
          (fun ab => ab.1 ^ 2 = x) =
        (Finset.univ.filter (fun a : ZMod p => a ^ 2 = x)) ×ˢ
          (Finset.univ.filter (fun b : ZMod p => b ^ 2 = 1 - x)) := by
      intro x
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨rfl, by linear_combination h1⟩
      · rintro ⟨rfl, h2⟩
        exact ⟨by linear_combination h2, rfl⟩
    have hZ : ((Finset.univ.filter
        (fun ab : ZMod p × ZMod p => ab.1 ^ 2 + ab.2 ^ 2 = 1)).card : ℤ) = (p : ℤ) + 1 := by
      rw [hfib]
      push_cast
      simp_rw [hprod, Finset.card_product]
      push_cast
      simp_rw [hcount]
      have hexp : ∀ x : ZMod p, (quadraticChar (ZMod p) x + 1) * (quadraticChar (ZMod p) (1 - x) + 1)
          = quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - x) + quadraticChar (ZMod p) x
            + quadraticChar (ZMod p) (1 - x) + 1 := fun x => by ring
      simp_rw [hexp, Finset.sum_add_distrib, hJ, hS1, hS2]
      simp [ZMod.card]
      ring
    exact_mod_cast hZ
