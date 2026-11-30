import OMAStatements.S_arxiv_2502_00624

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd
  dsimp only
  have nil : ∀ M : Matrix (Fin m) (Fin m) K, (∀ i j, i ≤ j → M i j = 0) → M ^ m = 0 := by
    intro M hM
    have h : ∀ k : ℕ, ∀ i j : Fin m, i.val < j.val + k → (M ^ k) i j = 0 := by
      intro k
      induction k with
      | zero =>
        intro i j hij
        rw [pow_zero, one_apply_ne]
        intro h; subst h; omega
      | succ k ih =>
        intro i j hij
        rw [pow_succ, mul_apply]
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : l ≤ j
        · rw [hM l j hl, mul_zero]
        · push_neg at hl
          rw [ih i l (by have := Fin.lt_def.1 hl; omega), zero_mul]
    ext i j
    rw [h m i j (by have := i.isLt; omega)]
    rfl
  have geom : ∀ M : Matrix (Fin m) (Fin m) K, (∀ i j, i ≤ j → M i j = 0) →
      (1 + M) * ∑ k ∈ Finset.range m, (-M) ^ k = 1 := by
    intro M hM
    have := mul_neg_geom_sum (-M) m
    rw [sub_neg_eq_add, neg_pow, nil M hM, mul_zero, sub_zero] at this
    exact this
  refine ⟨inv_eq_right_inv (geom L hL), ?_⟩
  have hdet : IsUnit (diagonal d).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 (fun i _ => hd i))
  have hDL : ∀ i j, i ≤ j → ((diagonal d)⁻¹ * L) i j = 0 := by
    intro i j hij
    rw [inv_diagonal, diagonal_mul, hL i j hij, mul_zero]
  have e1 : diagonal d + L = diagonal d * (1 + (diagonal d)⁻¹ * L) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_nonsing_inv _ hdet, one_mul]
  apply inv_eq_right_inv
  calc (diagonal d + L) * ((∑ k ∈ Finset.range m, (-((diagonal d)⁻¹ * L)) ^ k) * (diagonal d)⁻¹)
      = diagonal d * ((1 + (diagonal d)⁻¹ * L) *
          ∑ k ∈ Finset.range m, (-((diagonal d)⁻¹ * L)) ^ k) * (diagonal d)⁻¹ := by
        rw [e1]; simp only [mul_assoc]
    _ = 1 := by rw [geom _ hDL, mul_one, mul_nonsing_inv _ hdet]
