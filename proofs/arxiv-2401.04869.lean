import OMAStatements.S_arxiv_2401_04869

namespace P240104869

open MvPolynomial

theorem eval_embed (B : Polynomial ℂ) (j : Fin 2) (v : Fin 2 → ℂ) :
    MvPolynomial.eval v (Polynomial.eval₂ MvPolynomial.C (X j) B) = B.eval (v j) := by
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℂ := by
    ext a
    simp
  rw [this]
  rfl

theorem reduce (P : MvPolynomial (Fin 2) ℂ) :
    ∃ (Q : MvPolynomial (Fin 2) ℂ) (A B : Polynomial ℂ), ∀ z w : ℂ,
      MvPolynomial.eval ![z, w] P =
        (1 - z * w) * MvPolynomial.eval ![z, w] Q + A.eval z + B.eval w := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C a, 0, fun z w => by simp⟩
  | add p q hp hq =>
    obtain ⟨Q1, A1, B1, h1⟩ := hp
    obtain ⟨Q2, A2, B2, h2⟩ := hq
    exact ⟨Q1 + Q2, A1 + A2, B1 + B2, fun z w => by
      simp only [map_add, Polynomial.eval_add, h1, h2]
      ring⟩
  | mul_X p n hp =>
    obtain ⟨Q, A, B, h⟩ := hp
    obtain rfl | rfl : n = 0 ∨ n = 1 := by
      fin_cases n <;> simp
    · refine ⟨Q * X 0 - Polynomial.eval₂ MvPolynomial.C (X 1) B.divX,
        Polynomial.X * A + Polynomial.C (B.coeff 0) * Polynomial.X, B.divX, fun z w => ?_⟩
      have hB : B.eval w = B.divX.eval w * w + B.coeff 0 := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add B]
        simp
      simp only [map_mul, map_sub, eval_embed, h, MvPolynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hB]
      ring
    · refine ⟨Q * X 1 - Polynomial.eval₂ MvPolynomial.C (X 0) A.divX, A.divX,
        Polynomial.X * B + Polynomial.C (A.coeff 0) * Polynomial.X, fun z w => ?_⟩
      have hA : A.eval z = A.divX.eval z * z + A.coeff 0 := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add A]
        simp
      simp only [map_mul, map_sub, eval_embed, h, MvPolynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hA]
      ring

end P240104869

open OMA.S_arxiv_2401_04869

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04869.main := by
  intro P hinf
  obtain ⟨Q, A, B, hred⟩ := P240104869.reduce P
  have hzc : ∀ z : ℂ, z * (starRingEnd ℂ) z = (‖z‖ : ℂ) ^ 2 := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hcirc : ∀ ξ : ℂ, ‖ξ‖ = 1 → polyFun P ξ = A.eval ξ + B.eval ((starRingEnd ℂ) ξ) := by
    intro ξ hξ
    unfold polyFun
    rw [hred, hzc, hξ]
    simp
  have hAB : ∀ z w : ℂ, A.eval z + B.eval w = 0 := by
    set d := B.natDegree with hd
    have hR0 : Polynomial.X ^ d * A + Polynomial.reflect d B = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ hinf
      rintro ξ ⟨hξ, hP⟩
      have hξ0 : ξ ≠ 0 := by
        rintro rfl
        simp at hξ
      have hconj : (starRingEnd ℂ) ξ = ξ⁻¹ := (Complex.inv_eq_conj hξ).symm
      have hrefl : (Polynomial.reflect d B).eval ξ = ξ ^ d * B.eval ξ⁻¹ := by
        let _ : Invertible ξ⁻¹ := invertibleOfNonzero (inv_ne_zero hξ0)
        have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) ξ⁻¹ d B le_rfl
        rw [invOf_eq_inv, inv_inv] at this
        rw [Polynomial.eval, Polynomial.eval, ← this]
        have h1 : ξ ^ d * ξ⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hξ0, one_pow]
        linear_combination
          (-(Polynomial.eval₂ (RingHom.id ℂ) ξ (Polynomial.reflect d B))) * h1
      show Polynomial.IsRoot _ ξ
      rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, hrefl, ← hconj, ← mul_add, ← hcirc ξ hξ, hP, mul_zero]
    have hcoef := fun m => congrArg (fun p => Polynomial.coeff p m) hR0
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_reflect,
      Polynomial.coeff_zero] at hcoef
    have hA : ∀ i, 1 ≤ i → A.coeff i = 0 := by
      intro i hi
      have h := hcoef (d + i)
      rw [if_pos (show d ≤ d + i by omega), show d + i - d = i by omega,
        Polynomial.revAt_eq_self_of_lt (show d < d + i by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (show B.natDegree < d + i by omega),
        add_zero] at h
      exact h
    have hB : ∀ j, 1 ≤ j → B.coeff j = 0 := by
      intro j hj
      by_cases hjd : j ≤ d
      · have h := hcoef (d - j)
        rw [if_neg (show ¬ d ≤ d - j by omega), Polynomial.revAt_le (show d - j ≤ d by omega),
          show d - (d - j) = j by omega, zero_add] at h
        exact h
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h0 : A.coeff 0 + B.coeff 0 = 0 := by
      have h := hcoef d
      rw [if_pos le_rfl, Nat.sub_self, Polynomial.revAt_le le_rfl, Nat.sub_self] at h
      exact h
    have hAC : A = Polynomial.C (A.coeff 0) := by
      ext i
      rw [Polynomial.coeff_C]
      split_ifs with h
      · rw [h]
      · exact hA i (Nat.one_le_iff_ne_zero.2 h)
    have hBC : B = Polynomial.C (B.coeff 0) := by
      ext i
      rw [Polynomial.coeff_C]
      split_ifs with h
      · rw [h]
      · exact hB i (Nat.one_le_iff_ne_zero.2 h)
    intro z w
    rw [hAC, hBC, Polynomial.eval_C, Polynomial.eval_C]
    exact h0
  have hmain : ∀ z : ℂ, polyFun P z = (1 - (‖z‖ : ℂ) ^ 2) * polyFun Q z := by
    intro z
    unfold polyFun
    rw [hred, add_assoc, hAB, add_zero, hzc]
  refine ⟨⟨Q, hmain⟩, fun ξ hξ => ?_⟩
  rw [hmain, hξ]
  simp
