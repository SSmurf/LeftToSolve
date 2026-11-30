import OMAStatements.S_arxiv_2310_01705
import Mathlib

namespace OMA.Aux231001705

open OMA.S_arxiv_2310_01705 Polynomial

lemma part1 (n : ℕ) (Δ : ℤ[X]) (hn : 2 ≤ n) (h : IsHartley n Δ) :
    (∃ c : ℤ, |Δ.leadingCoeff| = c ^ n) ∧ (∃ d : ℤ, |Δ.coeff 0| = d ^ n) := by
  obtain ⟨g, ζ, hζ, hE⟩ := h
  have hn0 : n ≠ 0 := by omega
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hn0
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  -- leading coefficients
  have hl : ‖((Δ.comp (X ^ n)).map (Int.castRingHom ℂ)).leadingCoeff‖ =
      ‖(∏ i ∈ Finset.range n,
        (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).leadingCoeff‖ := by
    rcases hE with h | h
    · rw [h]
    · rw [h, leadingCoeff_neg, norm_neg]
  have hl1 : ((Δ.comp (X ^ n)).map (Int.castRingHom ℂ)).leadingCoeff =
      ((Δ.leadingCoeff : ℤ) : ℂ) := by
    rw [leadingCoeff_map_of_injective hinj, leadingCoeff_comp (by rw [natDegree_X_pow]; exact hn0),
      leadingCoeff_X_pow, one_pow, mul_one]
    rfl
  have hl2 : ‖(∏ i ∈ Finset.range n,
        (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).leadingCoeff‖ =
      ‖((g.leadingCoeff : ℤ) : ℂ)‖ ^ n := by
    rw [leadingCoeff_prod, norm_prod]
    have : ∀ i ∈ Finset.range n,
        ‖((g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).leadingCoeff‖ =
          ‖((g.leadingCoeff : ℤ) : ℂ)‖ := by
      intro i _
      rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ (pow_ne_zero i hζ0)]; exact one_ne_zero),
        leadingCoeff_C_mul_X, leadingCoeff_map_of_injective hinj, norm_mul, norm_pow, norm_pow,
        hζ1, one_pow, one_pow, mul_one]
      rfl
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
  -- constant coefficients
  have he : ‖((Δ.comp (X ^ n)).map (Int.castRingHom ℂ)).eval 0‖ =
      ‖(∏ i ∈ Finset.range n,
        (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).eval 0‖ := by
    rcases hE with h | h
    · rw [h]
    · rw [h, eval_neg, norm_neg]
  have he1 : ((Δ.comp (X ^ n)).map (Int.castRingHom ℂ)).eval 0 = ((Δ.coeff 0 : ℤ) : ℂ) := by
    rw [eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X,
      zero_pow hn0, ← coeff_zero_eq_eval_zero]
    rfl
  have he2 : ‖(∏ i ∈ Finset.range n,
        (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).eval 0‖ =
      ‖((g.coeff 0 : ℤ) : ℂ)‖ ^ n := by
    rw [eval_prod, norm_prod]
    have : ∀ i ∈ Finset.range n,
        ‖((g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).eval 0‖ =
          ‖((g.coeff 0 : ℤ) : ℂ)‖ := by
      intro i _
      rw [eval_comp, eval_mul, eval_X, mul_zero, eval_map, eval₂_at_zero]
      rfl
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
  rw [hl1, hl2, Complex.norm_intCast, Complex.norm_intCast] at hl
  rw [he1, he2, Complex.norm_intCast, Complex.norm_intCast] at he
  exact ⟨⟨|g.leadingCoeff|, by exact_mod_cast hl⟩, ⟨|g.coeff 0|, by exact_mod_cast he⟩⟩

lemma id_fac : Δ₀ = f₁ * f₂ := by
  unfold Δ₀ f₁ f₂
  ring

lemma id_prod : h₁ * h₂ = 2 * X ^ 6 - 3 * X ^ 5 - 2 * X ^ 4 + 7 * X ^ 3 - 2 * X ^ 2 - 3 * X + 2 := by
  unfold h₁ h₂
  ring

lemma id_f1 : f₁.comp (X ^ 2) = -(h₁ * h₁.comp (-X)) := by
  unfold f₁ h₁
  simp
  ring

lemma id_f2 : f₂.comp (X ^ 2) = -(h₂ * h₂.comp (-X)) := by
  unfold f₂ h₂
  simp
  ring

lemma id_comp : Δ₀.comp (X ^ 2) = (h₁ * h₂) * (h₁ * h₂).comp (-X) := by
  rw [id_fac, mul_comp, id_f1, id_f2, mul_comp]
  ring

lemma prim : IsPrimitiveRoot (-1 : ℂ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl => ?_⟩
  rw [neg_one_pow_eq_one_iff_even (by norm_num)] at hl
  exact even_iff_two_dvd.1 hl

lemma hartley : IsHartley 2 Δ₀ := by
  refine ⟨h₁ * h₂, -1, prim, Or.inl ?_⟩
  rw [id_comp, Finset.prod_range_succ, Finset.prod_range_one, Polynomial.map_mul,
    Polynomial.map_comp]
  simp

lemma no1 : ¬ ∃ g : ℤ[X], f₁.comp (X ^ 2) = g * g.comp (-X) := by
  rintro ⟨g, hg⟩
  have h := congrArg (eval 0) hg
  simp [f₁] at h
  nlinarith [mul_self_nonneg (eval 0 g)]

lemma no2 : ¬ ∃ g : ℤ[X], f₂.comp (X ^ 2) = g * g.comp (-X) := by
  rintro ⟨g, hg⟩
  have h := congrArg (eval 0) hg
  simp [f₂] at h
  nlinarith [mul_self_nonneg (eval 0 g)]

end OMA.Aux231001705

open OMA.Aux231001705 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_01705.main :=
  ⟨fun n Δ hn h => part1 n Δ hn h,
    hartley, id_fac, id_comp, id_prod, id_f1, id_f2, no1, no2⟩
