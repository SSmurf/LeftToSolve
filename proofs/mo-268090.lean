import OMAStatements.S_mo_268090
import Mathlib

namespace OMA.Aux268090

open Polynomial

variable (L : Type) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L]

theorem hz : IsPrimitiveRoot (IsCyclotomicExtension.zeta 8 ℚ L) 8 :=
  IsCyclotomicExtension.zeta_spec 8 ℚ L

theorem z4 : (IsCyclotomicExtension.zeta 8 ℚ L) ^ 4 = -1 := by
  have h8 : (IsCyclotomicExtension.zeta 8 ℚ L) ^ 8 = 1 := (hz L).pow_eq_one
  have h4 : (IsCyclotomicExtension.zeta 8 ℚ L) ^ 4 ≠ 1 :=
    (hz L).pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hm : (IsCyclotomicExtension.zeta 8 ℚ L) ^ 4 * (IsCyclotomicExtension.zeta 8 ℚ L) ^ 4 = 1 := by
    rw [← pow_add]
    exact h8
  rcases mul_self_eq_one_iff.1 hm with h | h
  · exact absurd h h4
  · exact h

noncomputable def sg : L ≃ₐ[ℚ] L :=
  IsCyclotomicExtension.fromZetaAut ((hz L).pow_of_coprime 5 (by decide))
    (cyclotomic.irreducible_rat (by norm_num))

theorem sg_z : sg L (IsCyclotomicExtension.zeta 8 ℚ L) = -(IsCyclotomicExtension.zeta 8 ℚ L) := by
  have h : sg L (IsCyclotomicExtension.zeta 8 ℚ L) = (IsCyclotomicExtension.zeta 8 ℚ L) ^ 5 :=
    IsCyclotomicExtension.fromZetaAut_spec _ _
  rw [h, show (5 : ℕ) = 4 + 1 from rfl, pow_add, z4]
  ring

theorem adj : Algebra.adjoin ℚ {IsCyclotomicExtension.zeta 8 ℚ L} = ⊤ :=
  IsCyclotomicExtension.adjoin_primitive_root_eq_top (hz L)

theorem sg_sq : sg L * sg L = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top (adj L)
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  show sg L (sg L (IsCyclotomicExtension.zeta 8 ℚ L)) = IsCyclotomicExtension.zeta 8 ℚ L
  rw [sg_z, map_neg, sg_z, neg_neg]

theorem z_ne : IsCyclotomicExtension.zeta 8 ℚ L ≠ 0 := (hz L).ne_zero (by norm_num)

theorem sg_ne : sg L ≠ 1 := by
  intro h
  have h1 := sg_z L
  rw [h] at h1
  have h2 : (IsCyclotomicExtension.zeta 8 ℚ L) = -(IsCyclotomicExtension.zeta 8 ℚ L) := h1
  have h3 : (2 : L) * IsCyclotomicExtension.zeta 8 ℚ L = 0 := by linear_combination h2
  have hc : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  rcases mul_eq_zero.1 h3 with h | h
  · exact two_ne_zero h
  · exact z_ne L h

def H : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {1, sg L}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · left; simp
    · right; simp
    · right; simp
    · left; exact sg_sq L
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl
    · left; simp
    · right
      exact inv_eq_of_mul_eq_one_right (sg_sq L)

noncomputable def e : Bool ≃ H L :=
  Equiv.ofBijective (fun b => if b then ⟨sg L, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩) (by
    constructor
    · intro a b hab
      have hv := congrArg Subtype.val hab
      cases a <;> cases b
      · rfl
      · exact absurd (Eq.symm (show (1 : L ≃ₐ[ℚ] L) = sg L from hv)) (sg_ne L)
      · exact absurd (show sg L = (1 : L ≃ₐ[ℚ] L) from hv) (sg_ne L)
      · rfl
    · rintro ⟨x, hx⟩
      rcases hx with rfl | rfl
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩)

theorem key : ∃ (H : Subgroup (L ≃ₐ[ℚ] L)) (_ : Fintype H),
    (minpoly ℚ (∑ h : H, (h : L ≃ₐ[ℚ] L) (IsCyclotomicExtension.zeta 8 ℚ L))).natDegree <
      (minpoly ℚ (∏ h : H, (h : L ≃ₐ[ℚ] L) (IsCyclotomicExtension.zeta 8 ℚ L))).natDegree := by
  have hF : Fintype (H L) := Fintype.ofEquiv Bool (e L)
  refine ⟨H L, hF, ?_⟩
  have hsum : ∑ h : H L, (h : L ≃ₐ[ℚ] L) (IsCyclotomicExtension.zeta 8 ℚ L) = 0 := by
    rw [← Equiv.sum_comp (e L), Fintype.sum_bool]
    show sg L (IsCyclotomicExtension.zeta 8 ℚ L)
      + (1 : L ≃ₐ[ℚ] L) (IsCyclotomicExtension.zeta 8 ℚ L) = 0
    rw [sg_z]
    simp
  have hprod : ∏ h : H L, (h : L ≃ₐ[ℚ] L) (IsCyclotomicExtension.zeta 8 ℚ L)
      = -(IsCyclotomicExtension.zeta 8 ℚ L) ^ 2 := by
    rw [← Equiv.prod_comp (e L), Fintype.prod_bool]
    show sg L (IsCyclotomicExtension.zeta 8 ℚ L)
      * (1 : L ≃ₐ[ℚ] L) (IsCyclotomicExtension.zeta 8 ℚ L) = _
    rw [sg_z]
    simp
    ring
  rw [hsum, hprod, minpoly.zero, natDegree_X]
  have hfd : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {8} ℚ L
  have hint : IsIntegral ℚ (-(IsCyclotomicExtension.zeta 8 ℚ L) ^ 2) :=
    Algebra.IsIntegral.isIntegral _
  have hpos := minpoly.natDegree_pos hint
  have hne : (minpoly ℚ (-(IsCyclotomicExtension.zeta 8 ℚ L) ^ 2)).natDegree ≠ 1 := by
    intro h1
    rw [minpoly.natDegree_eq_one_iff] at h1
    obtain ⟨q, hq⟩ := h1
    have h2 : (algebraMap ℚ L q) ^ 2 = -1 := by
      rw [hq]
      have := z4 L
      linear_combination this
    have h3 : algebraMap ℚ L (q ^ 2 + 1) = 0 := by
      rw [map_add, map_pow, map_one, h2]
      ring
    have h4 : q ^ 2 + 1 = 0 := by
      have := (algebraMap ℚ L).injective
      exact this (by rw [h3, map_zero])
    nlinarith [sq_nonneg q]
  omega

end OMA.Aux268090

open OMA.Aux268090 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_268090.main := by
  have hc : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
    CyclotomicField.isCyclotomicExtension 8 ℚ
  exact ⟨CyclotomicField 8 ℚ, inferInstance, inferInstance,
    IsCyclotomicExtension.finiteDimensional {8} ℚ (CyclotomicField 8 ℚ),
    IsCyclotomicExtension.isGalois {8} ℚ (CyclotomicField 8 ℚ),
    IsCyclotomicExtension.zeta 8 ℚ (CyclotomicField 8 ℚ), adj (CyclotomicField 8 ℚ),
    key (CyclotomicField 8 ℚ)⟩
