import OMAStatements.S_mo_304189
import Mathlib

namespace OMA.Aux304189

/-- Polynomials with vanishing linear coefficient. -/
def S (k : Type) [Field k] : Subalgebra k (Polynomial k) where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' := by
    intro p q hp hq
    have hp' : p.coeff 1 = 0 := hp
    have hq' : q.coeff 1 = 0 := hq
    show (p * q).coeff 1 = 0
    rw [Polynomial.mul_coeff_one, hp', hq']
    ring
  one_mem' := by
    show (1 : Polynomial k).coeff 1 = 0
    simp [Polynomial.coeff_one]
  add_mem' := by
    intro p q hp hq
    have hp' : p.coeff 1 = 0 := hp
    have hq' : q.coeff 1 = 0 := hq
    show (p + q).coeff 1 = 0
    rw [Polynomial.coeff_add, hp', hq', add_zero]
  zero_mem' := by
    show (0 : Polynomial k).coeff 1 = 0
    simp
  algebraMap_mem' := by
    intro r
    show (algebraMap k (Polynomial k) r).coeff 1 = 0
    rw [← Polynomial.C_eq_algebraMap, Polynomial.coeff_C]
    simp

end OMA.Aux304189

open OMA.Aux304189 in
theorem OMA.solution : type_of% @OMA.S_mo_304189.main := by
  intro k _
  constructor
  · rw [eq_top_iff, ← RatFunc.adjoin_X]
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    obtain ⟨F, hF⟩ : ∃ F : IntermediateField k (RatFunc k), F = IntermediateField.adjoin k
      {(RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k), (RatFunc.X ^ 3 : RatFunc k)} := ⟨_, rfl⟩
    rw [← hF]
    have h3 : (RatFunc.X ^ 3 : RatFunc k) ∈ F := by
      rw [hF]; exact IntermediateField.subset_adjoin _ _ (by simp)
    have h6 : (RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k) ∈ F := by
      rw [hF]; exact IntermediateField.subset_adjoin _ _ (by simp)
    have h2 : (RatFunc.X ^ 2 : RatFunc k) ∈ F := by
      have := F.sub_mem h6 (F.mul_mem h3 h3)
      have e : (RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k) - RatFunc.X ^ 3 * RatFunc.X ^ 3
          = RatFunc.X ^ 2 := by ring
      rwa [e] at this
    have hX : (RatFunc.X : RatFunc k) = RatFunc.X ^ 3 * (RatFunc.X ^ 2)⁻¹ := by
      have : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
      field_simp
    show (RatFunc.X : RatFunc k) ∈ F
    rw [hX]
    exact F.mul_mem h3 (F.inv_mem h2)
  · intro h
    have hle : Algebra.adjoin k
        {(Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k), (Polynomial.X ^ 3 : Polynomial k)}
        ≤ S k := by
      apply Algebra.adjoin_le
      intro p hp
      rcases hp with rfl | hp
      · show (Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
      · rw [Set.mem_singleton_iff] at hp
        rw [hp]
        show (Polynomial.X ^ 3 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
    have hX : (Polynomial.X : Polynomial k) ∈ S k := by
      apply hle
      rw [h]
      exact Algebra.mem_top
    have hX' : (Polynomial.X : Polynomial k).coeff 1 = 0 := hX
    rw [Polynomial.coeff_X_one] at hX'
    exact one_ne_zero hX'
