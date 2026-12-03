import OMAStatements.S_mo_77782
import Mathlib

namespace OMA.Aux77782
open OMA.S_mo_77782

lemma heredity_top {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    (h : Ring.jacobson A ≤ I) (hle : I ≤ Ring.jacobson A) (T : Ideal A) (hT : T = ⊤) :
    Heredity (T.map (Ideal.Quotient.mk I)) := by
  subst hT
  rw [Ideal.map_top]
  have hjac : Ring.jacobson (A ⧸ I) = ⊥ := by
    rw [Ring.jacobson_quotient_of_le hle, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hx)
  refine ⟨inferInstance, Ideal.top_mul _, Module.Projective.of_equiv Submodule.topEquiv.symm, ?_⟩
  rw [hjac, Ideal.mul_bot, Ideal.bot_mul]

end OMA.Aux77782

open OMA.S_mo_77782 OMA.Aux77782 in
theorem OMA.solution : type_of% @OMA.S_mo_77782.main := by
  intro k A _ _ _ _
  have hArt : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨J, hJdef⟩ : ∃ J : Ideal A, J = Ring.jacobson A := ⟨_, rfl⟩
  have hJ2 : J.IsTwoSided := by rw [hJdef]; infer_instance
  have hnil : ∃ N, J ^ N = ⊥ := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rw [Ideal.jacobson_bot] at h
    obtain ⟨N, hN⟩ := h
    exact ⟨N, by rw [hJdef]; exact hN⟩
  classical
  refine ⟨Nat.find hnil, fun i => J ^ i, fun i => inferInstance, ?_, Nat.find_spec hnil, ?_⟩
  · show J ^ 0 = ⊤
    rw [Submodule.pow_zero, Ideal.one_eq_top]
  · intro i hi
    constructor
    · refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ i)) ?_
      intro heq
      have hall : ∀ m, J ^ (i + m) = J ^ i := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [← add_assoc, Ideal.IsTwoSided.pow_succ, ih, ← Ideal.IsTwoSided.pow_succ]
          exact heq
      have h0 : J ^ i = ⊥ := by
        have h1 := hall (Nat.find hnil - i)
        rw [Nat.add_sub_cancel' hi.le] at h1
        rw [← h1]
        exact Nat.find_spec hnil
      exact Nat.find_min hnil hi h0
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · left
        have h1 : J ^ (0 + 1) = J := by rw [zero_add, Submodule.pow_one]
        exact heredity_top (J ^ (0 + 1)) (by rw [h1, hJdef]) (by rw [h1, hJdef]) (J ^ 0)
          (by rw [Submodule.pow_zero, Ideal.one_eq_top])
      · right
        show J ^ i * J ^ i ≤ J ^ (i + 1)
        rw [← Ideal.IsTwoSided.pow_add]
        exact Ideal.pow_le_pow_right (by omega)
