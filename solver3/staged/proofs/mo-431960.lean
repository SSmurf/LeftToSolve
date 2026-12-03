import OMAStatements.S_mo_431960
import Mathlib

namespace OMA.S_mo_431960.Proof

lemma arith : ∀ a b c d : ZMod 4, (a + 2*b)*(c + 2*d) = a*c + 2*(a*d + c*b) := by decide

end OMA.S_mo_431960.Proof

open OMA.S_mo_431960 OMA.S_mo_431960.Proof TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_431960.main := by
  let g : B →ₐ[A] A :=
    { toFun := fun x => x.fst + 2 * x.snd
      map_one' := by simp
      map_mul' := fun x y => by simp [arith]; ring
      map_zero' := by simp
      map_add' := fun x y => by simp; ring
      commutes' := fun r => by
        show (algebraMap A B r).fst + 2 * (algebraMap A B r).snd = r
        rw [algebraMap_eq_inl]; simp }
  refine ⟨fstHom A A A, g, ?_, ?_, ?_, ?_⟩
  · intro a; exact ⟨inl a, by simp⟩
  · intro a; exact ⟨inl a, by simp [g]⟩
  · intro p hp
    refine RingHom.ext (fun x => ?_)
    have h2 : (2 : A) ∈ p := by
      have : (2 : A) * 2 ∈ p := by rw [show (2:A)*2 = 0 by decide]; exact p.zero_mem
      rcases hp.mem_or_mem this with h | h <;> exact h
    show Ideal.Quotient.mk p (fstHom A A A x) = Ideal.Quotient.mk p (g x)
    rw [Ideal.Quotient.eq]
    have : fstHom A A A x - g x = (- x.snd) * 2 := by simp [g]; ring
    rw [this]; exact p.mul_mem_left _ h2
  · rintro ⟨h, hh⟩
    have h1 := congrArg (fun φ : B →ₐ[A] A => φ (inr 1)) hh
    simp [g] at h1
    have h2 : h (2 : A) = 2 := by
      have := h.commutes (2 : A); simpa using this
    rw [h2] at h1
    exact absurd h1 (by decide)
