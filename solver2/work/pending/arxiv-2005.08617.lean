import OMAStatements.S_arxiv_2005_08617
import Mathlib

namespace OMA.Aux200508617

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- Restriction of a polynomial to the line through `x` and `y`. -/
noncomputable def line (x y : Fin n → K) (p : MvPolynomial (Fin n) K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p

lemma line_eval (x y : Fin n → K) (p : MvPolynomial (Fin n) K) (t : K) :
    (line x y p).eval t = MvPolynomial.eval (fun i => x i + t * (y i - x i)) p := by
  unfold line
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p
  rw [Polynomial.coe_evalRingHom] at h
  rw [h]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext a
    simp
  rw [hc, MvPolynomial.eval₂_id]
  have hfun : (Polynomial.eval t ∘
      fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))
      = fun i => x i + t * (y i - x i) := by
    funext i
    simp
  rw [hfun]

lemma key [Infinite K] (W : Submodule K (Fin n → K)) (p q : MvPolynomial (Fin n) K)
    (h : ∀ x ∈ W, eval x (p * q) = 0) :
    (∀ x ∈ W, eval x p = 0) ∨ (∀ x ∈ W, eval x q = 0) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hp, hq⟩ := hcon
  simp only [not_forall] at hp hq
  obtain ⟨x, hx, hpx⟩ := hp
  obtain ⟨y, hy, hqy⟩ := hq
  have hzero : line x y p * line x y q = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, line_eval, line_eval, ← map_mul, Polynomial.eval_zero]
    apply h
    have hmem : (fun i => x i + t * (y i - x i)) = x + t • (y - x) := by
      ext i
      simp
    rw [hmem]
    exact W.add_mem hx (W.smul_mem t (W.sub_mem hy hx))
  rcases mul_eq_zero.1 hzero with h0 | h0
  · apply hpx
    have h1 := line_eval x y p 0
    rw [h0, Polynomial.eval_zero] at h1
    simpa using h1.symm
  · apply hqy
    have h1 := line_eval x y q 1
    rw [h0, Polynomial.eval_zero] at h1
    simpa using h1.symm

end OMA.Aux200508617

open OMA.Aux200508617 OMA.S_arxiv_2005_08617 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08617.main := by
  intro K _ _ n p q hp hq
  have hne : ∀ f : MvPolynomial (Fin n) K, eval 0 f = 0 →
      (vanishingCodimensions f).Nonempty := by
    intro f hf
    refine ⟨_, ⊥, ?_, rfl⟩
    intro x hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    exact hf
  have hl : ∀ f : MvPolynomial (Fin n) K, eval 0 f = 0 →
      IsLeast (vanishingCodimensions f) (sInf (vanishingCodimensions f)) :=
    fun f hf => ⟨Nat.sInf_mem (hne f hf), fun x hx => Nat.sInf_le hx⟩
  refine ⟨_, _, hl p hp, hl q hq, ?_⟩
  have hunion : vanishingCodimensions (p * q)
      = vanishingCodimensions p ∪ vanishingCodimensions q := by
    ext r
    constructor
    · rintro ⟨W, hW, rfl⟩
      rcases key W p q hW with h | h
      · exact Or.inl ⟨W, h, rfl⟩
      · exact Or.inr ⟨W, h, rfl⟩
    · rintro (⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩)
      · exact ⟨W, fun x hx => by rw [map_mul, hW x hx, zero_mul], rfl⟩
      · exact ⟨W, fun x hx => by rw [map_mul, hW x hx, mul_zero], rfl⟩
  rw [hunion]
  exact (hl p hp).union (hl q hq)
