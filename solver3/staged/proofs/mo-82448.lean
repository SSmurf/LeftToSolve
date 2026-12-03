import OMAStatements.S_mo_82448
import Mathlib

namespace OMA.S_mo_82448.Proof
open OMA.S_mo_82448 MvPolynomial

theorem phi_neg (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) : φ (-s) (-t) = φ s t := by
  unfold φ
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    field_simp
  · simp only
    field_simp
  · simp only
    field_simp

theorem eval_neg (h : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    eval x (aeval (fun i => -(X i : MvPolynomial (Fin 2) ℂ)) h) = eval (fun i => -x i) h := by
  have : (eval x : MvPolynomial (Fin 2) ℂ →+* ℂ).comp
      (aeval (fun i => -(X i : MvPolynomial (Fin 2) ℂ))).toRingHom = eval (fun i => -x i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  exact DFunLike.congr_fun this h

theorem exists_pt (h : MvPolynomial (Fin 2) ℂ) (hh : h ≠ 0) :
    ∃ x : Fin 2 → ℂ, eval x h ≠ 0 ∧ eval (fun i => -x i) h ≠ 0 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  have h' : aeval (fun i => -(X i : MvPolynomial (Fin 2) ℂ)) h ≠ 0 := by
    intro h0
    apply hh
    apply MvPolynomial.funext
    intro y
    have := eval_neg h (fun i => -y i)
    rw [h0] at this
    simpa using this.symm
  have hP : h * aeval (fun i => -(X i : MvPolynomial (Fin 2) ℂ)) h * X 0 * X 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hh h') (X_ne_zero 0)) (X_ne_zero 1)
  have : ∃ x : Fin 2 → ℂ,
      eval x (h * aeval (fun i => -(X i : MvPolynomial (Fin 2) ℂ)) h * X 0 * X 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hP
    apply MvPolynomial.funext
    intro y
    rw [hcon y]
    simp
  obtain ⟨x, hx⟩ := this
  rw [eval_mul, eval_mul, eval_mul, eval_X, eval_X, eval_neg] at hx
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro h0; apply hx; rw [h0]; ring
  · intro h0; apply hx; rw [h0]; ring
  · intro h0; apply hx; rw [h0]; ring
  · intro h0; apply hx; rw [h0]; ring

end OMA.S_mo_82448.Proof

open OMA.S_mo_82448 OMA.S_mo_82448.Proof MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_82448.main := by
  constructor
  · intro s t hs ht
    unfold f φ
    simp only
    field_simp
    ring
  · rintro h hh ⟨g, hg⟩
    obtain ⟨x, h1, h2, h3, h4⟩ := exists_pt h hh
    have e1 : (![x 0, x 1] : Fin 2 → ℂ) = x := by
      funext i
      fin_cases i <;> rfl
    have e2 : (![-x 0, -x 1] : Fin 2 → ℂ) = fun i => -x i := by
      funext i
      fin_cases i <;> rfl
    have g1 := hg (x 0) (x 1) h3 h4 (by rw [e1]; exact h1)
    have g2 := hg (-x 0) (-x 1) (neg_ne_zero.2 h3) (neg_ne_zero.2 h4) (by rw [e2]; exact h2)
    rw [phi_neg _ _ h3 h4, g1] at g2
    have := congrArg Prod.fst g2
    simp only at this
    apply h3
    linear_combination this / 2
