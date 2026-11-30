import OMAStatements.S_mo_321121
import Mathlib

namespace OMA.Aux321121

open OMA.S_mo_321121

/-- The classical matrix for which Jacobi converges and Gauss-Seidel diverges. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, -2; 1, 1, 1; 2, 2, 1]

lemma diag (i : Fin 3) : A i i ≠ 0 := by
  fin_cases i <;> simp [A]

lemma jor (x : ℕ → Fin 3 → ℝ) (h : IsJOR A 0 1 x) :
    ∃ y, Filter.Tendsto x Filter.atTop (nhds y) := by
  have step : ∀ k, x (k + 1) 0 = -2 * x k 1 + 2 * x k 2 ∧ x (k + 1) 1 = -x k 0 - x k 2 ∧
      x (k + 1) 2 = -2 * x k 0 - 2 * x k 1 := by
    intro k
    have h0 := h k 0
    have h1 := h k 1
    have h2 := h k 2
    simp [A, Finset.sum_filter, Fin.sum_univ_three] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨0, tendsto_atTop_of_eventually_const (i₀ := 3) fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨a0, a1, a2⟩ := step m
  obtain ⟨b0, b1, b2⟩ := step (m + 1)
  obtain ⟨c0, c1, c2⟩ := step (m + 2)
  have e : 3 + m = m + 2 + 1 := by ring
  rw [e]
  ext j
  fin_cases j
  · change x (m + 2 + 1) 0 = 0
    linarith
  · change x (m + 2 + 1) 1 = 0
    linarith
  · change x (m + 2 + 1) 2 = 0
    linarith

/-- A divergent Gauss-Seidel run. -/
noncomputable def xs : ℕ → Fin 3 → ℝ := fun k => ![-(2 : ℝ) ^ k, (2 : ℝ) ^ k, 0]

lemma sor : IsSOR A 0 1 xs := by
  intro k i
  fin_cases i <;> simp [A, xs, Finset.sum_filter, Fin.sum_univ_three, pow_succ] <;> ring

lemma xs_div : ¬ ∃ y, Filter.Tendsto xs Filter.atTop (nhds y) := by
  rintro ⟨y, hy⟩
  have h1 : Filter.Tendsto (fun k => xs k 1) Filter.atTop (nhds (y 1)) :=
    (tendsto_pi_nhds.1 hy) 1
  have h2 : Filter.Tendsto (fun k : ℕ => xs k 1) Filter.atTop Filter.atTop := by
    have : (fun k : ℕ => xs k 1) = fun k : ℕ => (2 : ℝ) ^ k := by
      funext k
      simp [xs]
    rw [this]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1

end OMA.Aux321121

open OMA.Aux321121 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321121.main) := by
  intro h
  exact xs_div (h 3 A 0 1 diag jor xs sor)
