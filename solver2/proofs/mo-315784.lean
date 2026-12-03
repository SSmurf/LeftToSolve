import OMAStatements.S_mo_315784
import Mathlib

namespace OMA.Aux315784

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
open OMA.S_mo_315784

def p : Fin 2 → ℂ := ![1, 0]
noncomputable def d : Fin 2 → ℂ := ![0, 1 / 2]
noncomputable def q : Fin 2 → ℂ := ![1, 1 / 4]

noncomputable def xs (m : ℕ) : ℕ → A 2 := fun k => if k = m + 1 then diagonal p else 0
noncomputable def ys : ℕ → A 2 := fun k => if k = 0 then diagonal d else 0

theorem cnorm_diag (v : Fin 2 → ℂ) : cnorm 2 (diagonal v) = ‖v‖ := by
  unfold cnorm
  rw [← Matrix.cstar_norm_def, Matrix.l2_opNorm_diagonal]

theorem norm_one (v : Fin 2 → ℂ) (h0 : ‖v 0‖ = 1) (h1 : ‖v 1‖ ≤ 1) : ‖v‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
    fin_cases i
    · exact h0.le
    · exact h1
  · rw [← h0]; exact norm_le_pi_norm v 0

theorem ip_two (u w : ℕ → A 2) (a b : ℕ) (hab : a ≠ b) (h : ∀ k, k ≠ a → k ≠ b → u k = 0) :
    ip 2 u w = (u a)ᴴ * w a + (u b)ᴴ * w b := by
  unfold ip
  rw [tsum_eq_sum (s := {a, b}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [h k hk.1 hk.2]; simp), Finset.sum_pair hab]

theorem mem_two (u : ℕ → A 2) (a b : ℕ) (h : ∀ k, k ≠ a → k ≠ b → u k = 0) : Mem 2 u := by
  unfold Mem
  apply summable_of_ne_finset_zero (s := {a, b})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [h k hk.1 hk.2]; simp

theorem pp : (diagonal p : A 2)ᴴ * diagonal p = diagonal p := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [p]

theorem dd : (diagonal p : A 2)ᴴ * diagonal p + (-(diagonal d : A 2))ᴴ * (-diagonal d)
    = diagonal q := by
  rw [pp, Matrix.conjTranspose_neg, neg_mul_neg, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  congr 1
  funext i
  fin_cases i <;> simp [p, d, q] <;> norm_num

theorem n1 (m : ℕ) : nrm 2 (xs m) = 1 := by
  unfold nrm
  have e : ip 2 (xs m) (xs m) = diagonal p := by
    rw [ip_two (xs m) (xs m) (m + 1) 0 (by omega) (fun k h1 _ => by simp [xs, h1])]
    have a1 : xs m (m + 1) = diagonal p := by simp [xs]
    have a2 : xs m 0 = 0 := by simp [xs]
    rw [a1, a2, pp]
    simp
  rw [e, cnorm_diag, norm_one p (by simp [p]) (by simp [p])]
  simp

theorem n2 (m : ℕ) : nrm 2 (xs m - ys) = 1 := by
  unfold nrm
  have e : ip 2 (xs m - ys) (xs m - ys) = diagonal q := by
    rw [ip_two (xs m - ys) (xs m - ys) (m + 1) 0 (by omega)
      (fun k h1 h2 => by simp [xs, ys, h1, h2])]
    have a1 : (xs m - ys) (m + 1) = diagonal p := by simp [xs, ys]
    have a2 : (xs m - ys) 0 = -diagonal d := by simp [xs, ys]
    rw [a1, a2, dd]
  rw [e, cnorm_diag, norm_one q (by simp [q]) (by simp [q]; norm_num)]
  simp

theorem weak (z : ℕ → A 2) (hz : Mem 2 z) :
    Tendsto (fun m => ip 2 z (xs m)) atTop (𝓝 0) := by
  have e : ∀ m, ip 2 z (xs m) = (z (m + 1))ᴴ * diagonal p := by
    intro m
    unfold ip
    rw [tsum_eq_single (m + 1) (fun k hk => by simp [xs, hk])]
    simp [xs]
  have hz0 : Tendsto (fun k => (z k)ᴴ * z k) atTop (𝓝 0) := hz.tendsto_atTop_zero
  have hn : Tendsto (fun k => ‖z k‖ * ‖z k‖) atTop (𝓝 0) := by
    have := tendsto_zero_iff_norm_tendsto_zero.1 hz0
    simpa [Matrix.l2_opNorm_conjTranspose_mul_self] using this
  have hn1 : Tendsto (fun k => ‖z k‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hn
    rw [Real.sqrt_zero] at h
    refine h.congr (fun k => ?_)
    simp [Function.comp, Real.sqrt_mul_self (norm_nonneg (z k))]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg : Tendsto (fun m => ‖z (m + 1)‖ * ‖(diagonal p : A 2)‖) atTop (𝓝 0) := by
    have := (hn1.comp (tendsto_add_atTop_nat 1)).mul_const ‖(diagonal p : A 2)‖
    simpa using this
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hg
  rw [e m]
  calc ‖(z (m + 1))ᴴ * (diagonal p : A 2)‖ ≤ ‖(z (m + 1))ᴴ‖ * ‖(diagonal p : A 2)‖ :=
        norm_mul_le _ _
    _ = ‖z (m + 1)‖ * ‖(diagonal p : A 2)‖ := by rw [Matrix.l2_opNorm_conjTranspose]

end OMA.Aux315784

open OMA.Aux315784 OMA.S_mo_315784 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315784.main) := by
  intro h
  have hx : ∀ m, Mem 2 (xs m) :=
    fun m => mem_two (xs m) (m + 1) 0 (fun k h1 _ => by simp [xs, h1])
  have hy : Mem 2 ys := mem_two ys 0 0 (fun k h1 _ => by simp [ys, h1])
  have hy0 : ys ≠ 0 := by
    intro e
    have := congrFun (congrFun (congrFun e 0) 1) 1
    simp [ys, d] at this
  have key := h 2 xs hx weak ys hy hy0
  simp only [n1, n2] at key
  exact lt_irrefl _ key
