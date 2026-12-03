import OMAStatements.S_mo_186259
import Mathlib

namespace OMA.Aux186259
open OMA.S_mo_186259

lemma jump_nonneg (a b t : ℝ) (h : 0 ≤ t) : jump a b t = a * t := by
  unfold jump
  rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma jump_nonpos (a b t : ℝ) (h : t ≤ 0) : jump a b t = b * t := by
  unfold jump
  rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma mixed (a b p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 0) (hne : p ≠ 0 ∨ q ≠ 0)
    (e1 : (a - 2) * p = -q) (e2 : (b - 2) * q = -p) : 2 < a ∧ (a - 2) * (b - 2) = 1 := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at e1
    have hq0 : q = 0 := by linarith
    rcases hne with h' | h'
    · exact h' h
    · exact h' hq0
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at e2
    exact hp0 (by linarith)
  have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hqneg : q < 0 := lt_of_le_of_ne hq hq0
  constructor
  · by_contra hle
    rw [not_lt] at hle
    have : (a - 2) * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp
    linarith
  · have h3 : ((a - 2) * (b - 2) - 1) * (p * q) = 0 := by
      linear_combination (b - 2) * q * e1 + (-q) * e2
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd h (mul_ne_zero hp0 hq0)

end OMA.Aux186259

open OMA.S_mo_186259 OMA.Aux186259 in
theorem OMA.solution : type_of% @OMA.S_mo_186259.main := by
  constructor
  · intro n M t
    have hj : ∀ s : ℝ, jump t t s = t * s := by
      intro s
      rcases le_total 0 s with h | h
      · exact jump_nonneg _ _ _ h
      · exact jump_nonpos _ _ _ h
    unfold Resonant
    refine exists_congr fun x => and_congr Iff.rfl ?_
    constructor
    · intro h; funext i; rw [h i, hj]; simp
    · intro h i; rw [h, hj]; simp
  · intro a b
    unfold Resonant
    have hM : ∀ x : Fin 2 → ℝ, (dirichlet.mulVec x 0 = 2 * x 0 - x 1) ∧
        (dirichlet.mulVec x 1 = -x 0 + 2 * x 1) := by
      intro x
      simp [dirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    constructor
    · rintro ⟨x, hx, h⟩
      have h0 := h 0
      have h1 := h 1
      rw [(hM x).1] at h0
      rw [(hM x).2] at h1
      have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        apply hx
        funext i
        fin_cases i
        · exact hc.1
        · exact hc.2
      generalize x 0 = p at h0 h1 hx'
      generalize x 1 = q at h0 h1 hx'
      rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
      · rw [jump_nonneg _ _ _ hp] at h0
        rw [jump_nonneg _ _ _ hq] at h1
        left
        have hs : p + q ≠ 0 := by
          intro hs
          have h1' : p = 0 := by linarith
          have h2' : q = 0 := by linarith
          rcases hx' with h' | h'
          · exact h' h1'
          · exact h' h2'
        have h3 : (a - 1) * (p + q) = 0 := by linear_combination -h0 - h1
        rcases mul_eq_zero.mp h3 with h' | h'
        · linarith
        · exact absurd h' hs
      · rw [jump_nonneg _ _ _ hp] at h0
        rw [jump_nonpos _ _ _ hq] at h1
        right; right
        exact mixed a b p q hp hq hx' (by linarith) (by linarith)
      · rw [jump_nonpos _ _ _ hp] at h0
        rw [jump_nonneg _ _ _ hq] at h1
        right; right
        exact mixed a b q p hq hp hx'.symm (by linarith) (by linarith)
      · rw [jump_nonpos _ _ _ hp] at h0
        rw [jump_nonpos _ _ _ hq] at h1
        right; left
        have hs : p + q ≠ 0 := by
          intro hs
          have h1' : p = 0 := by linarith
          have h2' : q = 0 := by linarith
          rcases hx' with h' | h'
          · exact h' h1'
          · exact h' h2'
        have h3 : (b - 1) * (p + q) = 0 := by linear_combination -h0 - h1
        rcases mul_eq_zero.mp h3 with h' | h'
        · linarith
        · exact absurd h' hs
    · rintro (h | h | ⟨h1, h2⟩)
      · refine ⟨![1, 1], fun hz => by simpa using congrFun hz 0, fun i => ?_⟩
        fin_cases i
        · show dirichlet.mulVec ![1, 1] 0 = jump a b 1
          rw [(hM _).1, jump_nonneg _ _ _ zero_le_one, h]; norm_num
        · show dirichlet.mulVec ![1, 1] 1 = jump a b 1
          rw [(hM _).2, jump_nonneg _ _ _ zero_le_one, h]; norm_num
      · refine ⟨![-1, -1], fun hz => by simpa using congrFun hz 0, fun i => ?_⟩
        fin_cases i
        · show dirichlet.mulVec ![-1, -1] 0 = jump a b (-1)
          rw [(hM _).1, jump_nonpos _ _ _ (by norm_num), h]; norm_num
        · show dirichlet.mulVec ![-1, -1] 1 = jump a b (-1)
          rw [(hM _).2, jump_nonpos _ _ _ (by norm_num), h]; norm_num
      · refine ⟨![1, -(a - 2)], fun hz => by simpa using congrFun hz 0, fun i => ?_⟩
        fin_cases i
        · show dirichlet.mulVec ![1, -(a - 2)] 0 = jump a b 1
          rw [(hM _).1, jump_nonneg _ _ _ zero_le_one]
          simp
        · show dirichlet.mulVec ![1, -(a - 2)] 1 = jump a b (-(a - 2))
          rw [(hM _).2, jump_nonpos _ _ _ (by linarith)]
          simp
          linear_combination h2
