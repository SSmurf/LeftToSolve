import OMAStatements.S_arxiv_2311_17734
import Mathlib

namespace OMA.Aux231117734

noncomputable def vec (k : ℕ) (p : Fin k × Bool) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (fun j : Fin (k + 1) =>
    Fin.cases (1 / Real.sqrt 3)
      (fun j' => if j' = p.1 then (if p.2 then 1 else -1) * Real.sqrt (2 / 3) else 0) j)

lemma inner_vec (k : ℕ) (p q : Fin k × Bool) :
    inner ℝ (vec k p) (vec k q) =
      if p = q then 1 else if p.1 = q.1 then -1 / 3 else 1 / 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
    rw [div_mul_div_comm, h3]; norm_num
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  simp only [vec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, star_trivial, Prod.mk.injEq]
  clear h3
  generalize (1 / Real.sqrt 3) = s at h3' ⊢
  generalize Real.sqrt (2 / 3) = t at h23 ⊢
  by_cases hij : i = j
  · subst hij
    simp only [true_and, if_true]
    rw [Finset.sum_eq_single i (by intro x _ hx; simp [hx]) (by simp)]
    simp only [if_true]
    cases b <;> cases c <;> simp <;> linarith [h3', h23]
  · simp only [hij, false_and, if_false]
    rw [Finset.sum_eq_zero]
    · linarith [h3']
    · intro x _
      by_cases hx : x = i
      · subst hx; simp [hij]
      · simp [hx]

end OMA.Aux231117734

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17734.main := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  classical
  have hinj : Function.Injective (OMA.Aux231117734.vec k) := by
    intro p q hpq
    by_contra hne
    have h1 := OMA.Aux231117734.inner_vec k p p
    have h2 := OMA.Aux231117734.inner_vec k p q
    rw [← hpq] at h2
    rw [h1] at h2
    simp only [if_true, if_neg hne] at h2
    split_ifs at h2 <;> norm_num at h2
  refine ⟨Finset.univ.image (OMA.Aux231117734.vec k), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp [mul_comm]
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    have h1 := OMA.Aux231117734.inner_vec k p p
    simp only [if_true] at h1
    rw [real_inner_self_eq_norm_sq] at h1
    have hn := norm_nonneg (OMA.Aux231117734.vec k p)
    nlinarith
  · intro x hx y hy hxy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    have hne : p ≠ q := fun h => hxy (by rw [h])
    rw [OMA.Aux231117734.inner_vec, if_neg hne]
    split_ifs
    · right; rfl
    · left; rfl
