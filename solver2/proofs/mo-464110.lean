import OMAStatements.S_mo_464110
import Mathlib

namespace OMA.Aux464110

open OMA.S_mo_464110 Matrix

lemma fmax (x y : ℝ) : (x + y + |x - y|) / 2 = max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

lemma fold_max (l : List ℝ) : ∀ init : ℝ,
    (l.foldl (fun x y => (x + y + |x - y|) / 2) init = init ∨
      l.foldl (fun x y => (x + y + |x - y|) / 2) init ∈ l) ∧
    init ≤ l.foldl (fun x y => (x + y + |x - y|) / 2) init ∧
    ∀ y ∈ l, y ≤ l.foldl (fun x y => (x + y + |x - y|) / 2) init := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    rw [List.foldl_cons, fmax]
    obtain ⟨h1, h2, h3⟩ := ih (max init a)
    refine ⟨?_, (le_max_left _ _).trans h2, ?_⟩
    · rcases h1 with h1 | h1
      · rcases max_choice init a with hc | hc
        · left; rw [h1, hc]
        · right; rw [h1, hc]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h1
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (le_max_right _ _).trans h2
      · exact h3 y hy

lemma tr_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    trace (A * selector s * B * selector s) = score A B s := by
  unfold score selector
  have entry : ∀ i, (A * diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) * B *
      diagonal (fun i => if i ∈ s then (1 : ℝ) else 0)) i i =
      if i ∈ s then ∑ j ∈ s, A i j * B j i else 0 := by
    intro i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hj : ∀ j, (A * diagonal (fun i => if i ∈ s then (1 : ℝ) else 0)) i j * B j i =
        if j ∈ s then A i j * B j i else 0 := by
      intro j
      rw [Matrix.mul_diagonal]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_ite_mem, Finset.univ_inter]
    split_ifs <;> simp
  show ∑ i, (A * diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) * B *
      diagonal (fun i => if i ∈ s then (1 : ℝ) else 0)) i i = _
  rw [Finset.sum_congr rfl (fun i _ => entry i), Finset.sum_ite_mem, Finset.univ_inter]

end OMA.Aux464110

open OMA.Aux464110 OMA.S_mo_464110 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_464110.main := by
  intro n m _ A B _ _ initial hinit
  obtain ⟨h1, h2, h3⟩ := fold_max
    ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map (score A B))
    (score A B initial)
  constructor
  · rcases h1 with h1 | h1
    · exact ⟨initial, hinit, by rw [tr_eq]; exact h1⟩
    · obtain ⟨s, hs, hsv⟩ := List.mem_map.mp h1
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hs
      exact ⟨s, hs.2, by rw [tr_eq]; exact hsv.symm⟩
  · rintro r ⟨s, hs, rfl⟩
    rw [tr_eq]
    apply h3
    apply List.mem_map.mpr
    exact ⟨s, by rw [Finset.mem_toList, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hs⟩, rfl⟩
