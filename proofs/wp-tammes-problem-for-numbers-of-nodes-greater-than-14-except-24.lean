import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

noncomputable def tc : ℝ := Real.sqrt 2 / 2

lemma tc_sq : tc ^ 2 = 1 / 2 := by
  unfold tc
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma tc_pos : 0 < tc := by
  unfold tc
  positivity

lemma tc_gt : 1 / 2 < tc := by nlinarith [tc_sq, tc_pos]

lemma tc_lt : tc < 1 := by nlinarith [tc_sq, tc_pos]

lemma sqrt2_eq : Real.sqrt 2 = 2 * tc := by
  unfold tc
  ring

def U : Fin 18 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
    (1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
    (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
    (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]

def idot (a b : ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

lemma U_norm : ∀ i : Fin 18, idot (U i) (U i) = (if i.val < 6 then 1 else 2) := by decide

lemma U_sep : ∀ i j : Fin 18, i ≠ j →
    idot (U i) (U j) ≤ (if i.val < 6 ∧ j.val < 6 then 0 else 1) := by decide

noncomputable def sc (i : Fin 18) : ℝ := if i.val < 6 then 1 else tc

noncomputable def pts (i : Fin 18) : Point :=
  (sc i * ((U i).1 : ℝ), sc i * ((U i).2.1 : ℝ), sc i * ((U i).2.2 : ℝ))

lemma dot_pts (i j : Fin 18) : dot (pts i) (pts j) = sc i * sc j * (idot (U i) (U j) : ℝ) := by
  simp only [dot, pts, idot]
  push_cast
  ring

lemma chord_pts (i j : Fin 18) : chordSq (pts i) (pts j) =
    dot (pts i) (pts i) + dot (pts j) (pts j) - 2 * dot (pts i) (pts j) := by
  simp only [chordSq, dot]
  ring

lemma pts_unit (i : Fin 18) : dot (pts i) (pts i) = 1 := by
  rw [dot_pts, U_norm]
  unfold sc
  split_ifs <;> push_cast <;> nlinarith [tc_sq]

lemma pts_sep (i j : Fin 18) (hij : i ≠ j) : 2 - 2 * tc ≤ chordSq (pts i) (pts j) := by
  rw [chord_pts, pts_unit, pts_unit, dot_pts]
  have h := U_sep i j hij
  have hr : ((idot (U i) (U j) : ℤ) : ℝ) ≤ ((if i.val < 6 ∧ j.val < 6 then 0 else 1 : ℤ) : ℝ) := by
    exact_mod_cast h
  unfold sc
  by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;> simp only [hi, hj, and_self, and_true, and_false, true_and, false_and, if_true, if_false] at hr ⊢ <;> push_cast at hr ⊢ <;> nlinarith [tc_sq, tc_pos, tc_gt, tc_lt]

theorem OMA.solution : type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  have hinj : Function.Injective pts := by
    intro i j h
    by_contra hij
    have h1 := pts_sep i j hij
    rw [h] at h1
    simp [chordSq] at h1
    linarith [tc_lt]
  refine ⟨Finset.univ.map ⟨pts, hinj⟩, by simp, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ha
    obtain ⟨i, rfl⟩ := ha
    exact pts_unit i
  · intro a ha b hb hab
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    rw [sqrt2_eq]
    exact pts_sep i j (fun h => hab (h ▸ rfl))
