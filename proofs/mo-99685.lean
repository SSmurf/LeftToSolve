import OMAStatements.S_mo_99685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99685.main := by
  intro X _
  constructor
  · intro hX e he
    have hval : ∀ x, e x = 0 ∨ e x = 1 := by
      intro x
      have h := congrArg (fun f : C(X, ℝ) => f x) he
      simp only [ContinuousMap.mul_apply] at h
      have h2 : e x * (e x - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hcl : IsClopen {x | e x = 1} := by
      refine ⟨isClosed_eq e.continuous continuous_const, ?_⟩
      have hset : {x | e x = 1} = e ⁻¹' Set.Ioi (1 / 2) := by
        ext x
        show e x = 1 ↔ (1 / 2 : ℝ) < e x
        constructor
        · intro h
          rw [h]
          norm_num
        · intro h
          rcases hval x with h0 | h1
          · rw [h0] at h
            norm_num at h
          · exact h1
      rw [hset]
      exact isOpen_Ioi.preimage e.continuous
    rcases isClopen_iff.mp hcl with h | h
    · left
      ext x
      have hx : x ∉ {x | e x = 1} := by
        rw [h]
        exact Set.notMem_empty x
      rcases hval x with h0 | h1
      · simpa using h0
      · exact absurd h1 hx
    · right
      ext x
      have hx : x ∈ {x | e x = 1} := by
        rw [h]
        exact Set.mem_univ x
      simpa using hx
  · intro h
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    have hcont : Continuous (s.indicator (fun _ : X => (1 : ℝ))) := by
      refine continuous_indicator (fun a ha => ?_) continuous_const.continuousOn
      rw [frontier, hs.1.closure_eq, hs.2.interior_eq, Set.diff_self] at ha
      exact absurd ha (Set.notMem_empty a)
    obtain ⟨e, he⟩ : ∃ e : C(X, ℝ), ∀ x, e x = s.indicator (fun _ : X => (1 : ℝ)) x :=
      ⟨⟨_, hcont⟩, fun x => rfl⟩
    have hee : e * e = e := by
      ext x
      rw [ContinuousMap.mul_apply, he]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem hx]
        ring
    rcases h e hee with h0 | h1
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h2 := congrArg (fun f : C(X, ℝ) => f x) h0
      simp only [he, Set.indicator_of_mem hx, ContinuousMap.zero_apply] at h2
      exact one_ne_zero h2
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have h2 := congrArg (fun f : C(X, ℝ) => f x) h1
      simp only [he, Set.indicator_of_notMem hx, ContinuousMap.one_apply] at h2
      exact zero_ne_one h2
