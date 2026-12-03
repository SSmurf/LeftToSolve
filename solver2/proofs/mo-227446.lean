import OMAStatements.S_mo_227446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227446.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W G H f
    constructor
    · constructor
      · intro h
        refine ⟨fun c => c.lift (fun v => H.connectedComponentMk (f v)) ?_, ?_⟩
        · intro v w p _
          exact SimpleGraph.ConnectedComponent.sound (h v w ⟨p⟩)
        · intro v; rfl
      · rintro ⟨g, hg⟩ u v huv
        have := congrArg g (SimpleGraph.ConnectedComponent.sound huv)
        rw [hg, hg] at this
        exact SimpleGraph.ConnectedComponent.exact this
    · constructor
      · intro h
        refine ⟨fun c => c.lift (fun v => H.connectedComponentMk (f v)) ?_, ?_, ?_⟩
        · intro v w p _
          exact SimpleGraph.ConnectedComponent.sound ((h v w).mp ⟨p⟩)
        · intro v; rfl
        · intro c c' hcc
          induction c using SimpleGraph.ConnectedComponent.ind with | _ v
          induction c' using SimpleGraph.ConnectedComponent.ind with | _ w
          exact SimpleGraph.ConnectedComponent.sound
            ((h v w).mpr (SimpleGraph.ConnectedComponent.exact hcc))
      · rintro ⟨g, hg, hinj⟩ u v
        constructor
        · intro huv
          have := congrArg g (SimpleGraph.ConnectedComponent.sound huv)
          rw [hg, hg] at this
          exact SimpleGraph.ConnectedComponent.exact this
        · intro h
          have : g (G.connectedComponentMk u) = g (G.connectedComponentMk v) := by
            rw [hg, hg]; exact SimpleGraph.ConnectedComponent.sound h
          exact SimpleGraph.ConnectedComponent.exact (hinj this)
  · intro n
    refine ⟨fun v i => if v i = 0 then 0 else Real.exp (v i), ?_, ?_⟩
    · intro u v h
      funext i
      have hi := congrFun h i
      simp only at hi
      by_cases hu : u i = 0 <;> by_cases hv : v i = 0
      · rw [hu, hv]
      · rw [if_pos hu, if_neg hv] at hi; exact absurd hi.symm (Real.exp_pos _).ne'
      · rw [if_neg hu, if_pos hv] at hi; exact absurd hi (Real.exp_pos _).ne'
      · rw [if_neg hu, if_neg hv] at hi; exact Real.exp_injective hi
    · intro u v
      simp only [dotProduct]
      rw [Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_eq_zero_iff_of_nonneg]
      · refine forall_congr' fun i => imp_congr Iff.rfl ?_
        by_cases hu : u i = 0 <;> by_cases hv : v i = 0 <;> simp [hu, hv, Real.exp_ne_zero]
      · intro i _; positivity
      · intro i _; split_ifs <;> positivity
  · intro n
    constructor
    · rintro ⟨T, hT⟩
      by_contra hn
      rw [not_le] at hn
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      obtain ⟨e0, he0⟩ : ∃ e : Fin n → ℝ, e = Pi.single i0 1 := ⟨_, rfl⟩
      obtain ⟨e1, he1⟩ : ∃ e : Fin n → ℝ, e = Pi.single i1 1 := ⟨_, rfl⟩
      have e00 : e0 i0 = 1 := by rw [he0]; simp
      have e01 : e0 i1 = 0 := by rw [he0]; simp [h01.symm]
      have e10 : e1 i0 = 0 := by rw [he1]; simp [h01]
      have e11 : e1 i1 = 1 := by rw [he1]; simp
      have horth : dotProduct (T e0) (T e1) = 0 := by
        rw [hT e1 e0]
        apply Finset.sum_eq_zero
        intro i _
        by_cases h : i = i0
        · rw [h, e10]; simp
        · rw [he0]; simp [h]
      have hposg : ∀ (e : Fin n → ℝ) (j : Fin n), e j = 1 → 0 < dotProduct (T e) (T e) := by
        intro e j hj
        have hne : dotProduct (T e) (T e) ≠ 0 := by
          rw [Ne, hT]
          intro h
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h j
            (Finset.mem_univ _)
          rw [hj] at this
          norm_num at this
        have hnn : 0 ≤ dotProduct (T e) (T e) := by
          simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      have hA := hposg e0 i0 e00
      have hB := hposg e1 i1 e11
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = dotProduct (T e0) (T e0) / dotProduct (T e1) (T e1) := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; exact div_pos hA hB
      have hz : dotProduct (T (e0 - t • e1)) (T (e0 + e1)) = 0 := by
        rw [map_sub, map_add, map_smul]
        simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, smul_eq_mul]
        rw [horth, dotProduct_comm (T e1) (T e0), horth, ht]
        field_simp
        ring
      have hsum := (hT (e0 + e1) (e0 - t • e1)).mp hz
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hsum i0
        (Finset.mem_univ _)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e00, e10] at this
      norm_num at this
    · intro hn
      interval_cases n
      · refine ⟨0, ?_⟩
        intro u v
        simp [dotProduct]
      · refine ⟨LinearMap.id, ?_⟩
        intro u v
        simp [dotProduct, mul_comm]
