import OMAStatements.S_mo_471673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  intro a b r f hab hf hr
  have hcont : ContinuousOn (fun x : ℝ => (!₂[x, f x] : EuclideanSpace ℝ (Fin 2)))
      (Set.Icc a b) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact continuousOn_id
    · exact hf
  have hK := (isCompact_Icc (a := a) (b := b)).image_of_continuousOn hcont
  obtain ⟨t, hts, htf, hcov⟩ := hK.finite_cover_balls hr
  refine ⟨htf.toFinset, fun x hx => ?_⟩
  have hmem := hcov (Set.mem_image_of_mem _ hx)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
  obtain ⟨c, hc, hd⟩ := hmem
  exact ⟨c, htf.mem_toFinset.mpr hc, hd.le⟩
