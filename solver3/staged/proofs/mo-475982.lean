import OMAStatements.S_mo_475982
import Mathlib

open OMA.S_mo_475982 in
theorem OMA.solution : type_of% @OMA.S_mo_475982.main := by
  intro X _ x r hr
  constructor
  · intro hd
    refine ⟨(2*r - Metric.diam (Metric.ball x r))/4, by linarith, ?_⟩
    intro y z hy1 hy2 hz1 hz2
    have hyz : dist y z ≤ Metric.diam (Metric.ball x r) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_ball (Metric.mem_ball'.2 hy2)
        (Metric.mem_ball'.2 hz2)
    unfold gromovProduct
    linarith
  · rintro ⟨ε, hε, h⟩
    have hεr : ε ≤ r := by
      by_contra hlt
      push Not at hlt
      have h0 := h x x (by rw [dist_self]; linarith) (by rw [dist_self]; exact hr)
        (by rw [dist_self]; linarith) (by rw [dist_self]; exact hr)
      unfold gromovProduct at h0
      simp only [dist_self] at h0
      linarith
    have hle : Metric.diam (Metric.ball x r) ≤ 2*r - ε := by
      apply Metric.diam_le_of_forall_dist_le (by linarith)
      intro y hy z hz
      rw [Metric.mem_ball'] at hy hz
      by_cases h1 : r - ε < dist x y
      · by_cases h2 : r - ε < dist x z
        · have h3 := h y z h1 hy h2 hz
          unfold gromovProduct at h3
          linarith
        · have h3 := dist_triangle y x z
          rw [dist_comm y x] at h3
          linarith
      · have h3 := dist_triangle y x z
        rw [dist_comm y x] at h3
        linarith
    linarith
