import OMAStatements.S_mo_342160
import Mathlib

namespace OMA.Aux342160
open OMA.S_mo_342160 MeasureTheory

lemma cost_add {n : ℕ} (c z : Fin n → ℝ) (s : Finset (Fin n)) :
    cost (c + z) s = cost c s + cost z s := by
  simp [cost, Finset.sum_add_distrib]

lemma meas_cost {n : ℕ} (s : Finset (Fin n)) : Measurable (fun z : Fin n → ℝ => cost z s) := by
  unfold cost
  exact Finset.measurable_sum _ (fun e _ => measurable_pi_apply e)

end OMA.Aux342160

open OMA.S_mo_342160 OMA.Aux342160 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_342160.main := by
  intro n F s c μ hμ hopt
  constructor
  · have hset : {z | ¬ optimal F s (c + z)}
        = (⋂ t ∈ F, {z : Fin n → ℝ | cost z s - cost z t ≤ cost c t - cost c s})ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, optimal, cost_add]
      constructor
      · intro h h'
        exact h ⟨hopt.1, fun t ht => by linarith [h' t ht]⟩
      · intro h h'
        exact h (fun t ht => by linarith [h'.2 t ht])
    rw [hset, prob_compl_eq_one_sub]
    exact Finset.measurableSet_biInter F
      (fun t _ => measurableSet_le ((meas_cost s).sub (meas_cost t)) measurable_const)
  · have hset : {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)}
        = (⋂ t ∈ F.erase s, {z : Fin n → ℝ | cost z s - cost z t < cost c t - cost c s})ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, Finset.mem_erase, optimal,
        cost_add]
      constructor
      · rintro ⟨t, htF, hts, -, hmin⟩ h'
        have h1 := h' t ⟨hts, htF⟩
        have h2 := hmin s hopt.1
        linarith
      · intro h
        rw [not_forall] at h
        obtain ⟨t, h⟩ := h
        rw [Classical.not_imp] at h
        obtain ⟨⟨hts, htF⟩, hle⟩ := h
        rw [not_lt] at hle
        obtain ⟨m, hmF, hmin⟩ := Finset.exists_min_image F (fun u => cost c u + cost z u)
          ⟨s, hopt.1⟩
        by_cases hms : m = s
        · refine ⟨t, htF, hts, htF, fun u hu => ?_⟩
          have h3 := hmin u hu
          rw [hms] at h3
          linarith
        · exact ⟨m, hmF, hms, hmF, hmin⟩
    rw [hset, prob_compl_eq_one_sub]
    exact Finset.measurableSet_biInter (F.erase s)
      (fun t _ => measurableSet_lt ((meas_cost s).sub (meas_cost t)) measurable_const)
