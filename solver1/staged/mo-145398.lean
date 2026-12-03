import OMAStatements.S_mo_145398

namespace P145398

open MeasureTheory

theorem pair (μ : Measure (Fin 4)) (i j : Fin 4) (h : i ≠ j) : μ {i, j} = μ {i} + μ {j} := by
  rw [Set.insert_eq, measure_union (Set.disjoint_singleton.2 h) (measurableSet_singleton j)]

theorem key (a b c a' b' c' : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (ha' : a' ≠ ⊤)
    (hb' : b' ≠ ⊤) (hc' : c' ≠ ⊤) (h1 : a + b = a' + b') (h2 : a + c = a' + c')
    (h3 : b + c = b' + c') : a = a' := by
  have e1 := congrArg ENNReal.toReal h1
  have e2 := congrArg ENNReal.toReal h2
  have e3 := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_add ha' hb'] at e1
  rw [ENNReal.toReal_add ha hc, ENNReal.toReal_add ha' hc'] at e2
  rw [ENNReal.toReal_add hb hc, ENNReal.toReal_add hb' hc'] at e3
  exact (ENNReal.toReal_eq_toReal_iff' ha ha').1 (by linarith)

end P145398

open MeasureTheory P145398 in
/-- Agreement of two probability measures is closed under complements and disjoint countable
unions; on four points, the six pair values determine every singleton. -/
theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  refine ⟨fun Ω _ μ ν _ _ => ?_, fun μ ν _ _ h => ?_⟩
  · refine ⟨{ Has := fun A => MeasurableSet A ∧ μ A = ν A
              has_empty := ⟨MeasurableSet.empty, by simp⟩
              has_compl := fun {a} h => ⟨h.1.compl, by
                rw [prob_compl_eq_one_sub h.1, prob_compl_eq_one_sub h.1, h.2]⟩
              has_iUnion_nat := fun {f} hd h => ⟨MeasurableSet.iUnion fun i => (h i).1, by
                rw [measure_iUnion hd (fun i => (h i).1), measure_iUnion hd (fun i => (h i).1)]
                exact tsum_congr fun i => (h i).2⟩ }, fun A => Iff.rfl⟩
  · have hp : ∀ i j : Fin 4, i ≠ j → μ {i} + μ {j} = ν {i} + ν {j} := by
      intro i j hij
      rw [← pair μ i j hij, ← pair ν i j hij]
      exact h _ (Or.inr (Or.inr (Set.ncard_pair hij)))
    have aux : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → μ {i} = ν {i} :=
      fun i j k hij hik hjk => key _ _ _ _ _ _ (measure_ne_top _ _) (measure_ne_top _ _)
        (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _) (measure_ne_top _ _)
        (hp i j hij) (hp i k hik) (hp j k hjk)
    refine Measure.ext_of_singleton fun i => ?_
    fin_cases i
    · exact aux 0 1 2 (by decide) (by decide) (by decide)
    · exact aux 1 0 2 (by decide) (by decide) (by decide)
    · exact aux 2 0 1 (by decide) (by decide) (by decide)
    · exact aux 3 0 1 (by decide) (by decide) (by decide)
