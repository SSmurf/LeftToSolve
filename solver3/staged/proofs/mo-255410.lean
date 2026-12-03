import OMAStatements.S_mo_255410
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_255410.main := by
  intro n b s hconv hsymm hvol
  have hfund := ZSpan.isAddFundamentalDomain b (volume : Measure (Fin n → ℝ))
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (μ := (volume : Measure (Fin n → ℝ))) (L := (Submodule.span ℤ (Set.range b)).toAddSubgroup)
    hfund hsymm hconv (by
      rw [ZSpan.volume_fundamentalDomain, Module.finrank_fin_fun]
      exact hvol)
  refine ⟨x, x.2, ?_, hxs⟩
  intro h
  exact hx0 (Subtype.ext h)
