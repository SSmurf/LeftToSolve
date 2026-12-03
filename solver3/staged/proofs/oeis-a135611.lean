import OMAStatements.S_oeis_a135611
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135611.main) := by
  intro h
  have h2 : (1.4142 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h3 : (1.732 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hpi := Real.pi_lt_d4
  linarith
