import OMAStatements.S_oeis_a298819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a298819.main := by
  intro k h1 h2
  interval_cases k <;> decide
