import OMAStatements.S_oeis_a138349
import Mathlib

open OMA.S_oeis_a138349 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  constructor
  · unfold a
    rw [if_neg (by omega)]
  · unfold a
    have h1 : 2 * n % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    rw [if_pos h1, h2, catalan_eq_centralBinom_div, catalan_eq_centralBinom_div,
      catalan_eq_centralBinom_div]
