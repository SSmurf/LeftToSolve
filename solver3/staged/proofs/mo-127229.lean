import OMAStatements.S_mo_127229
import Mathlib

open OMA.S_mo_127229 in
theorem OMA.solution : type_of% @OMA.S_mo_127229.main := by
  intro V _ G k c hk _ hc hG S hS
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.1 hcon
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
  have h1 : CycAdj k i j := by
    by_contra h
    exact hS _ hi _ hj ((hG i j hij).2 h)
  have h2 : CycAdj k i l := by
    by_contra h
    exact hS _ hi _ hl ((hG i l hil).2 h)
  have h3 : CycAdj k j l := by
    by_contra h
    exact hS _ hj _ hl ((hG j l hjl).2 h)
  unfold CycAdj at h1 h2 h3
  have e1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have e2 : (i : ℕ) ≠ l := fun h => hil (Fin.ext h)
  have e3 : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
  have := i.isLt
  have := j.isLt
  have := l.isLt
  omega
