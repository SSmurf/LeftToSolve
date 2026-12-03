import OMAStatements.S_mo_447455
import Mathlib

namespace OMA.S_mo_447455.Proof

open OMA.S_mo_447455

theorem alpha_eq (m : ℚ) (hm : m + 1 ≠ 0) : alpha m = m ^ 2 - m + 1 := by
  unfold alpha
  rw [div_eq_iff hm]
  ring

end OMA.S_mo_447455.Proof

open OMA.S_mo_447455 OMA.S_mo_447455.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have hn : (0:ℚ) ≤ n := Nat.cast_nonneg n
  refine ⟨?_, ?_, ?_⟩
  · rw [alpha_eq _ (by linarith), alpha_eq _ (by linarith), alpha_eq _ (by linarith)]
    ring
  · unfold beta
    ring
  · unfold gamma
    ring
