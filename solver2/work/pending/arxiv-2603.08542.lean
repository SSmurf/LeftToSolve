import OMAStatements.S_arxiv_2603_08542
import Mathlib

namespace OMA.Aux260308542
open OMA.S_arxiv_2603_08542

lemma card_diff (S T : Set ℤ) (hS : S.Finite) (hT : T.Finite) :
    (S.ncard : ℤ) - T.ncard = (S \ T).ncard - (T \ S).ncard := by
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S T hS
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S hT
  rw [Set.inter_comm] at h2
  have h1' : ((S ∩ T).ncard : ℤ) + (S \ T).ncard = S.ncard := by exact_mod_cast h1
  have h2' : ((S ∩ T).ncard : ℤ) + (T \ S).ncard = T.ncard := by exact_mod_cast h2
  linarith

lemma step (π : ℤ → ℤ) (hπ : Function.Bijective π) (hL : ∀ a, (leftSet π a).Finite)
    (hR : ∀ a, (rightSet π a).Finite) (a : ℤ) :
    (L π (a + 1) : ℤ) - R π (a + 1) = (L π a : ℤ) - R π a := by
  obtain ⟨j, hj⟩ := hπ.2 (a + 1)
  have hinj : ∀ i, π i = a + 1 ↔ i = j :=
    fun i => ⟨fun h => hπ.1 (h.trans hj.symm), fun h => h ▸ hj⟩
  have e1 : leftSet π (a + 1) \ leftSet π a = if a + 1 < π (a + 1) then {a + 1} else ∅ := by
    ext i
    have hi := hinj i
    by_cases hic : i = a + 1
    · have hπi : π i = π (a + 1) := by rw [hic]
      split_ifs with h <;>
        simp only [leftSet, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
    · split_ifs with h <;>
        simp only [leftSet, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
  have e2 : leftSet π a \ leftSet π (a + 1) = if j ≤ a then {j} else ∅ := by
    ext i
    have hi := hinj i
    split_ifs with h <;>
      simp only [leftSet, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
  have e3 : rightSet π (a + 1) \ rightSet π a = if a + 1 < j then {j} else ∅ := by
    ext i
    have hi := hinj i
    split_ifs with h <;>
      simp only [rightSet, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
  have e4 : rightSet π a \ rightSet π (a + 1) = if π (a + 1) ≤ a then {a + 1} else ∅ := by
    ext i
    have hi := hinj i
    by_cases hic : i = a + 1
    · have hπi : π i = π (a + 1) := by rw [hic]
      split_ifs with h <;>
        simp only [rightSet, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
    · split_ifs with h <;>
        simp only [rightSet, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false] <;>
        (constructor <;> intro hh <;> first | omega | exact hh.elim)
  have hA := card_diff (leftSet π (a + 1)) (leftSet π a) (hL _) (hL _)
  have hB := card_diff (rightSet π (a + 1)) (rightSet π a) (hR _) (hR _)
  rw [e1, e2] at hA
  rw [e3, e4] at hB
  have hc := hinj (a + 1)
  unfold L R
  split_ifs at hA hB <;>
    simp only [Set.ncard_singleton, Set.ncard_empty, Nat.cast_one, Nat.cast_zero] at hA hB <;>
    omega

end OMA.Aux260308542

open OMA.S_arxiv_2603_08542 OMA.Aux260308542 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542.main := by
  intro π hπ hL hR
  have hstep := step π hπ hL hR
  have h0 : ∀ a : ℤ, (L π a : ℤ) - (R π a : ℤ) = (L π 0 : ℤ) - (R π 0 : ℤ) := by
    intro a
    induction a using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih =>
      have h1 := hstep (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at h1
      rw [← h1, ih]
  intro a b
  rw [h0 a, h0 b]
