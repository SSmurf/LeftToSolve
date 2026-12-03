import OMAStatements.S_mo_122546
import Mathlib

namespace OMA.S_mo_122546.Proof

def A : NFA Unit Unit where
  step _ _ := Set.univ
  start := Set.univ
  accept := Set.univ

def B : NFA Unit Bool where
  step s _ := if s = false then Set.univ else ∅
  start := Set.univ
  accept := {true}

theorem evalB (x : List Unit) : B.eval x = Set.univ := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [NFA.eval_append_singleton, ih]
    ext s
    simp only [NFA.stepSet, Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨false, trivial, by simp [B]⟩

end OMA.S_mo_122546.Proof

open OMA.S_mo_122546.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_122546.main := by
  refine ⟨Unit, Unit, Bool, inferInstance, inferInstance, inferInstance, A, B, ?_, ?_⟩
  · intro x _
    refine ⟨true, rfl, ?_⟩
    rw [evalB]
    trivial
  · intro h
    obtain ⟨r, -, hstep, hacc⟩ := h (fun _ => ()) ⟨fun _ => (), trivial, fun _ => trivial, fun N => ⟨N, le_refl _, trivial⟩⟩
    obtain ⟨n, -, hn⟩ := hacc 0
    have h1 := hstep n
    have h2 : r n = true := hn
    rw [h2] at h1
    simp [B] at h1
