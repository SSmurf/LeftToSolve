import OMAStatements.S_mo_211522
import Mathlib

namespace OMA.Aux211522
open OMA.S_mo_211522

/-- One vertex with one loop labelled by the single generator. -/
def Γ0 : LGraph 1 where
  V := Unit
  E := Unit
  src := fun _ => ()
  tgt := fun _ => ()
  lab := fun _ => 0

def c0 : List (Γ0.E × Bool) := [((), true)]

lemma c0_cycle : Γ0.IsCycle c0 := by
  refine ⟨by simp [c0], List.nodup_singleton _, List.nodup_singleton _, ?_, rfl⟩
  first
    | exact List.chain'_singleton _
    | exact List.isChain_singleton _

lemma c0_label : Γ0.label c0 = FreeGroup.of 0 := by
  simp [c0, LGraph.label, Γ0]

end OMA.Aux211522

open OMA.S_mo_211522 OMA.Aux211522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro H
  have h := H 1 0 (fun i => i.elim0) Γ0 (fun i => i.elim0) {c0}
    (fun c hc => by rw [Set.mem_singleton_iff] at hc; rw [hc]; exact c0_cycle)
    (fun e => ⟨c0, rfl, List.mem_singleton.mpr rfl⟩)
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.normalClosure (Γ0.label '' {c0}) :=
    Subgroup.subset_normalClosure ⟨c0, rfl, c0_label⟩
  rw [h] at hmem
  have hr : Set.range (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 1))) = ∅ := Set.range_eq_empty _
  rw [hr, Subgroup.normalClosure_empty, Subgroup.mem_bot] at hmem
  exact FreeGroup.of_ne_one _ hmem
