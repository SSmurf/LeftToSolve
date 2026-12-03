import OMAStatements.S_oeis_a007508
import Mathlib

open OMA.S_oeis_a007508 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007508.main :=
  ⟨fun n => TwinPrimePairsBelow n.1, fun _ => rfl, fun _ hb => funext hb⟩
