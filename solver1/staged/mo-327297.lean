import OMAStatements.S_mo_327297

namespace P327297

open OMA.S_mo_327297

/-- A six-vertex graph: one edge deletion-contraction step makes both children chordal,
while no single addition-identification step does. -/
def E : Adj 6 := fun a b =>
  [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4)].contains
    (min a.val b.val, max a.val b.val)

theorem symm : ∀ a b, E a b = E b a := by decide +kernel

theorem irrefl : ∀ a, E a a = false := by decide +kernel

theorem dc : within false 1 ⟨List.finRange 6, E⟩ = true := by decide +kernel

theorem ai : within true 1 ⟨List.finRange 6, E⟩ = false := by decide +kernel

end P327297

theorem OMA.solution : type_of% @OMA.S_mo_327297.main :=
  ⟨6, 1, P327297.E, P327297.symm, P327297.irrefl, P327297.dc, P327297.ai⟩
