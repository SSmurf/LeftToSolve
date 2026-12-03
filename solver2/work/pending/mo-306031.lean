import OMAStatements.S_mo_306031
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306031.main) := by
  rintro ⟨θ, hnat, hunit, hmul⟩
  have hL : θ Bool ({true, false} : Multiset Bool) = [] := by
    have h := hnat Bool Bool not ({true, false} : Multiset Bool)
    have hm : ({true, false} : Multiset Bool).map not = {true, false} := by decide
    rw [hm] at h
    cases hl : θ Bool ({true, false} : Multiset Bool) with
    | nil => rfl
    | cons b l =>
      rw [hl] at h
      simp only [List.map_cons, List.cons.injEq] at h
      cases b <;> simp at h
  have h1 := hnat Bool (Multiset Unit) (fun b => if b then 0 else {()}) {true, false}
  rw [hL] at h1
  have h2 := hmul Unit
    (({true, false} : Multiset Bool).map (fun b => if b then (0 : Multiset Unit) else {()}))
  rw [h1] at h2
  have hj : (({true, false} : Multiset Bool).map
      (fun b => if b then (0 : Multiset Unit) else {()})).join = {()} := by decide
  rw [hj, hunit] at h2
  simp at h2
