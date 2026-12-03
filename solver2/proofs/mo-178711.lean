import OMAStatements.S_mo_178711
import Mathlib

open OMA.S_mo_178711 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro H
  have hval : ∀ y : Fin 2 → ℝ, value 2 1 y = 2 := by
    intro y
    unfold value
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS.2
      rw [Finset.prod_singleton, Finset.filter_eq_empty_iff.mpr (fun j hj => by
        rw [Finset.mem_singleton] at hj
        rw [hj]
        exact lt_irrefl a), Finset.prod_empty]
  obtain ⟨x, hxdef⟩ : ∃ x : Fin 2 → ℝ, x = fun i => (i.val : ℝ) := ⟨_, rfl⟩
  have hadm : admissible 2 x := by
    rw [hxdef]
    refine ⟨fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
    · show ((i.val : ℕ) : ℝ) ≤ (j.val : ℝ)
      exact Nat.cast_le.mpr hij
    · positivity
    · have := i.isLt
      show ((i.val : ℕ) : ℝ) ≤ 1
      exact_mod_cast (by omega : i.val ≤ 1)
  have h := H 2 1 le_rfl (by norm_num) x hadm (fun y _ => by rw [hval, hval])
  have hinj : Function.Injective x := by
    rw [hxdef]
    intro i j hij
    exact Fin.val_injective (Nat.cast_injective hij)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  omega
