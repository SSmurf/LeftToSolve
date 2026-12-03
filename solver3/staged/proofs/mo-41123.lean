import OMAStatements.S_mo_41123
import Mathlib

open OMA.S_mo_41123 in
theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E ⟨i0⟩ hcard hint
  have pair : ∀ i, ∃ x y, x ≠ y ∧ ∀ z, z ∈ E i ↔ z = x ∨ z = y := by
    intro i
    obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.1 (hcard i)
    exact ⟨x, y, hxy, fun z => by rw [h]; simp⟩
  have meet : ∀ i j, ∃ z, z ∈ E i ∧ z ∈ E j := by
    intro i j
    obtain ⟨z, hz⟩ := hint i j
    exact ⟨z, Finset.mem_inter.1 hz⟩
  obtain ⟨a, b, hab, h0⟩ := pair i0
  by_cases ha : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hb⟩
  right
  push Not at ha hb
  obtain ⟨j, hj⟩ := ha
  obtain ⟨k, hk⟩ := hb
  obtain ⟨c, hcj, hck⟩ := meet j k
  obtain ⟨z1, hz1, hz1'⟩ := meet j i0
  obtain ⟨z2, hz2, hz2'⟩ := meet k i0
  obtain ⟨xj, yj, hxyj, hEj⟩ := pair j
  obtain ⟨xk, yk, hxyk, hEk⟩ := pair k
  refine ⟨a, b, c, fun i z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨xi, yi, hxyi, hEi⟩ := pair i
  obtain ⟨w0, hw0, hw0'⟩ := meet i i0
  obtain ⟨w1, hw1, hw1'⟩ := meet i j
  obtain ⟨w2, hw2, hw2'⟩ := meet i k
  grind
