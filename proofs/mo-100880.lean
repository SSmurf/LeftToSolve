import OMAStatements.S_mo_100880
import Mathlib

namespace OMA.S_mo_100880.Proof
open OMA.S_mo_100880

def V : Fin 4 → Fin 3 → ℤ := ![![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1]]

theorem miss : ∀ σ : Fin 3 → Fin 4, ∃ m, ∀ j, σ j ≠ m := by decide

set_option maxRecDepth 100000 in
theorem fin_key : ∀ m : Fin 4, ∀ r0 : Fin 3 → Fin 3, ∃ z0 : Fin 3 → Fin 3, ∀ i : Fin 4, i ≠ m →
    |∑ j, V i j * (((r0 j : ℕ) : ℤ) + 3 * (((z0 j : ℕ) : ℤ) - 1))| < 3 := by
  decide +kernel

theorem prim : ∀ i, Primitive (V i) := by
  intro i
  refine ⟨![1, 0, 0], ?_⟩
  fin_cases i <;> simp [V, Fin.sum_univ_three]

theorem hyp : ∀ (σ : Fin 3 → Fin 4) (r : Fin 3 → ℤ), ∃ z : Fin 3 → ℤ,
    ∀ j, Satisfies (q := 3) (V (σ j)) r z := by
  intro σ r
  obtain ⟨m, hm⟩ := miss σ
  have hr0 : ∀ j, (r j % 3).toNat < 3 := by
    intro j
    have h1 := Int.emod_nonneg (r j) (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (r j) (by norm_num : (0 : ℤ) < 3)
    omega
  obtain ⟨z0, hz0⟩ := fin_key m (fun j => ⟨(r j % 3).toNat, hr0 j⟩)
  refine ⟨fun j => (((z0 j : ℕ) : ℤ) - 1) - r j / 3, fun j => ?_⟩
  have hk := hz0 (σ j) (hm j)
  unfold Satisfies
  have e : ∀ t, r t + ((3 : ℕ) : ℤ) * ((((z0 t : ℕ) : ℤ) - 1) - r t / 3) =
      (((r t % 3).toNat : ℕ) : ℤ) + 3 * (((z0 t : ℕ) : ℤ) - 1) := by
    intro t
    have h1 := Int.emod_nonneg (r t) (by norm_num : (3 : ℤ) ≠ 0)
    rw [Int.toNat_of_nonneg h1]
    push_cast
    omega
  simp only [e]
  exact hk

end OMA.S_mo_100880.Proof

open OMA.S_mo_100880 OMA.S_mo_100880.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_100880.main := by
  intro h
  obtain ⟨z, hz⟩ := h 3 3 (by norm_num) (Fin 4) V prim hyp (fun _ => 1)
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  simp only [Satisfies, V, Fin.sum_univ_three] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  rw [abs_lt] at h0 h1 h2 h3
  omega
