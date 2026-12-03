import OMAStatements.S_mo_454661
import Mathlib

namespace OMA.S_mo_454661.Proof

abbrev σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1

abbrev τ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3

def words : List (Equiv.Perm (Fin 4)) :=
  [1, σ, σ * σ, τ, τ * σ, τ * (σ * σ), σ * τ, σ * (τ * σ), σ * (τ * (σ * σ)),
    σ * (σ * τ), σ * (σ * (τ * σ)), σ * (σ * (τ * (σ * σ)))]

theorem cover : ∀ (f : Equiv.Perm (Fin 4)) (x y : Fin 4), ∃ g ∈ words, g x = f x ∧ g y = f y := by
  decide +kernel

theorem part1 (R : Fin 4 → Fin 4 → Prop)
    (h1 : ∀ x y, R x y → R (σ x) (σ y)) (h2 : ∀ x y, R x y → R (τ x) (τ y)) :
    ∀ f : Equiv.Perm (Fin 4), ∀ x y, R x y → R (f x) (f y) := by
  have hmul : ∀ g h : Equiv.Perm (Fin 4), (∀ x y, R x y → R (g x) (g y)) →
      (∀ x y, R x y → R (h x) (h y)) → ∀ x y, R x y → R ((g * h) x) ((g * h) y) := by
    intro g h hg hh x y hxy
    exact hg _ _ (hh _ _ hxy)
  have h0 : ∀ x y, R x y → R ((1 : Equiv.Perm (Fin 4)) x) ((1 : Equiv.Perm (Fin 4)) y) :=
    fun x y h => h
  have hw : ∀ g ∈ words, ∀ x y, R x y → R (g x) (g y) := by
    intro g hg
    simp only [words, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hmul _ _ h1 h1
    · exact h2
    · exact hmul _ _ h2 h1
    · exact hmul _ _ h2 (hmul _ _ h1 h1)
    · exact hmul _ _ h1 h2
    · exact hmul _ _ h1 (hmul _ _ h2 h1)
    · exact hmul _ _ h1 (hmul _ _ h2 (hmul _ _ h1 h1))
    · exact hmul _ _ h1 (hmul _ _ h1 h2)
    · exact hmul _ _ h1 (hmul _ _ h1 (hmul _ _ h2 h1))
    · exact hmul _ _ h1 (hmul _ _ h1 (hmul _ _ h2 (hmul _ _ h1 h1)))
  intro f x y hxy
  obtain ⟨g, hg, hgx, hgy⟩ := cover f x y
  rw [← hgx, ← hgy]
  exact hw g hg x y hxy

end OMA.S_mo_454661.Proof

open OMA.S_mo_454661.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_454661.main := by
  refine ⟨fun R h1 h2 => part1 R h1 h2, ?_⟩
  intro h
  obtain ⟨R, hR⟩ := h 4 (alternatingGroup (Fin 4))
  have hσ : σ ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    rfl
  have hτ : τ ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    rfl
  have hall := part1 R ((hR σ).1 hσ) ((hR τ).1 hτ)
  have h3 : Equiv.swap (0 : Fin 4) 1 ∈ alternatingGroup (Fin 4) := (hR _).2 (hall _)
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at h3
  exact absurd h3 (by decide)
