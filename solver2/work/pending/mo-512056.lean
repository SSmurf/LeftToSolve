import OMAStatements.S_mo_512056
import Mathlib

namespace OMA.Aux512056

lemma minor_iff (K I : Type) [Field K] (a b : I →₀ ℕ) :
    OMA.S_mo_512056.minor K I a b ↔ ∀ i, a i ≤ b i := by
  constructor
  · rintro ⟨c, ⟨q, hq⟩, ⟨e, he⟩⟩ i
    have h1 := LinearMap.finrank_le_finrank_of_surjective (hq i)
    have h2 := LinearMap.finrank_le_finrank_of_injective (he i)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
    exact h1.trans h2
  · intro h
    refine ⟨a, ⟨fun i => LinearMap.id, fun i => Function.surjective_id⟩,
      ⟨fun i => LinearMap.pi fun j : Fin (b i) =>
        if hj : (j : ℕ) < a i then LinearMap.proj ⟨j, hj⟩ else 0, ?_⟩⟩
    intro i x y hxy
    funext k
    have := congrFun hxy (Fin.castLE (h i) k)
    have hk : ((Fin.castLE (h i) k : Fin (b i)) : ℕ) < a i := k.2
    simp only [LinearMap.pi_apply, dif_pos hk, LinearMap.proj_apply] at this
    exact this

end OMA.Aux512056

open OMA.Aux512056 in
theorem OMA.solution : type_of% @OMA.S_mo_512056.main := by
  intro K I _
  refine ⟨minor_iff K I, ?_⟩
  have hrel : OMA.S_mo_512056.minor K I = fun a b : I →₀ ℕ => a ≤ b := by
    funext a b
    exact propext (minor_iff K I a b)
  rw [hrel]
  constructor
  · intro hw
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨m, n, hmn, hle⟩ := hw (fun k => Finsupp.single (Infinite.natEmbedding I k) 1)
    have := hle (Infinite.natEmbedding I m)
    simp [hmn.ne'] at this
  · intro hfin
    exact wellQuasiOrdered_le
