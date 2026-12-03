import OMAStatements.S_mo_250201
import Mathlib

namespace OMA.Aux250201

lemma forward (L : Type*) [Lattice L] (n : ℕ) (e : L ≃o (Fin (n + 1) → ℝ)) :
    ∃ (n : ℕ) (f : Fin (n + 1) → LatticeHom L ℝ),
      Function.Injective (fun x i => f i x) ∧
      (∀ i, Function.Surjective (f i)) ∧
      ∀ i j, i ≠ j → ∀ a b : ℝ, ∃ x, f i x = a ∧ f j x = b := by
  let f : Fin (n + 1) → LatticeHom L ℝ := fun i =>
    { toFun := fun x => e x i
      map_sup' := fun x y => by rw [OrderIso.map_sup]; rfl
      map_inf' := fun x y => by rw [OrderIso.map_inf]; rfl }
  have hf : ∀ i x, f i x = e x i := fun i x => rfl
  refine ⟨n, f, ?_, ?_, ?_⟩
  · intro x y h
    apply e.injective
    funext i
    exact congrFun h i
  · intro i a
    exact ⟨e.symm (fun _ => a), by rw [hf, OrderIso.apply_symm_apply]⟩
  · intro i j hij a b
    refine ⟨e.symm (fun k => if k = i then a else b), ?_, ?_⟩
    · rw [hf, OrderIso.apply_symm_apply, if_pos rfl]
    · rw [hf, OrderIso.apply_symm_apply, if_neg (Ne.symm hij)]

lemma backward (L : Type*) [Lattice L] (n : ℕ) (f : Fin (n + 1) → LatticeHom L ℝ)
    (hinj : Function.Injective (fun x i => f i x))
    (hsurj : ∀ i, Function.Surjective (f i))
    (hpair : ∀ i j, i ≠ j → ∀ a b : ℝ, ∃ x, f i x = a ∧ f j x = b) :
    Nonempty (L ≃o (Fin (n + 1) → ℝ)) := by
  have hsur : Function.Surjective (fun (x : L) (i : Fin (n + 1)) => f i x) := by
    intro a
    have hx : ∀ i j, ∃ x, f i x = a i ∧ f j x = a j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        obtain ⟨x, hx⟩ := hsurj i (a i)
        exact ⟨x, hx, hx⟩
      · exact hpair i j hij (a i) (a j)
    choose x hx1 hx2 using hx
    have hy : ∀ k i, f k (Finset.univ.inf' Finset.univ_nonempty (fun j => x i j)) =
        Finset.univ.inf' Finset.univ_nonempty (fun j => f k (x i j)) := by
      intro k i
      exact map_finset_inf' (f k) Finset.univ_nonempty _
    have hy1 : ∀ i, f i (Finset.univ.inf' Finset.univ_nonempty (fun j => x i j)) = a i := by
      intro i
      rw [hy]
      simp only [hx1]
      exact Finset.inf'_const _ _
    have hy2 : ∀ k i, f k (Finset.univ.inf' Finset.univ_nonempty (fun j => x i j)) ≤ a k := by
      intro k i
      rw [hy]
      calc Finset.univ.inf' Finset.univ_nonempty (fun j => f k (x i j))
          ≤ f k (x i k) := Finset.inf'_le _ (Finset.mem_univ k)
        _ = a k := hx2 i k
    refine ⟨Finset.univ.sup' Finset.univ_nonempty
      (fun i => Finset.univ.inf' Finset.univ_nonempty (fun j => x i j)), ?_⟩
    funext k
    change f k (Finset.univ.sup' Finset.univ_nonempty
      (fun i => Finset.univ.inf' Finset.univ_nonempty (fun j => x i j))) = a k
    rw [map_finset_sup' (f k) Finset.univ_nonempty]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => hy2 k i)
    · calc a k = f k (Finset.univ.inf' Finset.univ_nonempty (fun j => x k j)) := (hy1 k).symm
        _ ≤ _ := Finset.le_sup' (f k ∘ fun i => Finset.univ.inf' Finset.univ_nonempty
            (fun j => x i j)) (Finset.mem_univ k)
  have hle : ∀ x y : L, (fun i => f i x) ≤ (fun i => f i y) ↔ x ≤ y := by
    intro x y
    constructor
    · intro h
      have h2 : x ⊔ y = y := by
        apply hinj
        funext i
        change f i (x ⊔ y) = f i y
        rw [map_sup]
        exact sup_eq_right.2 (h i)
      exact sup_eq_right.1 h2
    · intro h i
      exact OrderHomClass.mono (f i) h
  exact ⟨{ toEquiv := Equiv.ofBijective _ ⟨hinj, hsur⟩, map_rel_iff' := fun {x y} => hle x y }⟩

end OMA.Aux250201

theorem OMA.solution : type_of% @OMA.S_mo_250201.main := by
  intro L _
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    exact OMA.Aux250201.forward L n e
  · rintro ⟨n, f, h1, h2, h3⟩
    exact ⟨n, OMA.Aux250201.backward L n f h1 h2 h3⟩
