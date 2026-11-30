import OMAStatements.S_mo_299179
import Mathlib

namespace OMA.Aux299179

lemma castMap_mul {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (Y : Matrix (Fin b) (Fin c) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℚ) = X.map (Int.cast : ℤ → ℚ) * Y.map (Int.cast : ℤ → ℚ) :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

lemma li_cast {k n : ℕ} (Y : Matrix (Fin k) (Fin n) ℤ) (h : LinearIndependent ℤ Y.row) :
    LinearIndependent ℚ (Y.map (Int.cast : ℤ → ℚ)).row := by
  let f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) := (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    funext i
    have := congrFun hxy i
    simpa [f] using this
  have h1 : LinearIndependent ℤ (f ∘ Y.row) := h.map' f hf
  have h2 : LinearIndependent ℚ (f ∘ Y.row) :=
    LinearIndependent.localization ℚ (nonZeroDivisors ℤ) h1
  exact h2

lemma core {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin k) ℤ)
    (Y : Matrix (Fin k) (Fin n) ℤ) (Z : Matrix (Fin k) (Fin n) ℤ) (hA : A = X * Y)
    (hY : Y = Z * A) (hli : LinearIndependent ℤ Y.row) :
    (A.map (Int.cast : ℤ → ℚ)).rank = k := by
  have h1 : (Y.map (Int.cast : ℤ → ℚ)).rank = k := by
    simpa using (li_cast Y hli).rank_matrix
  apply le_antisymm
  · calc (A.map (Int.cast : ℤ → ℚ)).rank
        = (X.map (Int.cast : ℤ → ℚ) * Y.map (Int.cast : ℤ → ℚ)).rank := by
          rw [← castMap_mul, ← hA]
      _ ≤ (Y.map (Int.cast : ℤ → ℚ)).rank := Matrix.rank_mul_le_right _ _
      _ = k := h1
  · calc k = (Y.map (Int.cast : ℤ → ℚ)).rank := h1.symm
      _ = (Z.map (Int.cast : ℤ → ℚ) * A.map (Int.cast : ℤ → ℚ)).rank := by
          rw [← castMap_mul, ← hY]
      _ ≤ (A.map (Int.cast : ℤ → ℚ)).rank := Matrix.rank_mul_le_right _ _

end OMA.Aux299179

open OMA.Aux299179 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299179.main) := by
  rintro ⟨n, r, -, A, hrank, hno⟩
  apply hno
  subst hrank
  let L : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (Set.range A.row)
  let b := Module.finBasis ℤ L
  have hmem : ∀ i, A.row i ∈ L := fun i => Submodule.subset_span ⟨i, rfl⟩
  let Y : Matrix (Fin (Module.finrank ℤ L)) (Fin n) ℤ := Matrix.of fun j => (b j : Fin n → ℤ)
  let X : Matrix (Fin n) (Fin (Module.finrank ℤ L)) ℤ :=
    Matrix.of fun i j => b.repr ⟨A.row i, hmem i⟩ j
  have hA : A = X * Y := by
    ext i l
    have := b.sum_repr ⟨A.row i, hmem i⟩
    have h2 := congrArg (fun v : L => (v : Fin n → ℤ) l) this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [Matrix.mul_apply]
    exact h2.symm
  have hZ : ∀ j, ∃ c : Fin n → ℤ, ∑ i, c i • A.row i = (b j : Fin n → ℤ) := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (b j).2
  choose c hc using hZ
  have hY : Y = Matrix.of c * A := by
    ext j l
    rw [Matrix.mul_apply]
    have := congrFun (hc j) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hli : LinearIndependent ℤ Y.row :=
    b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  rw [core A X Y (Matrix.of c) hA hY hli]
  exact ⟨X, Y, hA⟩
