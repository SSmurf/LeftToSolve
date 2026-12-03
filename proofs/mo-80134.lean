import OMAStatements.S_mo_80134
import Mathlib

namespace OMA.Aux80134

lemma comm_case (G : Type) [CommGroup G] (h2 : ∀ g : G, g * g = 1) (a b c : G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∃ φ : G ≃* G, φ ≠ MulEquiv.refl G := by
  classical
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (fun x => by
    rw [two_nsmul]
    exact congrArg Additive.ofMul (h2 (Additive.toMul x)))
  obtain ⟨bs, -⟩ : ∃ bs : Module.Basis (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G))
      (ZMod 2) (Additive G), True := ⟨Module.Basis.ofVectorSpace _ _, trivial⟩
  have key : ∃ i j : Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G), i ≠ j := by
    by_contra hno
    push_neg at hno
    have hz : ∀ u v w : ZMod 2, u = v ∨ u = w ∨ v = w := by decide
    have hinj : ∀ x y : G, (∀ i, bs.repr (Additive.ofMul x) i = bs.repr (Additive.ofMul y) i) →
        x = y := by
      intro x y h
      have h3 : bs.repr (Additive.ofMul x) = bs.repr (Additive.ofMul y) := Finsupp.ext h
      exact Additive.ofMul.injective (bs.repr.injective h3)
    by_cases hne : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G))
    · obtain ⟨i⟩ := hne
      rcases hz (bs.repr (Additive.ofMul a) i) (bs.repr (Additive.ofMul b) i)
        (bs.repr (Additive.ofMul c) i) with h | h | h
      · exact hab (hinj a b fun k => by rw [hno k i]; exact h)
      · exact hac (hinj a c fun k => by rw [hno k i]; exact h)
      · exact hbc (hinj b c fun k => by rw [hno k i]; exact h)
    · exact hab (hinj a b fun k => (hne ⟨k⟩).elim)
  obtain ⟨i, j, hij⟩ := key
  refine ⟨(MulEquiv.toAdditive (G := G) (H := G)).symm
    (bs.equiv bs (Equiv.swap i j)).toAddEquiv, fun h => ?_⟩
  have h1 := congrArg (fun ψ : G ≃* G => ψ (Additive.toMul (bs i))) h
  have h3 : (bs.equiv bs (Equiv.swap i j)) (bs i) = bs i := congrArg Additive.ofMul h1
  rw [Module.Basis.equiv_apply, Equiv.swap_apply_left] at h3
  exact hij (bs.injective h3).symm

end OMA.Aux80134

open OMA.Aux80134 in
theorem OMA.solution : type_of% @OMA.S_mo_80134.main := by
  intro G _ ⟨a, b, c, hab, hac, hbc⟩
  by_cases hcomm : ∀ x y : G, x * y = y * x
  · by_cases hinv : ∀ g : G, g * g = 1
    · letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
      exact comm_case G hinv a b c hab hac hbc
    · push_neg at hinv
      obtain ⟨g, hg⟩ := hinv
      refine ⟨{ toEquiv := ⟨fun x => x⁻¹, fun x => x⁻¹, inv_inv, inv_inv⟩,
                map_mul' := fun x y => by
                  show (x * y)⁻¹ = x⁻¹ * y⁻¹
                  rw [mul_inv_rev, hcomm] }, fun h => ?_⟩
      have h1 := congrArg (fun ψ : G ≃* G => ψ g) h
      have h2 : g⁻¹ = g := h1
      have h3 : g⁻¹ * g = 1 := inv_mul_cancel g
      rw [h2] at h3
      exact hg h3
  · push_neg at hcomm
    obtain ⟨x, y, hxy⟩ := hcomm
    refine ⟨MulAut.conj x, fun h => ?_⟩
    have h1 := congrArg (fun ψ : G ≃* G => ψ y) h
    have h2 : x * y * x⁻¹ = y := h1
    apply hxy
    calc x * y = (x * y * x⁻¹) * x := by group
      _ = y * x := by rw [h2]
