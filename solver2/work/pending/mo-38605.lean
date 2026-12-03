import OMAStatements.S_mo_38605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38605.main := by
  intro k _ G _ A _ _ ρ J C hJ hC hsup hinf
  let f : OMA.S_mo_38605.Invariants ρ →ₗ[k] OMA.S_mo_38605.InvariantsQuotient ρ J hJ :=
    LinearMap.codRestrict _ (J.mkQ ∘ₗ (OMA.S_mo_38605.Invariants ρ).subtype) (by
      intro a g
      have ha : ρ g (a : A) = a := a.2 g
      show Submodule.mapQ J J (ρ g) _ (Submodule.Quotient.mk (a : A)) = _
      rw [Submodule.mapQ_apply, ha]; rfl)
  have hker : LinearMap.ker f = OMA.S_mo_38605.JInvariants ρ J := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have : J.mkQ (x : A) = 0 := congrArg Subtype.val h
      exact (Submodule.Quotient.mk_eq_zero J).mp this
    · intro h
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero J).mpr h
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective J y
    have ha : a ∈ J ⊔ C := by rw [hsup]; trivial
    obtain ⟨j, hj, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
    have hmk : (Submodule.Quotient.mk (j + c) : A ⧸ J) = Submodule.Quotient.mk c := by
      rw [Submodule.Quotient.eq]; simpa using hj
    have hcinv : ∀ g, ρ g c = c := by
      intro g
      have h1 : Submodule.mapQ J J (ρ g) (fun a ha => hJ g a ha)
          (Submodule.Quotient.mk (j + c)) = Submodule.Quotient.mk (j + c) := hy g
      rw [hmk, Submodule.mapQ_apply, Submodule.Quotient.eq] at h1
      have h2 : ρ g c - c ∈ C := C.sub_mem (hC g c hc) hc
      have h3 : ρ g c - c ∈ J ⊓ C := ⟨h1, h2⟩
      rw [hinf, Submodule.mem_bot] at h3
      exact sub_eq_zero.mp h3
    refine ⟨⟨c, hcinv⟩, ?_⟩
    apply Subtype.ext
    exact hmk.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)⟩
