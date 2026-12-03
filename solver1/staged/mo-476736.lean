import OMAStatements.S_mo_476736

namespace P476736

open OMA.S_mo_476736 Module

section
variable (n p : ℕ) [Fact p.Prime]

/-- The standard basis vectors. -/
noncomputable def E : Finset (Fin n → ZMod p) :=
  Finset.univ.image (fun i : Fin n => (Pi.single i 1 : Fin n → ZMod p))

lemma single_inj : Function.Injective (fun i : Fin n => (Pi.single i 1 : Fin n → ZMod p)) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [hij] at this

lemma E_card : (E n p).card = n := by
  rw [E, Finset.card_image_of_injective _ (single_inj n p), Finset.card_univ, Fintype.card_fin]

lemma E_span : KSpanning n p n (E n p) := by
  intro W hW
  have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hW]; simp)
  refine ⟨fun i => Pi.single i 1, fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
  rw [hWtop]
  have h := (Pi.basisFun (ZMod p) (Fin n)).span_eq
  have e : (⇑(Pi.basisFun (ZMod p) (Fin n))) = fun i => (Pi.single i 1 : Fin n → ZMod p) := by
    funext i
    simp
  rw [e] at h
  exact h

lemma top_part : C n p n = n := by
  unfold C
  apply le_antisymm
  · exact Nat.sInf_le ⟨E n p, E_span n p, E_card n p⟩
  · refine le_csInf ⟨n, E n p, E_span n p, E_card n p⟩ ?_
    rintro c ⟨S, hS, rfl⟩
    obtain ⟨v, hvS, hspan⟩ := hS ⊤ (by simp)
    have h1 : Submodule.span (ZMod p) (Set.range v) ≤ Submodule.span (ZMod p) (S : Set (Fin n → ZMod p)) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hvS i)
    rw [hspan] at h1
    have h2 : finrank (ZMod p) (Submodule.span (ZMod p) (S : Set (Fin n → ZMod p))) = n := by
      rw [top_le_iff.1 h1]; simp
    calc n = finrank (ZMod p) (Submodule.span (ZMod p) (S : Set (Fin n → ZMod p))) := h2.symm
      _ ≤ S.card := finrank_span_finset_le_card S

lemma proj_card :
    Nat.card (Projectivization (ZMod p) (Fin n → ZMod p)) = (p ^ n - 1) / (p - 1) := by
  rw [Projectivization.card'']
  simp [Nat.card_eq_fintype_card, ZMod.card]

lemma rep_inj : Function.Injective
    (fun P : Projectivization (ZMod p) (Fin n → ZMod p) => P.rep) := by
  intro P Q h
  apply Projectivization.submodule_injective
  rw [Projectivization.submodule_eq, Projectivization.submodule_eq]
  simp only at h
  rw [h]

lemma one_part : C n p 1 = (p ^ n - 1) / (p - 1) := by
  classical
  letI : Fintype (Projectivization (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
  have hcard : Fintype.card (Projectivization (ZMod p) (Fin n → ZMod p)) = (p ^ n - 1) / (p - 1) := by
    rw [← Nat.card_eq_fintype_card, proj_card]
  let R : Finset (Fin n → ZMod p) :=
    Finset.univ.image (fun P : Projectivization (ZMod p) (Fin n → ZMod p) => P.rep)
  have hR : KSpanning n p 1 R := by
    intro W hW
    refine ⟨fun _ => (Projectivization.mk'' W hW).rep,
      fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [Set.range_const, ← Projectivization.submodule_eq, Projectivization.submodule_mk'']
  have hRc : R.card = (p ^ n - 1) / (p - 1) := by
    rw [Finset.card_image_of_injective _ (rep_inj n p), Finset.card_univ, hcard]
  unfold C
  apply le_antisymm
  · exact Nat.sInf_le ⟨R, hR, hRc⟩
  · refine le_csInf ⟨(p ^ n - 1) / (p - 1), R, hR, hRc⟩ ?_
    rintro c ⟨S, hS, rfl⟩
    choose f hf using fun P : Projectivization (ZMod p) (Fin n → ZMod p) =>
      hS P.submodule P.finrank_submodule
    have e : ∀ P, Set.range (f P) = {f P 0} := fun P => by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Subsingleton.elim i 0]
      · rintro rfl
        exact ⟨0, rfl⟩
    have hinj : Function.Injective (fun P => f P 0) := by
      intro P Q h
      apply Projectivization.submodule_injective
      rw [← (hf P).2, ← (hf Q).2, e P, e Q]
      simp only at h
      rw [h]
    rw [← hcard]
    calc Fintype.card (Projectivization (ZMod p) (Fin n → ZMod p))
        = (Finset.univ.image (fun P => f P 0)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ S.card := Finset.card_le_card (by
          intro x hx
          obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hx
          exact (hf P).1 0)

end

end P476736

/-- A `1`-spanning set must contain a spanning vector of every line, and one vector per line
suffices, so `C(1)` is the number of points of the projective space; an `n`-spanning set
spans the whole space, so it has at least `n` elements, and the standard basis has `n`. -/
theorem OMA.solution : type_of% @OMA.S_mo_476736.main := by
  intro n p hp hn
  have := Fact.mk hp
  exact ⟨P476736.one_part n p, P476736.top_part n p⟩
