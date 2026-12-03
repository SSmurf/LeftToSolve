import OMAStatements.S_mo_321979
import Mathlib

namespace OMA.Aux321979

open CategoryTheory Opposite OMA.S_mo_321979

universe u v w

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} {P : Cᵒᵖ ⥤ Type w}

lemma Gmul {X Y : Cᵒᵖ} (φ : X ⟶ Y) (x y : G.obj X) :
    G.map φ (x * y) = G.map φ x * G.map φ y :=
  map_mul (G.map φ).hom x y

lemma Ginv {X Y : Cᵒᵖ} (φ : X ⟶ Y) (x : G.obj X) : G.map φ x⁻¹ = (G.map φ x)⁻¹ :=
  map_inv (G.map φ).hom x

lemma Gcomp {X Y Z : Cᵒᵖ} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : G.obj X) :
    G.map (φ ≫ ψ) x = G.map ψ (G.map φ x) := by
  rw [G.map_comp]
  rfl

lemma Gid {X : Cᵒᵖ} (x : G.obj X) : G.map (𝟙 X) x = x := by
  rw [G.map_id]
  rfl

lemma Pcomp {X Y Z : Cᵒᵖ} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : P.obj X) :
    P.map (φ ≫ ψ) x = P.map ψ (P.map φ x) := by
  rw [P.map_comp]
  rfl

lemma Pid {X : Cᵒᵖ} (x : P.obj X) : P.map (𝟙 X) x = x := by
  rw [P.map_id]
  rfl

variable (T : Torsor G P)

lemma move_inj {V : C} (p : P.obj (op V)) {g h : G.obj (op V)}
    (e : T.move p g = T.move p h) : g = h := by
  rw [← T.diff_move p g, e, T.diff_move]

lemma diff_self {V : C} (p : P.obj (op V)) : T.diff p p = 1 := by
  have h := T.diff_move p 1
  rwa [T.move_one] at h

def toAut (U : C) (a : AdjointSections T U) : Automorphisms T U :=
  Subtype.mk (fun I p => T.move p (a.1 I p)) (by
    refine ⟨fun I => ?_, fun {I K} h p => ?_, fun I p g => ?_⟩
    · rw [Function.bijective_iff_has_inverse]
      refine ⟨fun q => T.move q (a.1 I q)⁻¹, fun p => ?_, fun q => ?_⟩
      · change T.move (T.move p (a.1 I p)) (a.1 I (T.move p (a.1 I p)))⁻¹ = p
        rw [a.2.2, T.move_mul]
        have h1 : a.1 I p * ((a.1 I p)⁻¹ * a.1 I p * a.1 I p)⁻¹ = 1 := by group
        rw [h1, T.move_one]
      · change T.move (T.move q (a.1 I q)⁻¹) (a.1 I (T.move q (a.1 I q)⁻¹)) = q
        rw [a.2.2, T.move_mul]
        have h1 : (a.1 I q)⁻¹ * (((a.1 I q)⁻¹)⁻¹ * a.1 I q * (a.1 I q)⁻¹) = 1 := by group
        rw [h1, T.move_one]
    · change T.move (P.map h.left.op p) (a.1 I (P.map h.left.op p)) =
        P.map h.left.op (T.move p (a.1 K p))
      rw [a.2.1 h p, T.restrict]
    · change T.move (T.move p g) (a.1 I (T.move p g)) = T.move (T.move p (a.1 I p)) g
      rw [a.2.2, T.move_mul, T.move_mul]
      congr 1
      group)

def toAdj (U : C) (f : Automorphisms T U) : AdjointSections T U :=
  Subtype.mk (fun I p => T.diff p (f.1 I p)) (by
    refine ⟨fun {I K} h p => ?_, fun I p g => ?_⟩
    · change T.diff (P.map h.left.op p) (f.1 I (P.map h.left.op p)) =
        G.map h.left.op (T.diff p (f.1 K p))
      rw [f.2.2.1 h p]
      have e := T.restrict h.left p (T.diff p (f.1 K p))
      rw [T.move_diff] at e
      rw [e, T.diff_move]
    · change T.diff (T.move p g) (f.1 I (T.move p g)) = g⁻¹ * T.diff p (f.1 I p) * g
      rw [f.2.2.2 I p g]
      have e : T.move (f.1 I p) g =
          T.move (T.move p g) (g⁻¹ * T.diff p (f.1 I p) * g) := by
        rw [T.move_mul]
        have h1 : g * (g⁻¹ * T.diff p (f.1 I p) * g) = T.diff p (f.1 I p) * g := by group
        rw [h1, ← T.move_mul, T.move_diff]
      rw [e, T.diff_move])

end OMA.Aux321979

open OMA.Aux321979 CategoryTheory Opposite OMA.S_mo_321979 in
theorem OMA.solution : type_of% @OMA.S_mo_321979.main := by
  intro C _ J G P _ _ _ T U
  refine ⟨⟨toAut T U, toAdj T U, fun a => ?_, fun f => ?_⟩, fun a I p => rfl, fun a b d => ?_,
    fun p => ?_⟩
  · apply Subtype.ext
    funext I p
    exact T.diff_move p _
  · apply Subtype.ext
    funext I p
    exact T.move_diff p _
  · constructor
    · intro h I p
      change T.move p (d.1 I p) = T.move (T.move p (b.1 I p)) (a.1 I (T.move p (b.1 I p)))
      rw [h, a.2.2, T.move_mul]
      congr 1
      group
    · intro h I p
      have h1 : T.move p (d.1 I p) =
          T.move (T.move p (b.1 I p)) (a.1 I (T.move p (b.1 I p))) := h I p
      rw [a.2.2, T.move_mul] at h1
      have h2 := move_inj T p h1
      rw [h2]
      group
  · constructor
    · intro a b hab
      have hab' : a.1 (Over.mk (𝟙 U)) p = b.1 (Over.mk (𝟙 U)) p := hab
      apply Subtype.ext
      funext I q
      have e1 := a.2.1 (Over.homMk I.hom (by simp) : I ⟶ Over.mk (𝟙 U)) p
      have e2 := b.2.1 (Over.homMk I.hom (by simp) : I ⟶ Over.mk (𝟙 U)) p
      rw [← T.move_diff (P.map (Over.homMk I.hom (by simp) : I ⟶ Over.mk (𝟙 U)).left.op p) q,
        a.2.2, b.2.2, e1, e2, hab']
    · intro g0
      refine ⟨Subtype.mk (fun I q => (T.diff (P.map I.hom.op p) q)⁻¹ * G.map I.hom.op g0 *
        T.diff (P.map I.hom.op p) q) ⟨?_, ?_⟩, ?_⟩
      · intro I K h q
        change (T.diff (P.map I.hom.op p) (P.map h.left.op q))⁻¹ * G.map I.hom.op g0 *
            T.diff (P.map I.hom.op p) (P.map h.left.op q) =
          G.map h.left.op ((T.diff (P.map K.hom.op p) q)⁻¹ * G.map K.hom.op g0 *
            T.diff (P.map K.hom.op p) q)
        have hop : I.hom.op = K.hom.op ≫ h.left.op := by
          rw [← op_comp, Over.w]
        have hd : T.diff (P.map I.hom.op p) (P.map h.left.op q) =
            G.map h.left.op (T.diff (P.map K.hom.op p) q) := by
          have e := T.restrict h.left (P.map K.hom.op p) (T.diff (P.map K.hom.op p) q)
          rw [T.move_diff] at e
          rw [hop, Pcomp, e, T.diff_move]
        rw [hd, hop, Gcomp, Gmul, Gmul, Ginv]
      · intro I q g
        change (T.diff (P.map I.hom.op p) (T.move q g))⁻¹ * G.map I.hom.op g0 *
            T.diff (P.map I.hom.op p) (T.move q g) =
          g⁻¹ * ((T.diff (P.map I.hom.op p) q)⁻¹ * G.map I.hom.op g0 *
            T.diff (P.map I.hom.op p) q) * g
        have hd : T.diff (P.map I.hom.op p) (T.move q g) =
            T.diff (P.map I.hom.op p) q * g := by
          have h1 : T.move q g =
              T.move (P.map I.hom.op p) (T.diff (P.map I.hom.op p) q * g) := by
            rw [← T.move_mul, T.move_diff]
          rw [h1, T.diff_move]
        rw [hd]
        group
      · change (T.diff (P.map (𝟙 U).op p) p)⁻¹ * G.map (𝟙 U).op g0 *
            T.diff (P.map (𝟙 U).op p) p = g0
        rw [op_id, Pid, Gid, diff_self]
        group
