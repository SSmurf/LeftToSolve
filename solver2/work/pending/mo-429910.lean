import OMAStatements.S_mo_429910
import Mathlib

namespace OMA.Aux429910

open OMA.S_mo_429910

universe u

/-- `a ↔ b` as a formula. -/
def iffF {r n : ℕ} (a b : Form r n) : Form r n := .conj (.imp a b) (.imp b a)

/-- Every point has a unique distinct partner for the first relation. -/
def pR : Form 2 0 := .all (.unique (.conj (.rel 0 0 1) (.imp (.eqv 0 1) .bot)))

/-- For some `z`, the second relation pairs up all points except `z`. -/
def pS : Form 2 0 :=
  .imp (.all (.imp (.all (.unique
    (.conj (.rel 1 0 1)
      (.conj (iffF (.eqv 0 1) (.eqv 1 2)) (iffF (.eqv 0 1) (.eqv 0 2)))))) .bot)) .bot

/-- A sentence with infinite models but no finite ones. -/
def p : Form 2 0 := .conj pR pS

lemma holds_p {X : Type u} (R : Fin 2 → Setoid X) :
    holds R p Fin.elim0 ↔
      (∀ x, ∃! y, (R 0).r y x ∧ (y = x → False)) ∧
      ((∀ z, (∀ x, ∃! y, (R 1).r y x ∧ ((y = x → x = z) ∧ (x = z → y = x)) ∧
          ((y = x → y = z) ∧ (y = z → y = x))) → False) → False) := Iff.rfl

lemma parity {α : Type*} [Fintype α] [DecidableEq α] (g : α → α) (hg : Function.Involutive g) :
    2 ∣ (Finset.univ.filter (fun x => g x ≠ x)).card := by
  have h := Equiv.Perm.two_dvd_card_support (σ := Function.Involutive.toPerm g hg) (by
    ext x
    simp [pow_two, hg x])
  have e : (Function.Involutive.toPerm g hg).support = Finset.univ.filter (fun x => g x ≠ x) := by
    ext x
    simp [Equiv.Perm.mem_support]
  rwa [e] at h

lemma inv_of {α : Type*} (P : α → α → Prop) (hsym : ∀ x y, P y x → P x y)
    (hu : ∀ x, ∃! y, P y x) :
    ∃ g : α → α, Function.Involutive g ∧ ∀ x, (g x = x ↔ P x x) := by
  have hu' : ∀ x, ∃ y, P y x ∧ ∀ y', P y' x → y' = y := fun x => hu x
  choose g hg1 hg2 using hu'
  refine ⟨g, fun x => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hg2 (g x) x (hsym _ _ (hg1 x))).symm
  · have h1 := hg1 x
    rwa [h] at h1
  · exact (hg2 x x h).symm

lemma no_fin (n : ℕ) (R : Fin 2 → Setoid (Fin n)) : ¬ holds R p Fin.elim0 := by
  rw [holds_p]
  rintro ⟨h1, h2⟩
  apply h2
  intro z h3
  obtain ⟨f, hf, hfix⟩ := inv_of (fun y x => (R 0).r y x ∧ (y = x → False))
    (by
      rintro x y ⟨a, b⟩
      exact ⟨(R 0).iseqv.symm a, fun e => b e.symm⟩) h1
  obtain ⟨g, hg, hgfix⟩ := inv_of
    (fun y x => (R 1).r y x ∧ ((y = x → x = z) ∧ (x = z → y = x)) ∧
      ((y = x → y = z) ∧ (y = z → y = x)))
    (by
      rintro x y ⟨a, ⟨b1, b2⟩, ⟨c1, c2⟩⟩
      exact ⟨(R 1).iseqv.symm a, ⟨fun e => c1 e.symm, fun e => (c2 e).symm⟩,
        ⟨fun e => b1 e.symm, fun e => (b2 e).symm⟩⟩) h3
  have e1 := parity f hf
  have e2 := parity g hg
  have c1 : Finset.univ.filter (fun x => f x ≠ x) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro h
    exact ((hfix x).1 h).2 rfl
  have c2 : Finset.univ.filter (fun x => g x ≠ x) = Finset.univ.erase z := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [not_iff_not, hgfix]
    constructor
    · intro h
      exact h.2.1.1 rfl
    · intro h
      exact ⟨(R 1).iseqv.refl x, ⟨fun _ => h, fun _ => rfl⟩, ⟨fun _ => h, fun _ => rfl⟩⟩
  rw [c1, Finset.card_univ, Fintype.card_fin] at e1
  rw [c2, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin] at e2
  have hpos : 0 < n := Fin.pos z
  omega

/-- The setoid whose classes are the orbits of an involution. -/
def invSetoid {X : Type u} (f : X → X) (hf : Function.Involutive f) : Setoid X where
  r x y := x = y ∨ f x = y
  iseqv :=
    { refl := fun x => Or.inl rfl
      symm := by
        rintro x y (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [← h, hf x])
      trans := by
        rintro x y w (h | h) (h' | h')
        · exact Or.inl (h.trans h')
        · exact Or.inr (by rw [h]; exact h')
        · exact Or.inr (h.trans h')
        · exact Or.inl (by rw [← h', ← h, hf x]) }

lemma exists_inv (X : Type u) [Infinite X] :
    ∃ f : X → X, Function.Involutive f ∧ ∀ x, f x ≠ x := by
  have hc : Cardinal.mk (X ⊕ X) = Cardinal.mk X := by
    rw [Cardinal.mk_sum]
    simp [Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  refine ⟨fun x => e (Sum.swap (e.symm x)), fun x => by simp, fun x h => ?_⟩
  have h2 := congrArg e.symm h
  simp only [Equiv.symm_apply_apply] at h2
  cases hx : e.symm x with
  | inl a => rw [hx] at h2; simp at h2
  | inr a => rw [hx] at h2; simp at h2

lemma exists_inv1 (X : Type u) [Infinite X] :
    ∃ (g : X → X) (z : X), Function.Involutive g ∧ ∀ x, (g x = x ↔ x = z) := by
  obtain ⟨f, hf, hne⟩ := exists_inv X
  have hc : Cardinal.mk (Option X) = Cardinal.mk X := by
    rw [Cardinal.mk_option, Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_mk X)]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  refine ⟨fun x => e ((e.symm x).map f), e none, fun x => ?_, fun x => ?_⟩
  · have hff : f ∘ f = id := funext hf
    simp only [Equiv.symm_apply_apply, Option.map_map, hff, Option.map_id, id_eq,
      Equiv.apply_symm_apply]
  · constructor
    · intro h
      have h2 := congrArg e.symm h
      simp only [Equiv.symm_apply_apply] at h2
      cases hx : e.symm x with
      | none => rw [← hx, Equiv.apply_symm_apply]
      | some a =>
        rw [hx] at h2
        simp only [Option.map_some, Option.some.injEq] at h2
        exact absurd h2 (hne a)
    · rintro rfl
      simp

lemma model (X : Type u) [Infinite X] : ∃ R : Fin 2 → Setoid X, holds R p Fin.elim0 := by
  obtain ⟨f, hf, hne⟩ := exists_inv X
  obtain ⟨g, z, hg, hfix⟩ := exists_inv1 X
  refine ⟨![invSetoid f hf, invSetoid g hg], ?_⟩
  rw [holds_p]
  constructor
  · intro x
    refine ⟨f x, ⟨Or.inr (hf x), hne x⟩, ?_⟩
    rintro y ⟨h | h, hn⟩
    · exact absurd h hn
    · rw [← h, hf y]
  · intro h
    apply h z
    intro x
    refine ⟨g x, ⟨Or.inr (hg x), ⟨(hfix x).1, (hfix x).2⟩,
      ⟨fun h => h.trans ((hfix x).1 h), fun h => (hfix x).2 ?_⟩⟩, ?_⟩
    · have h2 := congrArg g h
      rw [hg x, (hfix z).2 rfl] at h2
      exact h2
    · rintro y ⟨h | h, ⟨a, -⟩, -⟩
      · subst h
        exact ((hfix y).2 (a rfl)).symm
      · rw [← h, hg y]

end OMA.Aux429910

open OMA.Aux429910 OMA.S_mo_429910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429910.main) := by
  intro h
  obtain ⟨X, hX, hr⟩ := h Filter.cofinite inferInstance le_rfl
  have key := @hr 2 0 p Form.bot
  have hL : ¬ leTypes (Species X p) (Species X (Form.bot : Form 0 0)) := by
    rintro ⟨e⟩
    obtain ⟨R, hR⟩ := model X
    have q := e (Quotient.mk _ ⟨R, hR⟩)
    induction q using Quotient.inductionOn with
    | _ m => exact m.2
  apply hL
  rw [key]
  refine Filter.univ_mem' (fun n => ?_)
  have : IsEmpty (Species (Fin n) p) :=
    ⟨fun q => Quotient.inductionOn q (fun m => no_fin n m.1 m.2)⟩
  exact ⟨Function.Embedding.ofIsEmpty⟩
