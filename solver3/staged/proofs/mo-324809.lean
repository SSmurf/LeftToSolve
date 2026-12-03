import OMAStatements.S_mo_324809
import Mathlib

namespace OMA.S_mo_324809.Proof
open OMA.S_mo_324809

def T (m : ℤ) (n : ℕ) : Sublattice (ℤ × (Fin n → ℤ)) where
  carrier := {x | -m ≤ x.1 ∧ x.1 ≤ -1 ∧ ∀ i, 1 + x.1 ≤ x.2 i ∧ x.2 i ≤ m + x.1}
  supClosed' := by
    rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · change -m ≤ max x.1 y.1
      omega
    · change max x.1 y.1 ≤ -1
      omega
    · have := hx3 i
      have := hy3 i
      change 1 + max x.1 y.1 ≤ max (x.2 i) (y.2 i)
      omega
    · have := hx3 i
      have := hy3 i
      change max (x.2 i) (y.2 i) ≤ m + max x.1 y.1
      omega
  infClosed' := by
    rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · change -m ≤ min x.1 y.1
      omega
    · change min x.1 y.1 ≤ -1
      omega
    · have := hx3 i
      have := hy3 i
      change 1 + min x.1 y.1 ≤ min (x.2 i) (y.2 i)
      omega
    · have := hx3 i
      have := hy3 i
      change min (x.2 i) (y.2 i) ≤ m + min x.1 y.1
      omega

theorem cc {n : ℕ} (x : ℤ × (Fin n → ℤ)) : centers (centers x) = x := by
  obtain ⟨a, f⟩ := x
  simp [centers]

def e (m : ℤ) (n : ℕ) : box m n ≃ T m n where
  toFun x := ⟨centers x.1, by
    obtain ⟨⟨a, f⟩, h1, h2, h3⟩ := x
    change 1 ≤ a at h1
    change a ≤ m at h2
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · change -m ≤ -a
      omega
    · change -a ≤ -1
      omega
    · have : 1 ≤ f i ∧ f i ≤ m := h3 i
      change 1 + -a ≤ f i - a
      omega
    · have : 1 ≤ f i ∧ f i ≤ m := h3 i
      change f i - a ≤ m + -a
      omega⟩
  invFun y := ⟨centers y.1, by
    obtain ⟨⟨a, f⟩, h1, h2, h3⟩ := y
    change -m ≤ a at h1
    change a ≤ -1 at h2
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · change 1 ≤ -a
      omega
    · change -a ≤ m
      omega
    · have : 1 + a ≤ f i ∧ f i ≤ m + a := h3 i
      change 1 ≤ f i - a
      omega
    · have : 1 + a ≤ f i ∧ f i ≤ m + a := h3 i
      change f i - a ≤ m
      omega⟩
  left_inv x := Subtype.ext (cc x.1)
  right_inv y := Subtype.ext (cc y.1)

end OMA.S_mo_324809.Proof

open OMA.S_mo_324809 OMA.S_mo_324809.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_324809.main := by
  intro m n
  refine ⟨T m n, rfl, e m n, fun x => rfl, ?_, ?_⟩
  · intro x y
    change centers x.1 ≤ centers y.1 ↔ _
    rw [Prod.le_def, Pi.le_def]
    simp only [centers, neg_le_neg_iff]
  · intro x y
    constructor
    · change centers (centers x.1 ⊓ centers y.1) = _
      refine Prod.ext ?_ (funext fun i => ?_)
      · change -(min (-x.1.1) (-y.1.1)) = max x.1.1 y.1.1
        omega
      · change min (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) - min (-x.1.1) (-y.1.1) = min (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + max x.1.1 y.1.1
        omega
    · change centers (centers x.1 ⊔ centers y.1) = _
      refine Prod.ext ?_ (funext fun i => ?_)
      · change -(max (-x.1.1) (-y.1.1)) = min x.1.1 y.1.1
        omega
      · change max (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) - max (-x.1.1) (-y.1.1) = max (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + min x.1.1 y.1.1
        omega
