import Mathlib

namespace BL

/-- The plane with the sup norm and the order whose positive cone is `{(a, b) | |b| ≤ a}`. -/
def F : Type := ℝ × ℝ

noncomputable instance : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
noncomputable instance : NormedSpace ℝ F := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : CompleteSpace F := inferInstanceAs (CompleteSpace (ℝ × ℝ))

noncomputable instance : Lattice F where
  le x y := x.1 + x.2 ≤ y.1 + y.2 ∧ x.1 - x.2 ≤ y.1 - y.2
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans x y z h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm x y h1 h2 := by
    apply Prod.ext <;> linarith [h1.1, h1.2, h2.1, h2.2]
  sup x y := ((max (x.1 + x.2) (y.1 + y.2) + max (x.1 - x.2) (y.1 - y.2)) / 2,
    (max (x.1 + x.2) (y.1 + y.2) - max (x.1 - x.2) (y.1 - y.2)) / 2)
  le_sup_left x y := by
    constructor
    · show x.1 + x.2 ≤ _ + _
      linarith [le_max_left (x.1 + x.2) (y.1 + y.2)]
    · show x.1 - x.2 ≤ _ - _
      linarith [le_max_left (x.1 - x.2) (y.1 - y.2)]
  le_sup_right x y := by
    constructor
    · show y.1 + y.2 ≤ _ + _
      linarith [le_max_right (x.1 + x.2) (y.1 + y.2)]
    · show y.1 - y.2 ≤ _ - _
      linarith [le_max_right (x.1 - x.2) (y.1 - y.2)]
  sup_le x y z h1 h2 := by
    constructor
    · show _ + _ ≤ z.1 + z.2
      linarith [max_le h1.1 h2.1]
    · show _ - _ ≤ z.1 - z.2
      linarith [max_le h1.2 h2.2]
  inf x y := ((min (x.1 + x.2) (y.1 + y.2) + min (x.1 - x.2) (y.1 - y.2)) / 2,
    (min (x.1 + x.2) (y.1 + y.2) - min (x.1 - x.2) (y.1 - y.2)) / 2)
  inf_le_left x y := by
    constructor
    · show _ + _ ≤ x.1 + x.2
      linarith [min_le_left (x.1 + x.2) (y.1 + y.2)]
    · show _ - _ ≤ x.1 - x.2
      linarith [min_le_left (x.1 - x.2) (y.1 - y.2)]
  inf_le_right x y := by
    constructor
    · show _ + _ ≤ y.1 + y.2
      linarith [min_le_right (x.1 + x.2) (y.1 + y.2)]
    · show _ - _ ≤ y.1 - y.2
      linarith [min_le_right (x.1 - x.2) (y.1 - y.2)]
  le_inf x y z h1 h2 := by
    constructor
    · show x.1 + x.2 ≤ _ + _
      linarith [le_min h1.1 h2.1]
    · show x.1 - x.2 ≤ _ - _
      linarith [le_min h1.2 h2.2]

theorem le_def (x y : F) : x ≤ y ↔ x.1 + x.2 ≤ y.1 + y.2 ∧ x.1 - x.2 ≤ y.1 - y.2 := Iff.rfl

theorem add_fst (x y : F) : (x + y).1 = x.1 + y.1 := rfl
theorem add_snd (x y : F) : (x + y).2 = x.2 + y.2 := rfl
theorem smul_fst (a : ℝ) (x : F) : (a • x).1 = a * x.1 := rfl
theorem smul_snd (a : ℝ) (x : F) : (a • x).2 = a * x.2 := rfl
theorem zero_fst : (0 : F).1 = 0 := rfl
theorem zero_snd : (0 : F).2 = 0 := rfl
theorem neg_fst (x : F) : (-x).1 = -x.1 := rfl
theorem neg_snd (x : F) : (-x).2 = -x.2 := rfl
theorem norm_def (x : F) : ‖x‖ = max |x.1| |x.2| := by
  show ‖(x : ℝ × ℝ)‖ = _
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

instance : IsOrderedAddMonoid F where
  add_le_add_left x y h z := by
    rw [le_def] at h ⊢
    simp only [add_fst, add_snd]
    constructor <;> linarith [h.1, h.2]

instance : PosSMulMono ℝ F where
  smul_le_smul_of_nonneg_left a ha x y h := by
    rw [le_def] at h ⊢
    simp only [smul_fst, smul_snd]
    constructor <;> nlinarith [h.1, h.2]

end BL
