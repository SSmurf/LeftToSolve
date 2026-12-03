import OMAStatements.S_mo_294898
import Mathlib

namespace OMA.Aux294898
open Configuration OMA.S_mo_294898

variable (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
  [∀ (p : P) (l : L), Decidable (p ∈ l)]

omit [Fintype P] [Fintype L] in
lemma vec_sq (l : L) (p : P) : vec P L l p ^ 2
    = if p ∈ l then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
  unfold vec
  split_ifs
  · rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  · norm_num

omit [Fintype P] [Fintype L] in
lemma vec_mul (l l' : L) (p : P) : vec P L l p * vec P L l' p
    = if p ∈ l ∧ p ∈ l' then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
  unfold vec
  by_cases h1 : p ∈ l
  · by_cases h2 : p ∈ l'
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, div_mul_div_comm, one_mul,
        Real.mul_self_sqrt (by positivity)]
    · rw [if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]

lemma card_line (l : L) :
    (Finset.univ.filter (fun p : P => p ∈ l)).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.pointCount_eq (P := P) l, pointCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma vec_inj : Function.Injective (vec P L) := by
  intro l l' h
  by_contra hne
  have hmem : ∀ p, p ∈ l → p ∈ l' := by
    intro p hp
    by_contra hp'
    have := congrFun h p
    unfold vec at this
    rw [if_pos hp, if_neg hp'] at this
    have hpos : (0:ℝ) < 1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1) := by positivity
    linarith
  have h2 : 1 < Fintype.card {p : P // p ∈ l} := by
    have := ProjectivePlane.two_lt_pointCount (P := P) l
    rw [pointCount, Nat.card_eq_fintype_card] at this
    omega
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩, h12⟩ := Fintype.one_lt_card_iff.mp h2
  rcases Nondegenerate.eq_or_eq hp1 hp2 (hmem p1 hp1) (hmem p2 hp2) with h | h
  · exact h12 (Subtype.ext h)
  · exact hne h

end OMA.Aux294898

open Configuration OMA.S_mo_294898 OMA.Aux294898 in
theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  refine ⟨ProjectivePlane.card_points (P := P) (L := L),
    ProjectivePlane.card_lines (P := P) (L := L), vec_inj P L, ?_, ?_⟩
  · intro l
    simp_rw [vec_sq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_line]
    push_cast
    field_simp
  · intro l l' hne
    simp_rw [vec_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card = 1 := by
      obtain ⟨q, hq, huniq⟩ := HasPoints.existsUnique_point (P := P) (L := L) l l' hne
      rw [Finset.card_eq_one]
      refine ⟨q, ?_⟩
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hp⟩
        exact huniq p hp
      · rintro rfl
        exact ⟨Finset.mem_univ _, hq⟩
    rw [hcard]
    simp
