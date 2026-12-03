import OMAStatements.S_mo_208081
import Mathlib

namespace OMA.Aux208081
open MvPolynomial OMA.S_mo_208081

variable {k : Type} [Field k] {n : ℕ}

theorem hc_X_mul (i : Fin n) (p : MvPolynomial (Fin n) k) (e : ℕ) :
    homogeneousComponent (e + 1) (X i * p) = X i * homogeneousComponent e p := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul', coeff_homogeneousComponent]
  by_cases hi : i ∈ m.support
  · simp only [if_pos hi]
    have hm : m = (m - Finsupp.single i 1) + Finsupp.single i 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))).symm
    have hd : m.degree = (m - Finsupp.single i 1).degree + 1 := by
      conv_lhs => rw [hm]
      rw [map_add, Finsupp.degree_single]
    by_cases h1 : (m - Finsupp.single i 1).degree = e
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  · simp only [if_neg hi]
    simp

theorem decomp (g : MvPolynomial (Fin n) k) :
    ∃ w : Fin n → MvPolynomial (Fin n) k, g = C (constantCoeff g) + ∑ i, X i * w i := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨w1, h1⟩ := hp
    obtain ⟨w2, h2⟩ := hq
    refine ⟨fun i => w1 i + w2 i, ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    linear_combination h1 + h2
  | mul_X p i _ =>
    refine ⟨fun l => if l = i then p else 0, ?_⟩
    simp [mul_comm]

theorem homog_decomp (g : MvPolynomial (Fin n) k) (e : ℕ) (hg : g.IsHomogeneous (e + 1)) :
    ∃ v : Fin n → MvPolynomial (Fin n) k, (∀ i, (v i).IsHomogeneous e) ∧ g = ∑ i, X i * v i := by
  obtain ⟨w, hw⟩ := decomp g
  have hc : constantCoeff g = 0 := by
    rw [constantCoeff_eq]; exact hg.coeff_eq_zero (by simp)
  rw [hc, map_zero, zero_add] at hw
  refine ⟨fun i => homogeneousComponent e (w i),
    fun i => homogeneousComponent_isHomogeneous e _, ?_⟩
  calc g = homogeneousComponent (e + 1) g := (homogeneousComponent_eq_self hg).symm
    _ = homogeneousComponent (e + 1) (∑ i, X i * w i) := by rw [← hw]
    _ = ∑ i, X i * homogeneousComponent e (w i) := by
        rw [map_sum]; simp only [hc_X_mul]

theorem restrict_eq (j : Fin n) (f : MvPolynomial (Fin n) k) :
    restrict j f = bind₁ (fun i => if i = j then (0 : MvPolynomial (Fin n) k) else X i) f := rfl

theorem restrict_hom (j : Fin n) (u : MvPolynomial (Fin n) k) (a : ℕ) (h : u.IsHomogeneous a) :
    (restrict j u).IsHomogeneous a := by
  have h1 := h.aeval (S := k) (n := 1)
    (fun i => if i = j then (0 : MvPolynomial (Fin n) k) else X i)
    (fun i => by
      split_ifs
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _)
  rw [one_mul] at h1
  exact h1

theorem restrict_dvd (j : Fin n) (f : MvPolynomial (Fin n) k) :
    ∃ w : MvPolynomial (Fin n) k, f - restrict j f = X j * w := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [restrict_eq]⟩
  | add p q hp hq =>
    obtain ⟨w1, h1⟩ := hp
    obtain ⟨w2, h2⟩ := hq
    refine ⟨w1 + w2, ?_⟩
    rw [restrict_eq] at h1 h2 ⊢
    rw [map_add]
    linear_combination h1 + h2
  | mul_X p i hp =>
    obtain ⟨w, hw⟩ := hp
    rw [restrict_eq] at hw ⊢
    rw [map_mul, bind₁_X_right]
    by_cases hij : i = j
    · subst hij
      exact ⟨p, by rw [if_pos rfl]; ring⟩
    · exact ⟨w * X i, by rw [if_neg hij]; linear_combination X i * hw⟩

theorem rep_n (f : MvPolynomial (Fin n) k) (d : ℕ) (hd : 2 ≤ d) (hf : f.IsHomogeneous d) :
    IsRep f n := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨v, hv, hfv⟩ := homog_decomp f e hf
  exact ⟨fun i => X i, v, fun i => ⟨1, le_refl _, isHomogeneous_X _ i⟩,
    fun i => ⟨e, by omega, hv i⟩, hfv⟩

theorem rep_restrict (j : Fin n) (f : MvPolynomial (Fin n) k) (h : ℕ) (hr : IsRep f h) :
    IsRep (restrict j f) h := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hr
  refine ⟨fun i => restrict j (u i), fun i => restrict j (v i), fun i => ?_, fun i => ?_, ?_⟩
  · obtain ⟨a, ha, hh⟩ := hu i
    exact ⟨a, ha, restrict_hom j _ a hh⟩
  · obtain ⟨b, hb, hh⟩ := hv i
    exact ⟨b, hb, restrict_hom j _ b hh⟩
  · simp only [restrict_eq, map_sum, map_mul]

theorem rep_succ (j : Fin n) (f : MvPolynomial (Fin n) k) (d : ℕ) (hd : 2 ≤ d)
    (hf : f.IsHomogeneous d) (h : ℕ) (hr : IsRep (restrict j f) h) : IsRep f (h + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨w, hw⟩ := restrict_dvd j f
  have hq : f - restrict j f = X j * homogeneousComponent e w := by
    have hh : (f - restrict j f).IsHomogeneous (e + 1) := hf.sub (restrict_hom j f _ hf)
    calc f - restrict j f = homogeneousComponent (e + 1) (f - restrict j f) :=
          (homogeneousComponent_eq_self hh).symm
      _ = homogeneousComponent (e + 1) (X j * w) := by rw [hw]
      _ = X j * homogeneousComponent e w := hc_X_mul j w e
  obtain ⟨u, v, hu, hv, huv⟩ := hr
  refine ⟨Fin.cons (X j) u, Fin.cons (homogeneousComponent e w) v, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨1, le_refl _, by simpa using isHomogeneous_X k j⟩
    · simpa using hu i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨e, by omega, by simpa using homogeneousComponent_isHomogeneous e w⟩
    · simpa using hv i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← huv, ← hq]; ring

end OMA.Aux208081

open OMA.Aux208081 OMA.S_mo_208081 in
theorem OMA.solution : type_of% @OMA.S_mo_208081.main := by
  intro k _ n f d hd hf j
  have h3 : IsRep f n := rep_n f d hd hf
  have hmem : IsRep f (schmidtRank f) := Nat.sInf_mem (s := {h | IsRep f h}) ⟨n, h3⟩
  have hr3 : IsRep (restrict j f) n := rep_n _ d hd (restrict_hom j f d hf)
  have hmem' : IsRep (restrict j f) (schmidtRank (restrict j f)) := Nat.sInf_mem (s := {h | IsRep (restrict j f) h}) ⟨n, hr3⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 : schmidtRank f ≤ schmidtRank (restrict j f) + 1 :=
      Nat.sInf_le (s := {h | IsRep f h}) (rep_succ j f d hd hf _ hmem')
    omega
  · exact Nat.sInf_le (s := {h | IsRep (restrict j f) h}) (rep_restrict j f _ hmem)
  · exact Nat.sInf_le (s := {h | IsRep f h}) h3
