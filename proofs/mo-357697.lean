import OMAStatements.S_mo_357697
import Mathlib

namespace OMA.Aux357697

open Complex OMA.S_mo_357697

/-- A quadratic form vanishing on corner quadruples of squares. -/
def P (x : ℂ × ℂ × ℂ × ℂ) : ℂ :=
  4 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2) - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) ^ 2

lemma P_of_square (x : ℂ × ℂ × ℂ × ℂ) (h : IsSquareQuad x) : P x = 0 := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨w, v, hset⟩ := h
  simp only at hset
  by_cases hv : v = 0
  · subst hv
    have hall : ∀ y ∈ ({x1, x2, x3, x4} : Set ℂ), y = w := by
      intro y hy
      rw [hset] at hy
      simpa using hy
    have h1 := hall x1 (by simp)
    have h2 := hall x2 (by simp)
    have h3 := hall x3 (by simp)
    have h4 := hall x4 (by simp)
    rw [h1, h2, h3, h4]
    simp only [P]
    ring
  · have hI1 : (1 : ℂ) - I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hI2 : (1 : ℂ) + I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have d12 : w + v ≠ w + I * v := fun h => mul_ne_zero hI1 hv (by linear_combination h)
    have d13 : w + v ≠ w - v := fun h => mul_ne_zero two_ne_zero hv (by linear_combination h)
    have d14 : w + v ≠ w - I * v := fun h => mul_ne_zero hI2 hv (by linear_combination h)
    have d23 : w + I * v ≠ w - v := fun h => mul_ne_zero hI2 hv (by linear_combination h)
    have d24 : w + I * v ≠ w - I * v := fun h => mul_ne_zero h2I hv (by linear_combination h)
    have d34 : w - v ≠ w - I * v :=
      fun h => mul_ne_zero hI1 hv (by linear_combination (-1 : ℂ) * h)
    let sx : Multiset ℂ := x1 ::ₘ x2 ::ₘ x3 ::ₘ {x4}
    let sc : Multiset ℂ := (w + v) ::ₘ (w + I * v) ::ₘ (w - v) ::ₘ {w - I * v}
    have hfin : sx.toFinset = sc.toFinset := by
      apply Finset.coe_injective
      simp only [sx, sc, Multiset.toFinset_cons, Multiset.toFinset_singleton, Finset.coe_insert,
        Finset.coe_singleton]
      exact hset
    have hscnd : sc.Nodup := by
      simp only [sc, Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, not_or]
      exact ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34, trivial⟩
    have hsxnd : sx.Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup, hfin,
        Multiset.toFinset_card_eq_card_iff_nodup.2 hscnd]
      rfl
    have heq : sx = sc := by
      have h := congrArg Finset.val hfin
      rwa [Multiset.toFinset_val, Multiset.toFinset_val, hsxnd.dedup, hscnd.dedup] at h
    have hs1 := congrArg Multiset.sum heq
    have hs2 := congrArg (fun s => (s.map (fun y => y ^ 2)).sum) heq
    simp only [sx, sc, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_cons,
      Multiset.map_singleton] at hs1 hs2
    simp only [P]
    have hI : I ^ 2 = -1 := I_sq
    linear_combination 4 * hs2 - (x1 + x2 + x3 + x4 + 4 * w) * hs1 + 8 * v ^ 2 * hI

lemma same (f : ℂ × ℂ × ℂ × ℂ → ℝ) (hfc : Continuous f) (hPf : ∀ x, P x ≠ 0 → f x ≠ 0)
    (x : ℂ × ℂ × ℂ × ℂ) (hx : f x ≠ 0) : 0 < f x ↔ 0 < f (1, 0, 0, 0) := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  let γ : ℂ → ℂ × ℂ × ℂ × ℂ :=
    fun z => (x1 + z * (1 - x1), x2 - z * x2, x3 - z * x3, x4 - z * x4)
  have hγc : Continuous γ := by
    unfold γ
    fun_prop
  have hγ0 : γ 0 = (x1, x2, x3, x4) := by simp [γ]
  have hγ1 : γ 1 = (1, 0, 0, 0) := by simp [γ]
  let Q : Polynomial ℂ := Polynomial.C (P (1 - x1, -x2, -x3, -x4)) * Polynomial.X ^ 2
    + Polynomial.C (3 - P (1 - x1, -x2, -x3, -x4) - P (x1, x2, x3, x4)) * Polynomial.X
    + Polynomial.C (P (x1, x2, x3, x4))
  have hQ : ∀ z, Q.eval z = P (γ z) := by
    intro z
    simp only [Q, γ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, P]
    ring
  have hP1 : P (1, 0, 0, 0) = 3 := by
    simp only [P]
    norm_num
  have hQ1 : Q.eval 1 ≠ 0 := by
    rw [hQ, hγ1, hP1]
    norm_num
  have hQne : Q ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hQ1
    exact hQ1 rfl
  let S : Set ℂ := {z | Q.eval z = 0 ∧ z ≠ 0}
  have hSfin : S.Finite := by
    apply (Q.roots.toFinset.finite_toSet).subset
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne]
    exact hz.1
  have hconn : IsPreconnected Sᶜ :=
    (hSfin.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have h0S : (0 : ℂ) ∈ Sᶜ := fun h => h.2 rfl
  have h1S : (1 : ℂ) ∈ Sᶜ := fun h => hQ1 h.1
  have hnz : ∀ z ∈ Sᶜ, f (γ z) ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hγ0]
      exact hx
    · apply hPf
      rw [← hQ]
      intro h
      exact hz ⟨h, hz0⟩
  have himg : IsPreconnected ((fun z => f (γ z)) '' Sᶜ) :=
    hconn.image _ (hfc.comp hγc).continuousOn
  have hy : f (1, 0, 0, 0) ≠ 0 := by
    apply hPf
    rw [hP1]
    norm_num
  have m0 : f (x1, x2, x3, x4) ∈ (fun z => f (γ z)) '' Sᶜ := ⟨0, h0S, by simp only [hγ0]⟩
  have m1 : f (1, 0, 0, 0) ∈ (fun z => f (γ z)) '' Sᶜ := ⟨1, h1S, by simp only [hγ1]⟩
  constructor
  · intro hpos
    by_contra hnp
    have hneg : f (1, 0, 0, 0) < 0 := lt_of_le_of_ne (not_lt.1 hnp) hy
    obtain ⟨z, hz, hfz⟩ := himg.Icc_subset m1 m0 ⟨hneg.le, hpos.le⟩
    exact hnz z hz hfz
  · intro hpos
    by_contra hnp
    have hneg : f (x1, x2, x3, x4) < 0 := lt_of_le_of_ne (not_lt.1 hnp) hx
    obtain ⟨z, hz, hfz⟩ := himg.Icc_subset m0 m1 ⟨hneg.le, hpos.le⟩
    exact hnz z hz hfz

end OMA.Aux357697

open OMA.Aux357697 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357697.main) := by
  rintro ⟨f, hfc, ⟨a, b, c, d, -, -, -, -, -, -, hneg⟩, hzero⟩
  have hPf : ∀ x, P x ≠ 0 → f x ≠ 0 := fun x hP h0 => hP (P_of_square x (hzero x h0))
  have h1 : f (a, b, c, d) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hneg
    exact lt_irrefl _ hneg
  have h2 : f (b, c, d, a) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hneg
    exact lt_irrefl _ hneg
  have k1 := same f hfc hPf _ h1
  have k2 := same f hfc hPf _ h2
  by_cases hp : 0 < f (1, 0, 0, 0)
  · have := mul_pos (k1.2 hp) (k2.2 hp)
    linarith
  · have n1 : f (a, b, c, d) < 0 := lt_of_le_of_ne (not_lt.1 (fun h => hp (k1.1 h))) h1
    have n2 : f (b, c, d, a) < 0 := lt_of_le_of_ne (not_lt.1 (fun h => hp (k2.1 h))) h2
    have := mul_pos_of_neg_of_neg n1 n2
    linarith
