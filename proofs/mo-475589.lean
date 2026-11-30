import OMAStatements.S_mo_475589
import Mathlib

namespace OMA.S_mo_475589.Proof
open Real

noncomputable def x0 : ℝ := Real.sqrt 2

noncomputable def u : Circle := Circle.exp (2 * π * x0)

noncomputable def rho : ℝ := dist u 1 / 2

def R : Set ℕ := {n | rho ≤ dist (Circle.exp (2 * π * x0 * n)) 1}

lemma dist_mul_self (z w : Circle) : dist (z * w) z = dist w 1 := by
  change dist ((z * w : Circle) : ℂ) (z : ℂ) = dist (w : ℂ) ((1 : Circle) : ℂ)
  rw [Complex.dist_eq, Complex.dist_eq]
  have h : ((z * w : Circle) : ℂ) - z = z * ((w : ℂ) - ((1 : Circle) : ℂ)) := by
    push_cast
    ring
  rw [h, norm_mul, Circle.norm_coe, one_mul]

lemma step (n : ℕ) : n ∈ R ∨ n + 1 ∈ R := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  simp only [R, Set.mem_ofPred_eq, not_le] at h1 h2
  have e : Circle.exp (2 * π * x0 * ((n + 1 : ℕ) : ℝ)) = Circle.exp (2 * π * x0 * n) * u := by
    rw [u, ← Circle.exp_add]
    congr 1
    push_cast
    ring
  rw [e] at h2
  have h3 := dist_mul_self (Circle.exp (2 * π * x0 * n)) u
  have h4 := dist_triangle (Circle.exp (2 * π * x0 * n) * u) 1 (Circle.exp (2 * π * x0 * n))
  rw [dist_comm 1] at h4
  have h5 : dist u 1 = 2 * rho := by rw [rho]; ring
  linarith

lemma count (n : ℕ) : n ≤ 2 * (R ∩ Set.Icc 1 n).ncard + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih _ =>
    obtain ⟨r, hr, hrR⟩ : ∃ r, (r = n + 1 ∨ r = n + 2) ∧ r ∈ R := by
      rcases step (n + 1) with h | h
      · exact ⟨n + 1, Or.inl rfl, h⟩
      · exact ⟨n + 2, Or.inr rfl, h⟩
    have hsub : insert r (R ∩ Set.Icc 1 n) ⊆ R ∩ Set.Icc 1 (n + 2) := by
      intro y hy
      rcases hy with hy | ⟨hy1, hy2⟩
      · subst hy
        exact ⟨hrR, by simp only [Set.mem_Icc]; omega⟩
      · exact ⟨hy1, by simp only [Set.mem_Icc] at hy2 ⊢; omega⟩
    have hfin : (R ∩ Set.Icc 1 (n + 2)).Finite := (Set.finite_Icc 1 (n + 2)).inter_of_right R
    have hfin' : (R ∩ Set.Icc 1 n).Finite := (Set.finite_Icc 1 n).inter_of_right R
    have h1 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_insert_of_notMem
      (by simp only [Set.mem_inter_iff, Set.mem_Icc]; omega) hfin'] at h1
    omega

lemma rho_pos : 0 < rho := by
  have hu : u ≠ 1 := by
    intro h
    rw [u, Circle.exp_eq_one] at h
    obtain ⟨m, hm⟩ := h
    have hx : x0 = m := by
      have hpi := Real.pi_pos
      have : 2 * π * (x0 - m) = 0 := by linarith
      have h2 : x0 - m = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      linarith
    exact irrational_sqrt_two.ne_int m hx
  have := dist_pos.2 hu
  rw [rho]
  positivity

end OMA.S_mo_475589.Proof

open OMA.S_mo_475589 OMA.S_mo_475589.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475589.main) := by
  intro h
  have hdens : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * n ≤ ((R ∩ Set.Icc 1 n).ncard : ℝ) := by
    refine ⟨1 / 4, by norm_num, 2, fun n hn => ?_⟩
    have h1 := count n
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (n : ℝ) ≤ 2 * ((R ∩ Set.Icc 1 n).ncard : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hd := h R hdens x0 irrational_sqrt_two
  obtain ⟨w, ⟨r, hr, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 (hd 1) rho rho_pos
  rw [dist_comm] at hw
  exact absurd hr (not_le.2 hw)
