import OMAStatements.S_mo_204541
import Mathlib

namespace OMA.Aux204541

open OMA.S_mo_204541 MvPolynomial

def S : Set (Fin 1 → ℝ) := {fun _ => -1}

def T : Set (Fin 1 → ℝ) := {fun _ => 1}

lemma disj : Disjoint S T := by
  rw [Set.disjoint_iff]
  rintro p ⟨hS, hT⟩
  have h1 : p = fun _ => -1 := hS
  have h2 : p = fun _ => 1 := hT
  have h3 := congrFun (h1.symm.trans h2) 0
  norm_num at h3

lemma union : S ∪ T = cube 1 1 := by
  ext p
  constructor
  · rintro (h | h)
    · have h1 : p = fun _ => -1 := h
      intro i
      left
      rw [h1]
    · have h1 : p = fun _ => 1 := h
      intro i
      right
      rw [h1]
  · intro h
    rcases h 0 with h0 | h0
    · left
      change p = fun _ => -1
      funext i
      rw [Subsingleton.elim i 0, h0]
    · right
      change p = fun _ => 1
      funext i
      rw [Subsingleton.elim i 0, h0]

lemma jumps_empty (p : Fin 1 → ℝ) : jumps 1 p = ∅ := by
  ext q
  simp only [jumps, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, -⟩
  rw [Fin.sum_univ_one] at h2
  rcases h1 0 with h | h | h <;> rw [h] at h2 <;> norm_num at h2

lemma sens_zero (A B : Set (Fin 1 → ℝ)) : sensitivity 1 A B = 0 := by
  unfold sensitivity
  simp only [jumps_empty, Set.empty_inter, Set.ncard_empty]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [ciSup_of_empty]
    rfl
  · exact ciSup_const

lemma deg_pos (a b : ℝ) (F G : MvPolynomial (Fin 1) ℝ) (h : fits a b S T F G) :
    1 ≤ F.totalDegree ∧ 1 ≤ G.totalDegree := by
  obtain ⟨hS, hT⟩ := h
  have hs := hS (fun _ => -1) rfl
  have ht := hT (fun _ => 1) rfl
  constructor
  · by_contra hd
    have h0 : F.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0] at hs ht
    simp only [eval_C] at hs ht
    exact ht.1 hs.1
  · by_contra hd
    have h0 : G.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0] at hs ht
    simp only [eval_C] at hs ht
    exact hs.2 ht.2

lemma fits0 : fits 0 1 S T (X 0 + 1) (X 0) := by
  constructor
  · intro p hp
    have h1 : p = fun _ => -1 := hp
    rw [h1]
    simp
    norm_num
  · intro p hp
    have h1 : p = fun _ => 1 := hp
    rw [h1]
    simp

end OMA.Aux204541

open OMA.Aux204541 OMA.S_mo_204541 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_204541.main := by
  rintro ⟨c, hc, h⟩
  have hF : (X 0 + 1 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    simp
  have hG : (X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    rw [totalDegree_X]
  have key := h 1 1 0 1 S T (X 0 + 1) (X 0) one_ne_zero zero_ne_one disj union fits0
    (fun F' G' hf => by
      obtain ⟨h1, h2⟩ := deg_pos 0 1 F' G' hf
      exact ⟨hF.trans h1, hG.trans h2⟩)
  rw [sens_zero, sens_zero] at key
  have h1 := (deg_pos 0 1 _ _ fits0).1
  have h2 : (1 : ℝ) ≤ max ((X 0 + 1 : MvPolynomial (Fin 1) ℝ).totalDegree : ℝ)
      ((X 0 : MvPolynomial (Fin 1) ℝ).totalDegree : ℝ) :=
    le_max_of_le_left (by exact_mod_cast h1)
  have h3 : (max ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ)) ^ c = 0 := by
    rw [max_self, Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [h3] at key
  linarith
