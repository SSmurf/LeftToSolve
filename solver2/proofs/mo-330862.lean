import OMAStatements.S_mo_330862
import Mathlib

namespace OMA.Aux330862
open Polynomial

theorem core (k : ℕ) (hp : (k + 4).Prime) (n : ZMod (k + 4)) (hn : ¬ IsSquare n)
    (R : (ZMod (k + 4))[X])
    (hs : (X ^ (k + 3) - C n * X ^ (k + 1) + R).Splits) (hlt : 4 * R.natDegree + 10 < k + 4) :
    False := by
  haveI : Fact (k + 4).Prime := ⟨hp⟩
  classical
  have hn0 : n ≠ 0 := fun h => hn (h ▸ ⟨0, by simp⟩)
  have h2 : (2 : ZMod (k + 4)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (k + 4)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have c3 : ((k + 3 : ℕ) : ZMod (k + 4)) = -1 := by
    have := ZMod.natCast_self (k + 4)
    push_cast at this ⊢
    linear_combination this
  have c1 : ((k + 1 : ℕ) : ZMod (k + 4)) = -3 := by
    have := ZMod.natCast_self (k + 4)
    push_cast at this ⊢
    linear_combination this
  set d := R.natDegree with hd
  set Q : (ZMod (k + 4))[X] := X ^ (k + 3) - C n * X ^ (k + 1) + R with hQ
  set T : (ZMod (k + 4))[X] := X ^ 2 * R + X ^ 2 - C n with hT
  set U : (ZMod (k + 4))[X] := C (2 * n) * R - (X ^ 2 - C n) * (R + X * derivative R) with hU
  -- degree of Q
  have hQdeg : Q.natDegree = k + 3 := by
    have e1 : (X ^ (k + 3) - C n * X ^ (k + 1) : (ZMod (k + 4))[X]).natDegree = k + 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (by omega)
    rw [hQ, natDegree_add_eq_left_of_natDegree_lt, e1]
    rw [e1]; omega
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h] at hQdeg; simp at hQdeg
  have hcard : Multiset.card Q.roots = k + 3 := by
    rw [← hs.natDegree_eq_card_roots, hQdeg]
  -- T
  have hT0 : T ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp [hT] at this
    exact hn0 this
  have hTdeg : T.natDegree ≤ d + 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans ?_) ?_)) ?_)
    · rw [natDegree_X_pow]; omega
    · rw [natDegree_X_pow]; omega
    · rw [natDegree_C]; omega
  have hTroot : ∀ a : ZMod (k + 4), a ≠ 0 → eval a Q = 0 → eval a T = 0 := by
    intro a ha hQa
    have h1 : a ^ (k + 3) = 1 := ZMod.pow_card_sub_one_eq_one ha
    simp only [hQ, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hQa
    simp only [hT, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination a ^ 2 * hQa - (a ^ 2 - n) * h1
  -- U
  have hUdeg : U.natDegree ≤ d + 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega))
      (natDegree_mul_le.trans ?_))
    have e1 : (X ^ 2 - C n : (ZMod (k + 4))[X]).natDegree ≤ 2 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_X_pow]
      · rw [natDegree_C]; omega
    have e2 : (R + X * derivative R).natDegree ≤ d + 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans ?_))
      have := natDegree_derivative_le R
      rw [natDegree_X]; omega
    omega
  have hder : derivative Q = -X ^ (k + 2) + 3 * C n * X ^ k + derivative R := by
    have e3 : k + 3 - 1 = k + 2 := rfl
    have e4 : k + 1 - 1 = k := rfl
    simp only [hQ, derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_X_pow, zero_mul, zero_add, c3, c1, e3, e4, C_neg, C_1, C_ofNat]
    ring
  have hident : C (2 * n) * Q - (X ^ 2 - C n) * (Q + X * derivative Q) = U := by
    rw [hder, hU, hQ, C_mul, C_ofNat]
    ring
  have hU0 : U ≠ 0 := by
    intro h
    rw [h, sub_eq_zero] at hident
    have hdvd : (X ^ 2 - C n : (ZMod (k + 4))[X]) ∣ C (2 * n) * Q := ⟨_, hident⟩
    have hsp : (X ^ 2 - C n : (ZMod (k + 4))[X]).Splits :=
      Splits.of_dvd (hs.C_mul _) (mul_ne_zero (C_ne_zero.2 (mul_ne_zero h2 hn0)) hQ0) hdvd
    obtain ⟨a, ha⟩ := hsp.exists_eval_eq_zero (by
      rw [degree_X_pow_sub_C (by norm_num) n]; norm_num)
    simp only [eval_sub, eval_pow, eval_X, eval_C] at ha
    exact hn ⟨a, by linear_combination -ha⟩
  -- counting
  set S := Q.roots.toFinset with hS
  have h1 : ∑ a ∈ S, Q.roots.count a = k + 3 := by
    rw [hS, Multiset.toFinset_sum_count_eq, hcard]
  have hsub : S ⊆ insert 0 T.roots.toFinset := by
    intro a ha
    rw [hS, Multiset.mem_toFinset, mem_roots hQ0] at ha
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact Finset.mem_insert_of_mem
        (Multiset.mem_toFinset.2 ((mem_roots hT0).2 (hTroot a ha0 ha)))
  have h2' : S.card ≤ d + 3 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have e1 := Multiset.toFinset_card_le T.roots
    have e2 := card_roots' T
    omega
  have h3 : ∀ a ∈ S, Q.roots.count a ≤ U.roots.count a + 1 := by
    intro a _
    rw [count_roots, count_roots]
    obtain ⟨g, hg⟩ := pow_rootMultiplicity_dvd Q a
    set m := rootMultiplicity a Q with hm
    have d1 : (X - C a) ^ (m - 1) ∣ Q := (pow_dvd_pow _ (Nat.sub_le m 1)).trans ⟨g, hg⟩
    have d2 : (X - C a) ^ (m - 1) ∣ derivative Q := by
      rw [hg, derivative_mul, derivative_pow]
      exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _) _)
        (Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.sub_le m 1)) _)
    have d3 : (X - C a) ^ (m - 1) ∣ U := by
      rw [← hident]
      exact dvd_sub (Dvd.dvd.mul_left d1 _)
        (Dvd.dvd.mul_left (dvd_add d1 (Dvd.dvd.mul_left d2 _)) _)
    have := (le_rootMultiplicity_iff hU0).2 d3
    omega
  have h4 : ∑ a ∈ S, U.roots.count a ≤ d + 3 := by
    calc ∑ a ∈ S, U.roots.count a ≤ ∑ a ∈ S ∪ U.roots.toFinset, U.roots.count a :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ = Multiset.card U.roots := Multiset.sum_count_eq_card (fun a ha =>
          Finset.mem_union_right _ (Multiset.mem_toFinset.2 ha))
      _ ≤ d + 3 := (card_roots' U).trans hUdeg
  have h5 : ∑ a ∈ S, Q.roots.count a ≤ ∑ a ∈ S, U.roots.count a + S.card := by
    calc ∑ a ∈ S, Q.roots.count a ≤ ∑ a ∈ S, (U.roots.count a + 1) := Finset.sum_le_sum h3
      _ = ∑ a ∈ S, U.roots.count a + S.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

end OMA.Aux330862

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_330862.main := by
  intro p hp n hn R hs
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 4 := ⟨p - 4, by omega⟩
  exact OMA.Aux330862.core k hp n hn R hs hlt
