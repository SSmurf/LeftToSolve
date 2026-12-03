import OMAStatements.S_mo_264734
import Mathlib

namespace OMA.S_mo_264734.Proof

open OMA.S_mo_264734

theorem part1 (n d : ℕ) (X : Matrix (Fin n) (Fin d) Bool) (a : Fin d) :
    n ≤ constantRows X + ∑ j, distance X a j := by
  have key : ∀ i : Fin n, 1 ≤ (if ∀ j k, X i j = X i k then 1 else 0) +
      ∑ j, (if X i a = X i j then 0 else 1) := by
    intro i
    by_cases hc : ∀ j k, X i j = X i k
    · rw [if_pos hc]
      exact Nat.le_add_right _ _
    · have : ∃ j, X i a ≠ X i j := by
        by_contra hcon
        push Not at hcon
        exact hc fun j k => (hcon j).symm.trans (hcon k)
      obtain ⟨j, hj⟩ := this
      have h1 : (if X i a = X i j then 0 else 1) ≤ ∑ j, (if X i a = X i j then 0 else 1) :=
        Finset.single_le_sum (f := fun j => if X i a = X i j then 0 else 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [if_neg hj] at h1
      exact le_trans h1 (Nat.le_add_left _ _)
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, ((if ∀ j k, X i j = X i k then 1 else 0) +
          ∑ j, (if X i a = X i j then 0 else 1)) := Finset.sum_le_sum fun i _ => key i
    _ = constantRows X + ∑ j, distance X a j := by
        simp only [constantRows, distance, Finset.sum_add_distrib]
        rw [Finset.sum_comm]

theorem part2 (n d : ℕ) (X : Matrix (Fin n) (Fin d) Bool) (a b c : Fin d) :
    2 * constantRows X + distance X a b + distance X b c + distance X c a ≤ 2 * n := by
  have key : ∀ i : Fin n, 2 * (if ∀ j k, X i j = X i k then 1 else 0) +
      (if X i a = X i b then 0 else 1) + (if X i b = X i c then 0 else 1) +
      (if X i c = X i a then 0 else 1) ≤ 2 := by
    intro i
    by_cases hc : ∀ j k, X i j = X i k
    · rw [if_pos hc, if_pos (hc a b), if_pos (hc b c), if_pos (hc c a)]
    · rw [if_neg hc]
      cases X i a <;> cases X i b <;> cases X i c <;> simp
  calc 2 * constantRows X + distance X a b + distance X b c + distance X c a
      = ∑ i : Fin n, (2 * (if ∀ j k, X i j = X i k then 1 else 0) +
          (if X i a = X i b then 0 else 1) + (if X i b = X i c then 0 else 1) +
          (if X i c = X i a then 0 else 1)) := by
        simp only [constantRows, distance, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => key i
    _ = 2 * n := by simp [mul_comm]

theorem part3 (n d : ℕ) (X : Matrix (Fin n) (Fin d) Bool) (a b u v : Fin d) :
    2 * constantRows X + distance X a b + distance X u v + columnSum X u + columnSum X v ≤
      2 * n + columnSum X a + columnSum X b := by
  have key : ∀ i : Fin n, 2 * (if ∀ j k, X i j = X i k then 1 else 0) +
      (if X i a = X i b then 0 else 1) + (if X i u = X i v then 0 else 1) +
      (X i u).toNat + (X i v).toNat ≤ 2 + (X i a).toNat + (X i b).toNat := by
    intro i
    by_cases hc : ∀ j k, X i j = X i k
    · rw [if_pos hc, if_pos (hc a b), if_pos (hc u v), hc u a, hc v a, hc b a]
    · rw [if_neg hc]
      cases X i a <;> cases X i b <;> cases X i u <;> cases X i v <;> simp
  calc 2 * constantRows X + distance X a b + distance X u v + columnSum X u + columnSum X v
      = ∑ i : Fin n, (2 * (if ∀ j k, X i j = X i k then 1 else 0) +
          (if X i a = X i b then 0 else 1) + (if X i u = X i v then 0 else 1) +
          (X i u).toNat + (X i v).toNat) := by
        simp only [constantRows, distance, columnSum, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, (2 + (X i a).toNat + (X i b).toNat) :=
        Finset.sum_le_sum fun i _ => key i
    _ = 2 * n + columnSum X a + columnSum X b := by
        simp [columnSum, Finset.sum_add_distrib, mul_comm]

end OMA.S_mo_264734.Proof

open OMA.S_mo_264734.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_264734.main :=
  fun n d X => ⟨part1 n d X, part2 n d X, part3 n d X⟩
