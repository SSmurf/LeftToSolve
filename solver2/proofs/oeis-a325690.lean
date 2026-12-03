import OMAStatements.S_oeis_a325690
import Mathlib

namespace OMA.A325690Aux

open Finset

/-- Splitting the count by whether the largest part is the sum of the other two. -/
lemma split (n : ℕ) :
    ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).card =
      OMA.S_oeis_a325690.a n +
      ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 = t.2.1 + t.2.2).card := by
  rw [OMA.S_oeis_a325690.a, ← Finset.card_filter_add_card_filter_not
    (p := fun t : ℕ × ℕ × ℕ => t.1 ≠ t.2.1 + t.2.2), Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext t; simp only [mem_filter]; tauto
  · ext t; simp only [mem_filter, ne_eq, not_not]; tauto

lemma stepB (n : ℕ) :
    ((Icc 1 (n + 6) ×ˢ Icc 1 (n + 6) ×ˢ Icc 1 (n + 6)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 6 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).card =
      ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).card + (n + 3) := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun t : ℕ × ℕ × ℕ => 3 ≤ t.2.2)]
  have h1 : ((((Icc 1 (n + 6) ×ˢ Icc 1 (n + 6) ×ˢ Icc 1 (n + 6)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 6 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).filter
          fun t : ℕ × ℕ × ℕ => 3 ≤ t.2.2)).card =
      ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).card := by
    apply Finset.card_nbij' (fun t => (t.1 - 2, t.2.1 - 2, t.2.2 - 2))
      (fun t => (t.1 + 2, t.2.1 + 2, t.2.2 + 2))
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true, coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true, coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true] at h
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
  have h2 : ((((Icc 1 (n + 6) ×ˢ Icc 1 (n + 6) ×ˢ Icc 1 (n + 6)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 6 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).filter
          fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.2.2).filter fun t : ℕ × ℕ × ℕ => t.2.2 = 1).card =
      (Icc 1 ((n + 5) / 2)).card := by
    apply Finset.card_nbij' (fun t => t.2.1) (fun y => (n + 5 - y, y, 1))
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true, coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · intro y h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true,
        coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true] at h
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · intro y _
      rfl
  have h3 : ((((Icc 1 (n + 6) ×ˢ Icc 1 (n + 6) ×ˢ Icc 1 (n + 6)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 6 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).filter
          fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.2.2).filter fun t : ℕ × ℕ × ℕ => ¬ t.2.2 = 1).card =
      (Icc 2 ((n + 4) / 2)).card := by
    apply Finset.card_nbij' (fun t => t.2.1) (fun y => (n + 4 - y, y, 2))
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true, coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · intro y h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true,
        coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true] at h
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · intro y _
      rfl
  have h23 : (((Icc 1 (n + 6) ×ˢ Icc 1 (n + 6) ×ˢ Icc 1 (n + 6)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 6 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1).filter
          fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.2.2).card = n + 3 := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun t : ℕ × ℕ × ℕ => t.2.2 = 1),
      h2, h3, Nat.card_Icc, Nat.card_Icc]
    omega
  rw [h1, h23]

lemma stepC (n : ℕ) :
    ((Icc 1 (n + 4) ×ˢ Icc 1 (n + 4) ×ˢ Icc 1 (n + 4)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 4 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 = t.2.1 + t.2.2).card =
      ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 = t.2.1 + t.2.2).card +
        (1 - n % 2) := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun t : ℕ × ℕ × ℕ => 2 ≤ t.2.2)]
  have h1 : (((Icc 1 (n + 4) ×ˢ Icc 1 (n + 4) ×ˢ Icc 1 (n + 4)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 4 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 = t.2.1 + t.2.2).filter
          fun t : ℕ × ℕ × ℕ => 2 ≤ t.2.2).card =
      ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 = t.2.1 + t.2.2).card := by
    apply Finset.card_nbij' (fun t => (t.1 - 2, t.2.1 - 1, t.2.2 - 1))
      (fun t => (t.1 + 2, t.2.1 + 1, t.2.2 + 1))
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true, coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true, coe_Icc, Set.mem_Icc] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true] at h
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
  have h2 : (((Icc 1 (n + 4) ×ˢ Icc 1 (n + 4) ×ˢ Icc 1 (n + 4)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = n + 4 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 = t.2.1 + t.2.2).filter
          fun t : ℕ × ℕ × ℕ => ¬ 2 ≤ t.2.2).card =
      ((range 1).filter fun _ => n % 2 = 0).card := by
    apply Finset.card_nbij' (fun _ => 0) (fun _ => ((n + 4) / 2, (n + 2) / 2, 1))
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true, mem_range] at h ⊢
      omega
    · intro y h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true,
        mem_range, coe_range, Set.mem_Iio] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq, and_true] at h
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
    · intro y h
      simp only [coe_filter, Set.mem_ofPred_eq, and_true, mem_filter, mem_range] at h
      show 0 = y
      omega
  rw [h1, h2]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]; decide
  · rw [h]; simp

lemma step (m : ℕ) :
    (OMA.S_oeis_a325690.a (m + 12) : ℤ) =
      OMA.S_oeis_a325690.a m + 2 * m + 9 + 3 * ((m % 2 : ℕ) : ℤ) := by
  have e1 := split (m + 12)
  have e0 := split m
  have b1 := stepB (m + 6)
  have b0 := stepB m
  have c2 := stepC (m + 8)
  have c1 := stepC (m + 4)
  have c0 := stepC m
  rw [show m + 6 + 6 = m + 12 by ring] at b1
  rw [show m + 8 + 4 = m + 12 by ring] at c2
  rw [show m + 4 + 4 = m + 8 by ring] at c1
  have p1 : (m + 8) % 2 = m % 2 := by omega
  have p2 : (m + 4) % 2 = m % 2 := by omega
  rw [p1] at c2
  rw [p2] at c1
  have hm : m % 2 ≤ 1 := by omega
  zify [hm] at *
  linarith

lemma small : ∀ m < 21, OMA.S_oeis_a325690.a m =
    [0, 0, 0, 1, 0, 2, 2, 4, 3, 7, 6, 10, 9, 14, 13, 19, 17, 24, 23, 30, 28].getD m 0 := by
  decide +kernel

lemma recur (n : ℕ) (hn : 8 < n) :
    (OMA.S_oeis_a325690.a n : ℤ) =
      OMA.S_oeis_a325690.a (n - 2) + OMA.S_oeis_a325690.a (n - 3) +
        OMA.S_oeis_a325690.a (n - 4) - OMA.S_oeis_a325690.a (n - 5) -
        OMA.S_oeis_a325690.a (n - 6) - OMA.S_oeis_a325690.a (n - 7) +
        OMA.S_oeis_a325690.a (n - 9) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n ≤ 20
    · have v := small
      interval_cases n <;> simp [v]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
      have ihk := ih k (by omega) (by omega)
      have e : ∀ i ≤ 9, k + 12 - i = (k - i) + 12 := fun i hi => by omega
      rw [e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num), e 5 (by norm_num),
        e 6 (by norm_num), e 7 (by norm_num), e 9 (by norm_num), step, step, step, step, step,
        step, step, step]
      have q : ∀ i ≤ 9, ((k - i : ℕ) : ℤ) = (k : ℤ) - i := fun i hi => by omega
      rw [q 2 (by norm_num), q 3 (by norm_num), q 4 (by norm_num), q 5 (by norm_num),
        q 6 (by norm_num), q 7 (by norm_num), q 9 (by norm_num)]
      have r2 : (k - 2) % 2 = k % 2 := by omega
      have r3 : (k - 3) % 2 = 1 - k % 2 := by omega
      have r4 : (k - 4) % 2 = k % 2 := by omega
      have r5 : (k - 5) % 2 = 1 - k % 2 := by omega
      have r6 : (k - 6) % 2 = k % 2 := by omega
      have r7 : (k - 7) % 2 = 1 - k % 2 := by omega
      have r9 : (k - 9) % 2 = 1 - k % 2 := by omega
      have hk : k % 2 ≤ 1 := by omega
      rw [r2, r3, r4, r5, r6, r7, r9]
      push_cast [hk]
      linarith

end OMA.A325690Aux

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a325690.main := by
  refine ⟨OMA.A325690Aux.recur, ?_⟩
  have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℤ) =
      1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 9 := by ring
  have hN : (X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) =
      X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 := by ring
  rw [hD, hN]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow, coeff_one, coeff_X]
  by_cases hn : 8 < n
  · have r := OMA.A325690Aux.recur n hn
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 9 ≤ n by omega,
      if_true, show n ≠ 3 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega,
      show n ≠ 7 by omega, if_false]
    linarith
  · have v := OMA.A325690Aux.small
    interval_cases n <;> simp [v]
