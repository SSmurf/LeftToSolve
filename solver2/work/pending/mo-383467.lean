import OMAStatements.S_mo_383467
import Mathlib

namespace OMA.Aux383467
open Nat

theorem sub_dvd (n : ℕ) (T : Finset ℕ) (hT : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 1) :
    ∏ i ∈ T, i ∣ (n - 1)! := by
  have h := Finset.prod_dvd_prod_of_subset T (Finset.Ico 1 (n - 1 + 1)) (fun i => i)
    (fun i hi => Finset.mem_Ico.2 ⟨(hT i hi).1, by have := (hT i hi).2; omega⟩)
  rwa [Finset.prod_Ico_id_eq_factorial] at h

theorem key (n : ℕ) (h5 : 5 < n) (hn : ¬ n.Prime) : 2 * n ∣ (n - 1)! := by
  have ha : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : n.minFac ≤ n / n.minFac := Nat.minFac_le_div (by omega) hn
  have hab : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
  generalize n.minFac = a at *
  generalize n / a = b at *
  have ha2 : 2 ≤ a := ha.two_le
  have hbn : b < n := by nlinarith
  have han : a < n := by nlinarith
  rcases Nat.eq_or_lt_of_le hle with hEq | hlt
  · subst hEq
    have ha3 : 3 ≤ a := by
      by_contra hc
      have : a = 2 := by omega
      subst this; omega
    have h2a : 2 * a < n := by nlinarith
    have h := sub_dvd n {a, 2 * a} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> omega)
    rw [Finset.prod_pair (by omega)] at h
    have e : 2 * n = a * (2 * a) := by rw [hab]; ring
    rw [e]; exact h
  · rcases Nat.eq_or_lt_of_le ha2 with h2 | h3
    · subst h2
      by_cases hb4 : b = 4
      · subst hb4; subst hab; decide
      · have h := sub_dvd n {4, b} (by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> omega)
        rw [Finset.prod_pair (by omega)] at h
        have e : 2 * n = 4 * b := by rw [hab]; ring
        rw [e]; exact h
    · have h := sub_dvd n {2, a, b} (by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_pair (by omega)] at h
      have e : 2 * n = 2 * (a * b) := by rw [hab]
      rw [e]; exact h

end OMA.Aux383467

open OMA.Aux383467 Nat in
theorem OMA.solution : type_of% @OMA.S_mo_383467.main := by
  intro n h5 hn
  obtain ⟨m, hm⟩ := key n h5 hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hm
  have hG : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k ! : ℝ) := by
    push_cast; exact Real.Gamma_nat_eq_factorial k
  have hm' : (k ! : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) * m := by exact_mod_cast hm
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have e : Real.pi * Real.Gamma ((k + 1 : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) = m * Real.pi := by
    rw [hG, hm']; field_simp
  rw [e, Real.sin_nat_mul_pi]
  norm_num
