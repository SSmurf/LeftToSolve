import OMAStatements.S_mo_510652
import Mathlib

namespace OMA.Aux510652

lemma mul_dvd_fact {a b m : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ m) :
    a * b ∣ m.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial ha (by omega)
  have h2 : b * (b - 1).factorial = b.factorial := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp [Nat.factorial_succ]
  calc a * b ∣ (b - 1).factorial * b := Nat.mul_dvd_mul h1 dvd_rfl
    _ = b.factorial := by rw [mul_comm, h2]
    _ ∣ m.factorial := Nat.factorial_dvd_factorial hb

lemma comp_dvd {k : ℕ} (hk : 5 ≤ k) (hnp : ¬ k.Prime) : k ∣ (k - 1).factorial := by
  have h1 : k.minFac ∣ k := Nat.minFac_dvd k
  have h2 : 2 ≤ k.minFac := (Nat.minFac_prime (by omega)).two_le
  have h3 : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
  generalize k.minFac = a at h1 h2 h3
  obtain ⟨b, rfl⟩ := h1
  have hab : a ≤ b := by
    rw [pow_two] at h3
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  rcases lt_or_eq_of_le hab with hlt | rfl
  · have : 2 * b ≤ a * b := Nat.mul_le_mul_right b h2
    exact mul_dvd_fact (by omega) hlt (by omega)
  · have ha3 : 3 ≤ a := by
      by_contra hcon
      have : a = 2 := by omega
      subst this
      omega
    have : 3 * a ≤ a * a := Nat.mul_le_mul_right a ha3
    have h := mul_dvd_fact (a := a) (b := 2 * a) (m := a * a - 1) (by omega) (by omega) (by omega)
    exact (Dvd.intro 2 (by ring)).trans h

noncomputable def T (k : ℕ) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k) - 1) /
    (Complex.exp (-2 * Real.pi * Complex.I / k) - 1)

lemma den_ne {k : ℕ} (hk : 5 ≤ k) : Complex.exp (-2 * Real.pi * Complex.I / k) - 1 ≠ 0 := by
  intro h
  have h1 : Complex.exp (-2 * Real.pi * Complex.I / k) = 1 := sub_eq_zero.mp h
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [div_eq_iff hk0] at hm
  have h2 : (-1 : ℂ) = m * k := by
    have : (-1 : ℂ) * (2 * Real.pi * Complex.I) = (m * k) * (2 * Real.pi * Complex.I) := by
      linear_combination hm
    exact mul_right_cancel₀ hpi this
  have h3 : (-1 : ℤ) = m * k := by exact_mod_cast h2
  have h4 : (k : ℤ) ∣ 1 := ⟨-m, by linarith⟩
  have h5 := Int.le_of_dvd one_pos h4
  omega

lemma term_prime {k : ℕ} (hk : 5 ≤ k) (hp : k.Prime) : T k = 1 := by
  have := Fact.mk hp
  have hw : (((k - 1).factorial : ℕ) : ZMod k) = -1 := ZMod.wilsons_lemma k
  have hd : k ∣ (k - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hw]
    ring
  obtain ⟨m, hm⟩ := hd
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hf : ((k - 1).factorial : ℂ) = k * m - 1 := by
    have : (((k - 1).factorial + 1 : ℕ) : ℂ) = ((k * m : ℕ) : ℂ) := by rw [hm]
    push_cast at this
    linear_combination this
  have he : 2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k
      = -2 * Real.pi * Complex.I / k + m * (2 * Real.pi * Complex.I) := by
    rw [hf]
    field_simp
    ring
  unfold T
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  exact div_self (den_ne hk)

lemma term_comp {k : ℕ} (hk : 5 ≤ k) (hnp : ¬ k.Prime) : T k = 0 := by
  obtain ⟨m, hm⟩ := comp_dvd hk hnp
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have he : 2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k
      = m * (2 * Real.pi * Complex.I) := by
    rw [hm]
    push_cast
    field_simp
  unfold T
  rw [he, Complex.exp_nat_mul_two_pi_mul_I, sub_self, zero_div]

lemma key : ∀ n : ℕ, 5 ≤ n →
    (Nat.primeCounting n : ℂ) = 2 + ∑ k ∈ Finset.Icc 5 n, T k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have : Nat.primeCounting 5 = 3 := by decide
    rw [this, Finset.Icc_self, Finset.sum_singleton, term_prime le_rfl (by norm_num)]
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih]
    have : Nat.primeCounting (n + 1)
        = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
      simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    rw [this]
    by_cases hp : (n + 1).Prime
    · rw [term_prime (by omega) hp, if_pos hp]
      push_cast
      ring
    · rw [term_comp (by omega) hp, if_neg hp]
      push_cast
      ring

end OMA.Aux510652

open OMA.Aux510652 in
theorem OMA.solution : type_of% @OMA.S_mo_510652.main := by
  intro n hn
  exact key n (by omega)
