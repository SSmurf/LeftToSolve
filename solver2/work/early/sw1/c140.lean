import Mathlib
set_option maxHeartbeats 40000

-- BEGIN oeis-a231555.R1

-- Reduction oeis-a231555.R1 of A231555: Number of ways to write n = x + y (x, y > 0) with x*(x + 1) + F(y) prime, where F(y) denotes the y-th Fibonacci number (A000045).
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a231555: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 58`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 58`. This is the open conjecture.
-/

namespace OMA.R_oeis_a231555_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 58 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x * (x + 1) + Nat.fib y).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 58 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x * (x + 1) + Nat.fib y).Prime
end OMA.R_oeis_a231555_R1
-- STEP oeis-a231555.R1.H1
example : OMA.R_oeis_a231555_R1.H1 := by
  unfold OMA.R_oeis_a231555_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a231555.R1.H1
-- END oeis-a231555.R1

-- BEGIN oeis-a231557.R1

-- Reduction oeis-a231557.R1 of A231557: Least positive integer k <= n such that 2^k + (n - k) is prime, or 0 if such an integer k does not exist.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a231557: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 162`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 162`. This is the open conjecture.
-/

namespace OMA.R_oeis_a231557_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 162 →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 ^ k + (n - k)).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 162 < n →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 ^ k + (n - k)).Prime
end OMA.R_oeis_a231557_R1
-- STEP oeis-a231557.R1.H1
example : OMA.R_oeis_a231557_R1.H1 := by
  unfold OMA.R_oeis_a231557_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a231557.R1.H1
-- END oeis-a231557.R1

-- BEGIN oeis-a231725.R1

-- Reduction oeis-a231725.R1 of A231725: Least positive integer k < n such that n + k + 2^k is prime, or 0 if such an integer k does not exist.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a231725: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 73`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 73`. This is the open conjecture.
-/

namespace OMA.R_oeis_a231725_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 73 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + k + 2 ^ k).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 73 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + k + 2 ^ k).Prime
end OMA.R_oeis_a231725_R1
-- STEP oeis-a231725.R1.H1
example : OMA.R_oeis_a231725_R1.H1 := by
  unfold OMA.R_oeis_a231725_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a231725.R1.H1
-- END oeis-a231725.R1

-- BEGIN oeis-a232109.R1

-- Reduction oeis-a232109.R1 of A232109: Least prime p < n + 5 with n + (p-1)*(p-3)/8 prime, or 0 if such a prime p does not exist.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a232109: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a232109_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n + 5 ∧
      (n + (p - 1) * (p - 3) / 8).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1000 < n →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n + 5 ∧
      (n + (p - 1) * (p - 3) / 8).Prime
end OMA.R_oeis_a232109_R1
-- STEP oeis-a232109.R1.H1
example : OMA.R_oeis_a232109_R1.H1 := by
  unfold OMA.R_oeis_a232109_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a232109.R1.H1
-- END oeis-a232109.R1

-- BEGIN oeis-a233542.R1

-- Reduction oeis-a233542.R1 of A233542: Number of ways to write n = k^2 + m with k > 0 and m > 0 such that phi(k^2)*phi(m) - 1 is prime, where phi(.) is Euler's totient function (A000010).
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a233542: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1005`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1005`. This is the open conjecture.
-/

namespace OMA.R_oeis_a233542_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 1005 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime
end OMA.R_oeis_a233542_R1
-- STEP oeis-a233542.R1.H1
example : OMA.R_oeis_a233542_R1.H1 := by
  unfold OMA.R_oeis_a233542_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a233542.R1.H1
-- END oeis-a233542.R1

-- BEGIN oeis-a234344.R1

-- Reduction oeis-a234344.R1 of A234344: a(n) = |{0 < k < n: 2^{phi(k)/2} + 3^{phi(n-k)/2} is prime}|, where phi(.) is Euler's totient function.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a234344: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 55`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 55`. This is the open conjecture.
-/

namespace OMA.R_oeis_a234344_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 55 →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 2 * b ∧ (2 ^ a + 3 ^ b).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 55 < n →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 2 * b ∧ (2 ^ a + 3 ^ b).Prime
end OMA.R_oeis_a234344_R1
-- STEP oeis-a234344.R1.H1
example : OMA.R_oeis_a234344_R1.H1 := by
  unfold OMA.R_oeis_a234344_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a234344.R1.H1
-- END oeis-a234344.R1

-- BEGIN oeis-a234347.R1

-- Reduction oeis-a234347.R1 of A234347: a(n) = |{0 < k < n: 3^k + 3^{phi(n-k)/2} - 1 is prime}|, where phi(.) is Euler's totient function.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a234347: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 53`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 53`. This is the open conjecture.
-/

namespace OMA.R_oeis_a234347_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 53 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (3 ^ k + 3 ^ (Nat.totient (n - k) / 2) - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 53 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (3 ^ k + 3 ^ (Nat.totient (n - k) / 2) - 1).Prime
end OMA.R_oeis_a234347_R1
-- STEP oeis-a234347.R1.H1
example : OMA.R_oeis_a234347_R1.H1 := by
  unfold OMA.R_oeis_a234347_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a234347.R1.H1
-- END oeis-a234347.R1

-- BEGIN oeis-a234361.R1

-- Reduction oeis-a234361.R1 of A234361: a(n) = |{0 < k < n: 2^{phi(k)/2}*3^{phi(n-k)/4} + 1 is prime}|, where phi(.) is Euler's totient function.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a234361: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 121`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 121`. This is the open conjecture.
-/

namespace OMA.R_oeis_a234361_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 121 →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 4 * b ∧ (2 ^ a * 3 ^ b + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 < n → 121 < n →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 4 * b ∧ (2 ^ a * 3 ^ b + 1).Prime
end OMA.R_oeis_a234361_R1
-- STEP oeis-a234361.R1.H1
example : OMA.R_oeis_a234361_R1.H1 := by
  unfold OMA.R_oeis_a234361_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a234361.R1.H1
-- END oeis-a234361.R1

-- BEGIN oeis-a234451.R1

-- Reduction oeis-a234451.R1 of A234451: Number of ways to write n = k + m with k > 0 and m > 0 such that 2^(phi(k)/2 + phi(m)/6) + 3 is prime, where phi(.) is Euler's totient function.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a234451: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 211`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 211`. This is the open conjecture.
-/

namespace OMA.R_oeis_a234451_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 211 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → 211 < n →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime
end OMA.R_oeis_a234451_R1
-- STEP oeis-a234451.R1.H1
example : OMA.R_oeis_a234451_R1.H1 := by
  unfold OMA.R_oeis_a234451_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a234451.R1.H1
-- END oeis-a234451.R1

-- BEGIN oeis-a234504.R1

-- Reduction oeis-a234504.R1 of A234504: Number of ways to write n = k + m with k > 0 and m > 0 such that 2^(phi(k) + phi(m)/4) - 5 is prime, where phi(.) is Euler's totient function.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a234504: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 140`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 140`. This is the open conjecture.
-/

namespace OMA.R_oeis_a234504_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 < n → n ≤ 140 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧ (2 ^ e - 5).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → 140 < n →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧ (2 ^ e - 5).Prime
end OMA.R_oeis_a234504_R1
-- STEP oeis-a234504.R1.H1
example : OMA.R_oeis_a234504_R1.H1 := by
  unfold OMA.R_oeis_a234504_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a234504.R1.H1
-- END oeis-a234504.R1

-- BEGIN oeis-a235140.R1

/-!
# Reduction of A235140 (the Agoh-Giuga congruence)

For a prime `p = 2k + 1`, von Staudt-Clausen gives `B_{2k} = I - 1/p - S` with `I` an integer
and `S` a sum of reciprocals of primes other than `p`. Hence `p B_{2k} + 1 = p (I - S)`, and
multiplying by the product `D` of those other primes gives `(p B_{2k} + 1) D = p M` with `M`
an integer. Since `p ∤ D`, `p` divides the numerator of `p B_{2k} + 1`. The case `n = 0` is
trivial. The converse (the Agoh-Giuga conjecture) is split by whether `2n + 1` is squarefree.
-/

namespace OMA.R_oeis_a235140_R1

open Finset

/-- No non-squarefree `2n + 1` satisfies the Agoh-Giuga congruence. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ Squarefree (2 * n + 1) →
    ((2 * (n : ℚ) + 1) * bernoulli (2 * n) + 1).num % (2 * (n : ℤ) + 1) ≠ 0

/-- A squarefree `2n + 1 > 1` satisfying the Agoh-Giuga congruence is prime. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Squarefree (2 * n + 1) →
    ((2 * (n : ℚ) + 1) * bernoulli (2 * n) + 1).num % (2 * (n : ℤ) + 1) = 0 →
      (2 * n + 1).Prime

theorem prime_dir (k : ℕ) (hp : (2 * k + 1).Prime) :
    ((2 * (k : ℚ) + 1) * bernoulli (2 * k) + 1).num % (2 * (k : ℤ) + 1) = 0 := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : 2 * k + 1 ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    simp
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase (2 * k + 1) with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ 2 * k + 1 := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set x : ℚ := (2 * (k : ℚ) + 1) * bernoulli (2 * k) + 1 with hx
  set N : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set D : ℕ := ∏ q ∈ t, q with hDdef
  have hp0 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hxD : x * (D : ℚ) = (2 * (k : ℚ) + 1) * ((I : ℚ) * D - N) := by
    have hB : bernoulli (2 * k) = I - 1 / (2 * (k : ℚ) + 1) - ∑ q ∈ t, (1 : ℚ) / q := by
      have e : ((2 * k + 1 : ℕ) : ℚ) = 2 * (k : ℚ) + 1 := by push_cast; ring
      rw [hI, e]; ring
    have hDc : (D : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hDdef]; push_cast; rfl
    rw [hx, hB, ← hD, hDc]
    field_simp
    ring
  have hnum : (x.num : ℚ) * D = (2 * (k : ℚ) + 1) * ((I * D - N : ℤ) * x.den) := by
    have h1 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    rw [h1]
    push_cast
    linear_combination (x.den : ℚ) * hxD
  have hnumZ : x.num * D = (2 * (k : ℤ) + 1) * ((I * D - N) * x.den) := by exact_mod_cast hnum
  have hpZ : Prime (2 * (k : ℤ) + 1) := by
    have := Nat.prime_iff_prime_int.mp hp
    push_cast at this; exact this
  have hdvd : (2 * (k : ℤ) + 1) ∣ x.num * D := ⟨_, hnumZ⟩
  rcases hpZ.dvd_or_dvd hdvd with h | h
  · exact Int.emod_eq_zero_of_dvd h
  · exfalso
    have h' : (2 * k + 1) ∣ D := by
      have : ((2 * k + 1 : ℕ) : ℤ) ∣ (D : ℤ) := by push_cast; exact h
      exact Int.natCast_dvd_natCast.mp this
    rw [hDdef] at h'
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h'
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
end OMA.R_oeis_a235140_R1
-- STEP oeis-a235140.R1.H1
example : OMA.R_oeis_a235140_R1.H1 := by
  unfold OMA.R_oeis_a235140_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a235140.R1.H1
-- END oeis-a235140.R1

-- BEGIN oeis-a235363.R1

-- Reduction oeis-a235363.R1 of A235363: (1 + Sum_{k=1..m-1} k^(m-1)) (mod m), for m = 1, 3, 5, 7, 9, ...
-- Credit: @jarrettbranch
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a235363_R1

/-- Odd composite `m = 2n + 1` that is not squarefree fails the Agoh–Giuga congruence. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (2 * n + 1).Prime → ¬ Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

/-- Odd squarefree composite `m = 2n + 1` fails the Agoh–Giuga congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

/-- For a prime `p`, Fermat gives `k^(p-1) ≡ 1` for `1 ≤ k ≤ p - 1`, so the sum is `p - 1 ≡ -1`. -/
theorem prime_dvd (p : ℕ) (hp : p.Prime) :
    p ∣ ∑ m ∈ Finset.Icc 1 (p - 1), m ^ (p - 1) + 1 := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod p))]
  · simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have h1 : 1 ≤ p := hp.one_le
    rw [show p - 1 + 1 - 1 = p - 1 by omega]
    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel h1, ZMod.natCast_self]
  · intro m hm
    rw [Finset.mem_Icc] at hm
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)


end OMA.R_oeis_a235363_R1
-- STEP oeis-a235363.R1.H1
example : OMA.R_oeis_a235363_R1.H1 := by
  unfold OMA.R_oeis_a235363_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a235363.R1.H1
-- END oeis-a235363.R1

-- BEGIN oeis-a236102.R1

-- Reduction oeis-a236102.R1 of A236102: Numbers whose divisors are partition numbers.
-- Credit: @PedroFilipeCruz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a236102_R1

open OMA.S_oeis_a236102

-- Open core: if q * b is a partition number with q a prime partition number and b > 1 a partition
-- number, then q * b is one of six values (checked numerically for every p(m) with m up to 12000).
def H1 : Prop :=
  ∀ q b : ℕ, q.Prime → 1 < b → IsPartitionNumber q → IsPartitionNumber b →
    IsPartitionNumber (q * b) → q * b ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ)

-- p(m) is strictly increasing from m = 1 on.
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Fintype.card (Nat.Partition m) < Fintype.card (Nat.Partition (m + 1))

-- The first values of p(m) (A000041).
def H3 : Prop :=
  Fintype.card (Nat.Partition 0) = 1 ∧ Fintype.card (Nat.Partition 1) = 1 ∧
  Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 ∧
  Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7 ∧
  Fintype.card (Nat.Partition 6) = 11 ∧ Fintype.card (Nat.Partition 7) = 15 ∧
  Fintype.card (Nat.Partition 8) = 22 ∧ Fintype.card (Nat.Partition 9) = 30 ∧
  Fintype.card (Nat.Partition 10) = 42 ∧ Fintype.card (Nat.Partition 11) = 56 ∧
  Fintype.card (Nat.Partition 12) = 77

lemma mono_of_H2 (h2 : H2) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Fintype.card (Nat.Partition k) ≤ Fintype.card (Nat.Partition m) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih => exact ih.trans (h2 m (hk.trans hkm)).le

lemma not_pn (h2 : H2) (h0 : Fintype.card (Nat.Partition 0) = 1)
    (h1 : Fintype.card (Nat.Partition 1) = 1) {k x : ℕ} (hk : 1 ≤ k)
    (hlo : Fintype.card (Nat.Partition k) < x) (hhi : x < Fintype.card (Nat.Partition (k + 1))) :
    ¬ IsPartitionNumber x := by
  rintro ⟨m, hm⟩
  rcases Nat.lt_or_ge k m with h | h
  · have := mono_of_H2 h2 (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m)
    omega
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have := mono_of_H2 h2 (le_refl 1) hk
      omega
    · have := mono_of_H2 h2 hm0 h
      omega
end OMA.R_oeis_a236102_R1
-- STEP oeis-a236102.R1.H2
example : OMA.R_oeis_a236102_R1.H2 := by
  unfold OMA.R_oeis_a236102_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a236102.R1.H2
-- STEP oeis-a236102.R1.H3
example : OMA.R_oeis_a236102_R1.H3 := by
  unfold OMA.R_oeis_a236102_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a236102.R1.H3
-- END oeis-a236102.R1

-- BEGIN oeis-a236968.R1

-- Reduction oeis-a236968.R1 of A236968: Number of ordered ways to write n = k + m with k > 0 and m > 0 such that 6*k - 1, 6*k + 1 and k + phi(m) are all prime, where phi(.) is Euler's totient function.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a236968: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1001`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1001`. This is the open conjecture.
-/

namespace OMA.R_oeis_a236968_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 1001 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 1001 < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime
end OMA.R_oeis_a236968_R1
-- STEP oeis-a236968.R1.H1
example : OMA.R_oeis_a236968_R1.H1 := by
  unfold OMA.R_oeis_a236968_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a236968.R1.H1
-- END oeis-a236968.R1

-- BEGIN oeis-a237184.R1

-- Reduction oeis-a237184.R1 of A237184: Number of ordered ways to write n = (1+(n mod 2))*p + q with p, q, phi(p+1) - 1 and phi(q-1) + 1 all prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a237184: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1023`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1023`. This is the open conjecture.
-/

namespace OMA.R_oeis_a237184_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 23 < n → n ≤ 1023 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 23 < n → 1023 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime
end OMA.R_oeis_a237184_R1
-- STEP oeis-a237184.R1.H1
example : OMA.R_oeis_a237184_R1.H1 := by
  unfold OMA.R_oeis_a237184_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a237184.R1.H1
-- END oeis-a237184.R1

-- BEGIN oeis-a237531.R1

-- Reduction oeis-a237531.R1 of A237531: 0 < k < n/2 with phi(k*(n-k)) - 1 and phi(k*(n-k)) + 1 both prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a237531: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1005`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1005`. This is the open conjecture.
-/

namespace OMA.R_oeis_a237531_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 1005 →
    ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ Nat.Prime (Nat.totient (k * (n - k)) - 1) ∧
        Nat.Prime (Nat.totient (k * (n - k)) + 1)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n →
    ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ Nat.Prime (Nat.totient (k * (n - k)) - 1) ∧
        Nat.Prime (Nat.totient (k * (n - k)) + 1)
end OMA.R_oeis_a237531_R1
-- STEP oeis-a237531.R1.H1
example : OMA.R_oeis_a237531_R1.H1 := by
  unfold OMA.R_oeis_a237531_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a237531.R1.H1
-- END oeis-a237531.R1

-- BEGIN oeis-a237721.R1.H2.R1

namespace OMA.R_oeis_a237721_R1_H2_R1

def H1 : Prop := ∀ R : ℕ, 131072 ≤ R → R < 4705446956544 →
  ∃ b p q : ℕ, 9*b^3 ≤ R ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ R ∧ R ≤ p+2*b^2

def H2 : Prop := ∀ R : ℕ, 4705446956544 ≤ R → R < 36808731643392 →
  ∃ b p q : ℕ, 9*b^3 ≤ R ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ R ∧ R ≤ p+2*b^2

def H3 : Prop := ∀ R : ℕ, 36808731643392 ≤ R → R < 123299611872768 →
  ∃ b p q : ℕ, 9*b^3 ≤ R ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ R ∧ R ≤ p+2*b^2

def H4 : Prop := ∀ R : ℕ, 123299611872768 ≤ R → R < 281474976972800 →
  ∃ b p q : ℕ, 9*b^3 ≤ R ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ R ∧ R ≤ p+2*b^2
end OMA.R_oeis_a237721_R1_H2_R1
-- STEP oeis-a237721.R1.H2.R1.H1
example : OMA.R_oeis_a237721_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a237721_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a237721.R1.H2.R1.H1
-- STEP oeis-a237721.R1.H2.R1.H2
example : OMA.R_oeis_a237721_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a237721_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a237721.R1.H2.R1.H2
-- STEP oeis-a237721.R1.H2.R1.H3
example : OMA.R_oeis_a237721_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a237721_R1_H2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a237721.R1.H2.R1.H3
-- STEP oeis-a237721.R1.H2.R1.H4
example : OMA.R_oeis_a237721_R1_H2_R1.H4 := by
  unfold OMA.R_oeis_a237721_R1_H2_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a237721.R1.H2.R1.H4
-- END oeis-a237721.R1.H2.R1

-- BEGIN oeis-a237819.R1

-- Reduction oeis-a237819.R1 of A237819: Number of primes p < n such that floor(sqrt(n-p)) is a Sophie Germain prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a237819: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1005`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1005`. This is the open conjecture.
-/

namespace OMA.R_oeis_a237819_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 1005 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime
end OMA.R_oeis_a237819_R1
-- STEP oeis-a237819.R1.H1
example : OMA.R_oeis_a237819_R1.H1 := by
  unfold OMA.R_oeis_a237819_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a237819.R1.H1
-- END oeis-a237819.R1

-- BEGIN oeis-a240233.R1

-- Reduction oeis-a240233.R1 of A240233: smallest prime p such that p + 6n and p + 12n are both prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a240233: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a240233_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 →
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1000 < n →
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)
end OMA.R_oeis_a240233_R1
-- STEP oeis-a240233.R1.H1
example : OMA.R_oeis_a240233_R1.H1 := by
  unfold OMA.R_oeis_a240233_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a240233.R1.H1
-- END oeis-a240233.R1

-- BEGIN oeis-a241568.R1

/-! The Fibonacci numbers 2, 3, 5, and 13 supply a nonresidue outside
24 reduced residue classes modulo 1560. The supplementary law at two
and quadratic reciprocity at the three odd primes determine the sieve.
The size restrictions on a Fibonacci witness are included, even for
the small primes. Existence on the surviving classes remains open. -/

namespace OMA.R_oeis_a241568_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p →
    ¬ ((p % 24 = 1 ∨ p % 24 = 23) ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧
      p % 13 ∈ ([1, 3, 4, 9, 10, 12] : List ℕ)) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p →
    (p % 24 = 1 ∨ p % 24 = 23) → (p % 5 = 1 ∨ p % 5 = 4) →
    p % 13 ∈ ([1, 3, 4, 9, 10, 12] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)
end OMA.R_oeis_a241568_R1
-- STEP oeis-a241568.R1.H1
example : OMA.R_oeis_a241568_R1.H1 := by
  unfold OMA.R_oeis_a241568_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a241568.R1.H1
-- END oeis-a241568.R1

-- BEGIN oeis-a243888.R1

-- Reduction oeis-a243888.R1 of A243888: for the primes p = 2n^2 + 26n + 11, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A243888 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 26n + 11 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a243888_R1

open OMA.S_oeis_a243888

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 107 → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 107 → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a243888_R1
-- STEP oeis-a243888.R1.H1
example : OMA.R_oeis_a243888_R1.H1 := by
  unfold OMA.R_oeis_a243888_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a243888.R1.H1
-- END oeis-a243888.R1

-- BEGIN oeis-a243956.R1

-- Reduction oeis-a243956.R1 of OEIS A243956: sums of two members of A002822
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a243956: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1701`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1701`. This is the open conjecture.
-/

namespace OMA.R_oeis_a243956_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 701 < n → n ≤ 1701 →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 701 < n → 1701 < n →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime
end OMA.R_oeis_a243956_R1
-- STEP oeis-a243956.R1.H1
example : OMA.R_oeis_a243956_R1.H1 := by
  unfold OMA.R_oeis_a243956_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a243956.R1.H1
-- END oeis-a243956.R1

-- BEGIN oeis-a243957.R1

-- Reduction oeis-a243957.R1 of A243957: for the primes p = 2n^2 + 66n + 31, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A243957 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 66n + 31 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a243957_R1

open OMA.S_oeis_a243957

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a243957_R1
-- STEP oeis-a243957.R1.H2
example : OMA.R_oeis_a243957_R1.H2 := by
  unfold OMA.R_oeis_a243957_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a243957.R1.H2
-- END oeis-a243957.R1

-- BEGIN oeis-a245615.R1

/-!
Reduction oeis-a245615.R1: split the nonnegativity of Shevelev rarefied sum
a(n) (n ≥ 5) into a finite initial segment and a one-step propagation lemma
of Newman type.

* H1 (finite, checkable): 0 ≤ a n for every 5 ≤ n ≤ 2000. That is 1996 exact
  values of a finite signed sum; an exact integer sieve evaluation (kept
  outside this file) finds min a = 0 and no negative value on this range.
  A step proof owes the finite formal verification of these values.
* H2 (open step lemma): for n ≥ 2000, nonnegativity propagates one index
  at a time: 0 ≤ a n implies 0 ≤ a (n + 1). Proving this is the open part;
  it asks for control of a single prime block of the rarefied sum, in the
  style of Newman phenomena for signed digit sums. No progress on H2 is
  claimed here, and finite evidence says nothing about the unchecked range.

The main theorem below is the induction from the initial segment along H2.

Credit: muse-code / muse-wonder-full-1.0
-/

namespace OMA.R_oeis_a245615_R1

/-- Finite initial segment: 0 ≤ a n for 5 ≤ n ≤ 2000. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 2000 → 0 ≤ OMA.S_oeis_a245615.a n

/-- Newman-type step: nonnegativity propagates past the initial segment. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 ≤ n → 0 ≤ OMA.S_oeis_a245615.a n → 0 ≤ OMA.S_oeis_a245615.a (n + 1)
end OMA.R_oeis_a245615_R1
-- STEP oeis-a245615.R1.H1
example : OMA.R_oeis_a245615_R1.H1 := by
  unfold OMA.R_oeis_a245615_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a245615.R1.H1
-- END oeis-a245615.R1

-- BEGIN oeis-a245621.R1

/-! The sequence-theoretic reduction for Derek Orr's greedy cube averages.
Jacklarmer identified its cubic collision obstruction in the public research notes.
The arithmetic hypothesis below is proved in the accompanying elliptic-curve paper. -/

namespace GreedyCube
open OMA.S_oeis_a245621

private def evenValue (j : ℕ) : ℕ := 7*j^3+12*j^2+8*j+2

theorem increasing {i j : ℕ} (h : i<j) : evenValue i < evenValue j := by
  obtain ⟨d, rfl⟩ : ∃ d, j=i+1+d := ⟨j-(i+1),by omega⟩
  unfold evenValue
  ring_nf
  omega

theorem length_history (n : ℕ) : (history n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history,ih]

theorem least {l : List ℕ} {v : ℕ} (hu : v ∉ l)
    (hv : ∃ k, l.sum+v=(l.length+1)*k^3)
    (hm : ∀ w k : ℕ, w ∉ l → l.sum+w=(l.length+1)*k^3 → v ≤ w) :
    nextTerm l = v := by
  let S : Set ℕ := {w | w ∉ l ∧ ∃ k : ℕ, l.sum+w=(l.length+1)*k^3}
  have mem : v ∈ S := ⟨hu,hv⟩
  have hmemb := Nat.sInf_mem (s:=S) ⟨v,mem⟩
  obtain ⟨hw,k,hk⟩ := hmemb
  exact le_antisymm (Nat.sInf_le mem) (hm _ _ hw hk)

theorem too_small {k r : ℕ} (h : k<r) : (2*r+2)*k^3<(2*r+1)*r^3 := by
  obtain ⟨d,rfl⟩ : ∃ d, r=k+1+d := ⟨r-(k+1),by omega⟩
  ring_nf
  omega

theorem pair_steps (r : ℕ) (l : List ℕ) (hl : l.length=2*r+1)
    (hs : l.sum=(2*r+1)*r^3) (hlast : r^3 ∈ l)
    (hm : ∀ v ∈ l, (∃ j≤r, v=j^3) ∨ (∃ j<r, v=evenValue j))
    (nc : ∀ j k : ℕ, evenValue j ≠ k^3) :
    nextTerm l=evenValue r ∧ nextTerm (evenValue r::l)=(r+1)^3 := by
  have used : evenValue r ∉ l := by
    intro hv
    rcases hm _ hv with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
    · exact (nc _ _) he
    · have := increasing hj; omega
  have sumEven : l.sum+evenValue r=(2*r+2)*(r+1)^3 := by rw [hs]; unfold evenValue; ring
  have ev : nextTerm l=evenValue r := by
    apply least used ⟨r+1,by simpa [hl] using sumEven⟩
    intro w k hw he
    rw [hl] at he
    change l.sum + w = (2*r+2)*k^3 at he
    by_cases hk : r<k
    · have hle := Nat.mul_le_mul_left (2*r+2) (Nat.pow_le_pow_left (show r+1≤k from hk) 3)
      omega
    · by_cases heq : k=r
      · subst k
        have hprod : (2*r+2)*r^3=(2*r+1)*r^3+r^3 := by ring
        have : w=r^3 := by omega
        exact False.elim (hw (this ▸ hlast))
      · have hless := too_small (k:=k) (r:=r) (by omega)
        omega
  refine ⟨ev,?_⟩
  have newCube : (r+1)^3 ∉ evenValue r::l := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact nc _ _ h.symm
    rcases hm _ h with ⟨j,hj,he⟩ | ⟨j,_,he⟩
    · have := Nat.pow_lt_pow_left (show j<r+1 by omega) (by decide : (3:ℕ)≠0)
      omega
    · exact nc _ _ he.symm
  have sumNext : (evenValue r::l).sum=(2*r+2)*(r+1)^3 := by
    simpa [List.sum_cons,Nat.add_comm] using sumEven
  have lenNext : (evenValue r::l).length=2*r+2 := by simp [hl]
  apply least newCube ⟨r+1,by rw [sumNext,lenNext]; ring⟩
  intro w k _ he
  rw [lenNext,sumNext] at he
  by_cases hk : r<k
  · have hle := Nat.mul_le_mul_left (2*r+2+1) (Nat.pow_le_pow_left (show r+1≤k from hk) 3)
    have eq : (2*r+2+1)*(r+1)^3=(2*r+2)*(r+1)^3+(r+1)^3 := by ring
    omega
  · have hle := Nat.mul_le_mul_left (2*r+2+1) (Nat.pow_le_pow_left (show k≤r by omega) 3)
    have hlt : (2*r+2+1)*r^3 < (2*r+2)*(r+1)^3 := by ring_nf; omega
    omega

theorem history_pairs (nc : ∀ j k : ℕ, evenValue j ≠ k^3) (r : ℕ) :
    (history (2*r+1)).sum=(2*r+1)*r^3 ∧
    a (2*r+1)=r^3 ∧ r^3 ∈ history (2*r+1) ∧
    (∀ v ∈ history (2*r+1), (∃ j≤r, v=j^3) ∨ (∃ j<r, v=evenValue j)) := by
  induction r with
  | zero =>
    have hz : nextTerm []=0 := least (by simp) ⟨0,by decide⟩ (by intros; omega)
    simp [history, a, hz]
  | succ r ih =>
    obtain ⟨hs,_,hm,hc⟩ := ih
    have ⟨h1,h2⟩ := pair_steps r _ (length_history _) hs hm hc nc
    have hhist : history (2*(r+1)+1) = (r+1)^3 :: evenValue r :: history (2*r+1) := by
      rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega, history, history, h1, h2]
    refine ⟨?_,?_,?_,?_⟩
    · rw [hhist,List.sum_cons,List.sum_cons,hs]
      unfold evenValue
      ring
    · change (history (2*(r+1)+1)).headD 0=(r+1)^3
      rw [hhist]; rfl
    · rw [hhist]; exact List.mem_cons_self
    · intro v hv
      rw [hhist] at hv
      rcases List.mem_cons.mp hv with he | hv
      · exact Or.inl ⟨r+1,by omega,he⟩
      rcases List.mem_cons.mp hv with he | hv
      · exact Or.inr ⟨r,by omega,he⟩
      rcases hc _ hv with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
      · exact Or.inl ⟨j,by omega,he⟩
      · exact Or.inr ⟨j,by omega,he⟩

theorem even_formula (nc : ∀ j k : ℕ, evenValue j ≠ k^3) (r : ℕ) :
    a (2*(r+1))=evenValue r := by
  obtain ⟨hs,_,hm,hc⟩ := history_pairs nc r
  have h := (pair_steps r _ (length_history _) hs hm hc nc).1
  change (history (2*(r+1))).headD 0=evenValue r
  rw [show 2*(r+1)=(2*r+1)+1 by omega, history]
  exact h

end GreedyCube


namespace OMA.R_oeis_a245621_R1
open OMA.S_oeis_a245621 GreedyCube

/-- The finite continued-fraction exclusion after shifting the numerator. -/
def H1 : Prop := ∀ u v : ℕ, 4 ≤ u → u % 7 = 4 → 0 < v →
    v ≤ 2 * 10^26 → Nat.Coprime u v → u^3+8*u+2 ≠ 49*v^3

/-- The global elliptic height and lattice bound on the original integral points. -/
def H2 : Prop := ∀ j k : ℕ, 7*j^3+12*j^2+8*j+2=k^3 → j+1 ≤ 10^26

theorem no_collision (h1 : H1) (h2 : H2) (j k : ℕ) : evenValue j ≠ k^3 := by
  intro h
  unfold evenValue at h
  have hb := h2 j k h
  let u := 7*j+4
  have he : u^3+8*u+2=49*k^3 := by rw [←h]; dsimp [u]; ring
  have hk : 0<k := by
    cases k with
    | zero => simp at h
    | succ k => omega
  have hkl : k<2*(j+1) := by
    by_contra! hc
    have hh := Nat.pow_le_pow_left hc 3
    rw [←h] at hh
    ring_nf at hh
    omega
  have hcop : Nat.Coprime u k := by
    by_contra hn
    obtain ⟨q,hq,hqu,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hu3 : q ∣ u^3 := dvd_trans hqu (dvd_pow_self u (by decide : 3≠0))
    have hk3 : q ∣ k^3 := dvd_trans hqk (dvd_pow_self k (by decide : 3≠0))
    have hq2 : q ∣ 2 := by
      apply (Nat.dvd_add_iff_right (dvd_add hu3 (dvd_mul_of_dvd_right hqu 8))).mpr
      rw [he]
      exact dvd_mul_of_dvd_right hk3 49
    have htwo : q=2 := (Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one
    subst q
    obtain ⟨a,ha⟩ := hqu
    obtain ⟨b,hbb⟩ := hqk
    rw [ha,hbb] at he
    ring_nf at he
    omega
  exact h1 u k (by dsimp [u]; omega) (by dsimp [u]; omega) hk (by omega) hcop he
end OMA.R_oeis_a245621_R1
-- STEP oeis-a245621.R1.H1
example : OMA.R_oeis_a245621_R1.H1 := by
  unfold OMA.R_oeis_a245621_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a245621.R1.H1
-- END oeis-a245621.R1

-- BEGIN oeis-a246827.R1.H2.R1

/-!
# A246827, odd `n` divisible by `3 · 7 · 31 · 127`: the next Mersenne primes

Target: step `oeis-a246827.R1.H2`: for odd `n` with `3 · 7 · 31 · 127 ∣ n` there is `x ≥ 1` with
`σ(x)/x = 2 σ(n)/n`.

If `M = 2^(k+1) - 1` is a Mersenne prime not dividing the odd number `n`, then
`P = 2^k · M` is an even perfect number coprime to `n`, so `x = P n` has
`σ(x)/x = (σ(P)/P) (σ(n)/n) = 2 σ(n)/n`. The parent reduction used the Mersenne primes
`3, 7, 31, 127`; the next four are `8191 = 2^13 - 1`, `131071 = 2^17 - 1`, `524287 = 2^19 - 1`
and `2147483647 = 2^31 - 1`.

* `H1`: `n` is not a multiple of all eight Mersenne primes `3, 7, 31, 127, 8191, 131071, 524287,
  2147483647` (then one of them gives the perfect-number construction);
* `H2`: `n` is a multiple of all eight, the remaining hard case (any further Mersenne prime
  `2^61 - 1, 2^89 - 1, …` not dividing `n` would again settle it).
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a246827_R1_H2_R1

/-- Some Mersenne prime up to `2^31 - 1` does not divide `n`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → 3 * 7 * 31 * 127 ∣ n →
    ¬ (3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) ∣ n →
    ∃ x : ℕ, 0 < x ∧
      (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

/-- Every Mersenne prime up to `2^31 - 1` divides `n`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n →
    (3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) ∣ n →
    ∃ x : ℕ, 0 < x ∧
      (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n
end OMA.R_oeis_a246827_R1_H2_R1
-- STEP oeis-a246827.R1.H2.R1.H1
example : OMA.R_oeis_a246827_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a246827_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a246827.R1.H2.R1.H1
-- END oeis-a246827.R1.H2.R1

-- BEGIN oeis-a246914.R1

-- Reduction oeis-a246914.R1 of A246914: Primes p such that sigma(2p+1) = 3*(p+1).
-- Credit: @jarrettbranch
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a246914_R1

open ArithmeticFunction

/-- No prime `p` has `σ(2p + 1) = 4p + 3`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → sigma 1 (2 * p + 1) ≠ p * 4 + 3

/-- No prime `p` has `σ(2p + 1) = kp + 3` with `k ≥ 5`. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → sigma 1 (2 * p + 1) ≠ p * k + 3

/-- No `n > 1` has proper divisors summing to `2`: `1` is one of them, and any other is `≥ 2`. -/
theorem properDivisors_sum_ne_two (n : ℕ) (hn : 1 < n) : ∑ d ∈ n.properDivisors, d ≠ 2 := by
  intro h
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  rw [← Finset.add_sum_erase _ _ h1] at h
  have h' : ∑ d ∈ (n.properDivisors).erase 1, d = 1 := by omega
  rcases Finset.eq_empty_or_nonempty ((n.properDivisors).erase 1) with he | ⟨d, hd⟩
  · rw [he, Finset.sum_empty] at h'
    omega
  · have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd
    have hdm := (Nat.mem_properDivisors.mp (Finset.mem_of_mem_erase hd)).1
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hdm
      omega
    have := Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    omega


end OMA.R_oeis_a246914_R1
-- STEP oeis-a246914.R1.H1
example : OMA.R_oeis_a246914_R1.H1 := by
  unfold OMA.R_oeis_a246914_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a246914.R1.H1
-- END oeis-a246914.R1

-- BEGIN oeis-a247838.R1

-- Reduction oeis-a247838.R1 of A247838: if sigma(sigma(k)) is prime then k is a product of
-- distinct Mersenne primes and sigma(sigma(k)) is a Mersenne prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A247838 to sigma(k) a power of 2, and the odd prime power case
Credit: @loopstudioapp

If sigma(N) is prime then N is a prime power q^e with e >= 1: sigma is multiplicative,
sigma(m) = 1 only for m = 1, and sigma(1) = 1 is not prime. Apply this to N = sigma(k).
* q = 2: sigma(2^e) = 2^(e+1) - 1, so sigma(sigma(k)) is a Mersenne prime, and the
  claim about k is the classical fact that sigma(k) is a power of 2 only for products of
  distinct Mersenne primes (H1).
* q odd and e = 1: sigma(q) = q + 1 is even and larger than 2, so it is not prime.
* q odd and e >= 2: this is H2, the open part.
-/

namespace OMA.R_oeis_a247838_R1

open ArithmeticFunction OMA.S_oeis_a247838

/-- If sigma(k) is a power of 2, then k is a product of distinct Mersenne primes. -/
def H1 : Prop :=
  ∀ k e : ℕ, 0 < k → sigma 1 k = 2 ^ e →
    ∃ S : Finset ℕ, (∀ p ∈ S, OMA.S_oeis_a247838.IsMersennePrime p) ∧ k = ∏ p ∈ S, p

/-- sigma(k) is never an odd prime power q^e, e >= 2, with sigma(q^e) prime. -/
def H2 : Prop :=
  ∀ k q e : ℕ, 0 < k → q.Prime → q ≠ 2 → 2 ≤ e → sigma 1 k = q ^ e →
    ¬ (sigma 1 (q ^ e)).Prime

lemma sigma_eq_one {m : ℕ} (h : sigma 1 m = 1) : m = 1 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [sigma_one_apply] at h
      simp at h
    · rfl
  · exfalso
    have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hm
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
    omega

lemma prime_pow_of_sigma_prime {n : ℕ} (hs : (sigma 1 n).Prime) :
    ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_zero hs
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_one hs
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn n.minFac hp.one_lt.ne'
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, pow_zero, one_mul] at hnm
      exact hm (hnm ▸ Nat.minFac_dvd n)
    · exact h
  have hcop : Nat.Coprime (n.minFac ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  rcases Nat.prime_mul_iff.1 hs with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨n.minFac, e, hp, he, by rw [sigma_eq_one h, mul_one] at hnm; exact hnm⟩
  · exfalso
    have h1 := sigma_eq_one h
    have : n.minFac ^ e ≥ n.minFac ^ 1 := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le
    rw [pow_one] at *
    omega

lemma sigma_two_pow (e : ℕ) : sigma 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    ring

lemma sigma_prime {q : ℕ} (hq : q.Prime) : sigma 1 q = q + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hq
  rw [pow_one] at this
  rw [this, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]
end OMA.R_oeis_a247838_R1
-- STEP oeis-a247838.R1.H1
example : OMA.R_oeis_a247838_R1.H1 := by
  unfold OMA.R_oeis_a247838_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a247838.R1.H1
-- END oeis-a247838.R1

-- BEGIN oeis-a249061.R1

-- Reduction oeis-a249061.R1 of A249061: a(n) is the least number of successive numbers 1, 2, 3, ... which when added to n produce a prime number.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a249061: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 999`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 999`. This is the open conjecture.
-/

namespace OMA.R_oeis_a249061_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 999 →
    ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 999 < n →
    ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime
end OMA.R_oeis_a249061_R1
-- STEP oeis-a249061.R1.H1
example : OMA.R_oeis_a249061_R1.H1 := by
  unfold OMA.R_oeis_a249061_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a249061.R1.H1
-- END oeis-a249061.R1

-- BEGIN oeis-a249541.R1

-- Reduction oeis-a249541.R1 of A249541: Numbers m such that phi(m-2) divides m-1 where phi is Euler's totient function (A000010).
-- Credit: @jarrettbranch
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a249541_R1

/-- Odd squarefree composite `k` prime to `3`: `3 φ(k) ≠ k + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ¬ 3 ∣ k → ¬ k.Prime → Squarefree k → 3 * Nat.totient k ≠ k + 1

/-- Odd composite `k` prime to `3` that is not squarefree: `3 φ(k) ≠ k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ¬ 3 ∣ k → ¬ k.Prime → ¬ Squarefree k → 3 * Nat.totient k ≠ k + 1


end OMA.R_oeis_a249541_R1
-- STEP oeis-a249541.R1.H2
example : OMA.R_oeis_a249541_R1.H2 := by
  unfold OMA.R_oeis_a249541_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a249541.R1.H2
-- END oeis-a249541.R1
