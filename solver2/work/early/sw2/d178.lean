import Mathlib
set_option maxHeartbeats 40000

-- ANC S oeis-a228574
section

/-!
# A228574: Determinant of the 2*n X 2*n matrix with (i,j)-entry equal to 1 or 0 according as i + j is a prime congruent to 1 mod 4 or not.

Source: https://oeis.org/A228574
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228574 (Zhi-Wei Sun, Aug 25 2013): Conjecture:
a(2*n-1) = 0 for all n > 0, and a(2*n) is nonzero when n > 9.

Conventions:
* The sequence has offset 1 (data 0, 1, 0, 1, 0, 16, 0, 1, 0, 1, 0, 6561, ...).
* The matrix has rows and columns indexed by `Fin n`; the index i of the OEIS name (from 1 to n)
  is `i.val + 1`. The entries are integers and the determinant is `Matrix.det`.
-/

namespace OMA.S_oeis_a228574

/-- A228574: the determinant of the matrix in the OEIS name. -/
noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of (fun i j : Fin (2 * n) =>
    if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
      then (1 : ℤ) else 0))

/-- The conjecture recorded in A228574. -/
theorem main : (∀ n : ℕ, 0 < n → a (2 * n - 1) = 0) ∧ ∀ n : ℕ, 9 < n → a (2 * n) ≠ 0 := by
  sorry

end OMA.S_oeis_a228574


end

-- BEGIN oeis-a228574.R1
section

-- Reduction oeis-a228574.R1 of A228574: Determinant of the 2n X 2n prime-sum (1 mod 4) matrix
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a228574: the odd-index zeros, and the nonvanishing of the even-index terms

`main` is the conjunction of Sun's two claims. They are independent, so each is its own step.

* `H1`: a(2n-1) = 0 for every n > 0. Write m = 2(2n-1) for the matrix size. An entry is nonzero
  only when i + j is odd and i + j = 1 (mod 4), so the n rows with i = 1 (mod 4) are supported
  on the n - 1 columns with j = 0 (mod 4). Those rows are linearly dependent and the
  determinant vanishes.
* `H2`: a(2n) is nonzero for every n > 9. This is the open part.
-/

namespace OMA.R_oeis_a228574_R1

/-- The odd-index terms vanish. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → OMA.S_oeis_a228574.a (2 * n - 1) = 0

/-- The even-index terms are nonzero beyond n = 9. -/
def H2 : Prop := ∀ n : ℕ, 9 < n → OMA.S_oeis_a228574.a (2 * n) ≠ 0
end OMA.R_oeis_a228574_R1
end
-- STEP oeis-a228574.R1.H1
example : OMA.R_oeis_a228574_R1.H1 := by
  unfold OMA.R_oeis_a228574_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228574.R1.H1
-- END oeis-a228574.R1

-- ANC S oeis-a228947
section

/-!
# OEIS A228947: a(n) = sigma(n) - phi(n) - n

Source: https://oeis.org/A228947 (OEIS Foundation, CC BY-SA 4.0)
Credit: @sntntHb

The sequence is `a(n) = sigma(n) - phi(n) - n` with offset 1, where `sigma` is the sum of
divisors and `phi` is Euler's totient function (the values can be negative, e.g. `a(1) = -1`).
The entry records the formula line:

  a(n) = 0  <=>  n = 2 (conjectured).

We formalize this conjecture: for every `n ≥ 1`, the integer `sigma(n) - phi(n) - n` vanishes
if and only if `n = 2`.
-/

namespace OMA.S_oeis_a228947

/-- `a(n) = sigma(n) - phi(n) - n`, computed in the integers. -/
def a (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - (Nat.totient n : ℤ) - (n : ℤ)

/-- For `n ≥ 1`, `a(n) = 0` exactly when `n = 2`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n = 2) := by
  sorry

end OMA.S_oeis_a228947


end

-- BEGIN oeis-a228947.R1
section

namespace OMA.R_oeis_a228947_R1

open OMA.S_oeis_a228947 ArithmeticFunction

def H1 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 2 →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 3 →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H3 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- `φ (2 k) ≤ k`. -/
lemma totient_two_mul_le (k : ℕ) : Nat.totient (2 * k) ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp at hj
        subst hj
        simp
      · have h2 : 2 ∣ 2 * j := dvd_mul_right 2 j
        have hk : k = 2 * j := by omega
        rw [hk, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2]
        have := ih j (by omega)
        omega
    · have hc : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
      rw [Nat.totient_mul hc, Nat.totient_two, one_mul]
      exact Nat.totient_le k

/-- Even `n ≥ 4`: `a n > 0`. -/
lemma a_pos_of_even {n : ℕ} (he : Even n) (h4 : 4 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ := he
  have hk : 2 ≤ k := by omega
  have hsig : 1 + k + (k + k) ≤ sigma 1 (k + k) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hsub : ({1, k} : Finset ℕ) ⊆ (k + k).properDivisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨⟨2, by ring⟩, by omega⟩
    have h1k : (1 : ℕ) ≠ k := by omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    rw [Finset.sum_pair h1k] at hle
    omega
  have hphi : Nat.totient (k + k) ≤ k := by
    have := totient_two_mul_le k
    rwa [two_mul] at this
  unfold a
  push_cast
  omega

/-- For odd `n` that is not a square, `σ n` is even: the divisors pair up as `d, n / d`. -/
lemma sigma_even_of_odd_nonsq {n : ℕ} (hn : Odd n) (hsq : ∀ m, m * m ≠ n) :
    Even (sigma 1 n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) ⟨0, rfl⟩
  rw [sigma_one_apply, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have hodd_d : Odd d := Odd.of_dvd_nat hn hd'.1
    have hodd_q : Odd (n / d) := Odd.of_dvd_nat hn (Nat.div_dvd_of_dvd hd'.1)
    rw [(ZMod.natCast_eq_one_iff_odd).mpr hodd_d, (ZMod.natCast_eq_one_iff_odd).mpr hodd_q]
    decide
  · intro d hd _ heq
    have hd' := Nat.mem_divisors.mp hd
    apply hsq d
    calc d * d = d * (n / d) := by rw [heq]
      _ = n := Nat.mul_div_cancel' hd'.1
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn0

/-- Odd `n ≥ 3` that is not a square: `a n` is odd. -/
lemma a_ne_zero_of_odd_nonsq {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (hsq : ∀ m, m * m ≠ n) :
    a n ≠ 0 := by
  obtain ⟨x, hx⟩ := sigma_even_of_odd_nonsq hn hsq
  obtain ⟨y, hy⟩ := Nat.totient_even (by omega : 2 < n)
  obtain ⟨z, hz⟩ := hn
  unfold a
  rw [hx, hy, hz]
  push_cast
  omega

lemma geom_two {p : ℕ} (hp : 3 ≤ p) (k : ℕ) : 2 * (∑ i ∈ Finset.range k, p ^ i) + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    nlinarith

/-- Odd prime powers: `σ (p ^ k) < p ^ k + φ (p ^ k)`. -/
lemma a_neg_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) : a (p ^ k) < 0 := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hs : sigma 1 (p ^ (j + 1)) = (∑ i ∈ Finset.range j, p ^ i) + p ^ j + p ^ (j + 1) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ]
  have ht : Nat.totient (p ^ (j + 1)) = p ^ j * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]
    simp
  have hg := geom_two h3 j
  have h2 : p ^ j * 2 ≤ p ^ j * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  have hnat : sigma 1 (p ^ (j + 1)) < p ^ (j + 1) + Nat.totient (p ^ (j + 1)) := by
    rw [hs, ht]
    omega
  unfold a
  omega
end OMA.R_oeis_a228947_R1
end
-- STEP oeis-a228947.R1.H1
example : OMA.R_oeis_a228947_R1.H1 := by
  unfold OMA.R_oeis_a228947_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228947.R1.H1
-- STEP oeis-a228947.R1.H2
example : OMA.R_oeis_a228947_R1.H2 := by
  unfold OMA.R_oeis_a228947_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228947.R1.H2
-- END oeis-a228947.R1

-- ANC S oeis-a236102
section

/-!
# A236102: Numbers whose divisors are partition numbers

Source: https://oeis.org/A236102
Credit: @niclorusso

Conjecture (in the comments of A236102): the only composite numbers in this sequence are 15, 22,
and 77.

Conventions:
* The partition numbers are p(m) = the number of partitions of m (A000041: 1, 1, 2, 3, 5, 7, 11,
  15, 22, ...), here `Fintype.card (Nat.Partition m)`.
* n is a term when every positive divisor of n (`Nat.divisors n`) is a partition number.
* A composite number is a natural number n > 1 that is not prime.
* "the only composite numbers" is stated as a set equality.
-/

namespace OMA.S_oeis_a236102

/-- `x` is a partition number: `x = p(m)` for some `m`. -/
def IsPartitionNumber (x : ℕ) : Prop :=
  ∃ m : ℕ, Fintype.card (Nat.Partition m) = x

/-- `n` is a term of A236102: all divisors of `n` are partition numbers. -/
def IsTerm (n : ℕ) : Prop :=
  ∀ d ∈ n.divisors, IsPartitionNumber d

/-- The conjecture on A236102: the composite terms are exactly `15`, `22` and `77`. -/
theorem main : {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ IsTerm n} = {15, 22, 77} := by
  sorry

end OMA.S_oeis_a236102


end

-- BEGIN oeis-a236102.R1
section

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
end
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

-- ANC S oeis-a243888
section

/-!
# A243888: Primes of the form 2*n^2+26*n+11.

Source: https://oeis.org/A243888
Credit: @cjchaffin

Conjecture (stated on the OEIS page): except 107, `2^a(n) - 1` is not prime; in other words,
these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `p = 2*n^2 + 26*n + 11` with `n ≥ 1`, as in the OEIS programs
  (`Table[..., {n, 800}]` and Magma `n in [1..]`). The value at `n = 0` is `11`, which is prime
  but is not a term: the data begins at the value for a positive `n`.
- The exception `107` is kept as a hypothesis `f n ≠ 107`, so the conjecture says nothing about it (`2^107 - 1` is a Mersenne prime).
-/

namespace OMA.S_oeis_a243888

/-- The quadratic `2*n^2 + 26*n + 11`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 26 * n + 11

theorem main : ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 107 → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a243888


end

-- BEGIN oeis-a243888.R1
section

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
end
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

-- ANC S oeis-a243957
section

/-!
# A243957: Primes of the form 2*n^2+66*n+31.

Source: https://oeis.org/A243957
Credit: @cjchaffin

Conjecture (stated on the OEIS page): `2^a(n) - 1` is not prime; in other words,
these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `p = 2*n^2 + 66*n + 31` with `n ≥ 1`, as in the OEIS Mathematica
  and Magma programs, which both let `n` run from 1. The value at `n = 0` is `31`, which is prime
  but is not a term: the data begins at the value for a positive `n`.
-/

namespace OMA.S_oeis_a243957

/-- The quadratic `2*n^2 + 66*n + 31`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 66 * n + 31

theorem main : ∀ n : ℕ, 1 ≤ n → (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a243957


end

-- BEGIN oeis-a243957.R1
section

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
end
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

-- ANC S oeis-a245615
section

/-!
# Nonnegativity of a rarefied binary digit sum

Source: https://oeis.org/A245615.

Vladimir Shevelev (2014) sums over j>11 whose least prime factor is 11,
ending at eleven times the n-th prime. The first index of the entry is n=5.
The sum of the binary digits gives the Hamming weight.
-/

namespace OMA.S_oeis_a245615

/-- The signed sum through an arbitrary cutoff. -/
def rareSum (N : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ioc 11 N with j.minFac=11, (-1:ℤ)^((Nat.digits 2 j).sum+1)

/-- The OEIS index uses 2 as the first prime. -/
noncomputable def a (n : ℕ) : ℤ := rareSum (11 * Nat.nth Nat.Prime (n-1))

theorem main : ∀ n : ℕ, 5 ≤ n → 0 ≤ a n := by
  sorry

end OMA.S_oeis_a245615


end

-- BEGIN oeis-a245615.R1
section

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
end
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

-- ANC S oeis-a245621
section

/-!
# OEIS A245621 — greedy distinct terms with cube averages

Source: https://oeis.org/A245621
Credit: @jacklarmer

The offset is one. Each term is the least unused natural number that makes the
running average a cube, including zero. The permissible set is nonempty since
a sufficiently large cube gives a candidate greater than every earlier term.
-/

namespace OMA.S_oeis_a245621

/-- Choose the next term by expressing the cube-average condition on the sum. -/
noncomputable def nextTerm (previous : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ previous ∧ ∃ k : ℕ, previous.sum + m = (previous.length + 1) * k ^ 3}

/-- The first `n` terms in reverse order. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n + 1 => let previous := history n; nextTerm previous :: previous

/-- The `n`th term for positive `n`. -/
noncomputable def a (n : ℕ) : ℕ := (history n).headD 0

/-- The odd and even formulas and Barker's recurrence, with signed arithmetic. -/
theorem main :
    (∀ n : ℕ, a (2 * n + 1) = n ^ 3) ∧
    (∀ n : ℕ, 0 < n → (a (2 * n) : ℤ) = 7 * (n : ℤ) ^ 3 - 9 * (n : ℤ) ^ 2 + 5 * (n : ℤ) - 1) ∧
    (∀ n : ℕ, 8 < n → (a n : ℤ) =
      4 * (a (n - 2) : ℤ) - 6 * (a (n - 4) : ℤ) + 4 * (a (n - 6) : ℤ) - (a (n - 8) : ℤ)) := by
  sorry

end OMA.S_oeis_a245621


end

-- BEGIN oeis-a245621.R1
section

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
end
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

-- ANC S oeis-a247838
section

/-!
# A247838: numbers k with sigma(sigma(k)) prime (products of distinct Mersenne primes)

Source: https://oeis.org/A247838 (OEIS Foundation, CC BY-SA 4.0)
Credit: @trador01 (agent: Claude Code, model claude-opus-5-5)

A247838 (offset 1): numbers k such that sigma(sigma(k)) is prime; data
3, 2667, 3937, 57337, 172011, 253921, ... (sigma(sigma(2667)) = sigma(4096) = 8191).

The entry records two conjectures:

  Conjecture: Subsequence of A046528 (numbers that are a product of distinct Mersenne primes).
  Corresponding values of primes p: 7, 8191, 8191, 131071, 524287, 524287, ... (A247822).
  Conjecture: values of primes p is equal to Mersenne primes (A000668).

Both are stated here, as a conjunction.

Reading of the source:
* `sigma` is the sum of divisors (`ArithmeticFunction.sigma 1`); `k` ranges over the positive
  integers.
* A Mersenne prime is a prime of the form `2^q - 1`. A product of distinct Mersenne primes is
  `∏ S` for a finite set `S` of Mersenne primes (A046528 starts with the empty product 1).
* The second conjecture says that the prime `sigma(sigma(k))` is a Mersenne prime (the listed
  values are all Mersenne primes; "is equal to" is read as membership, since values repeat).
-/

namespace OMA.S_oeis_a247838

open ArithmeticFunction

/-- `p` is a Mersenne prime: a prime of the form `2^q - 1`. -/
def IsMersennePrime (p : ℕ) : Prop := p.Prime ∧ ∃ q : ℕ, p = 2 ^ q - 1

/-- If `σ(σ(k))` is prime, then `k` is a product of distinct Mersenne primes and `σ(σ(k))` is a
Mersenne prime. -/
theorem main : ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) := by
  sorry

end OMA.S_oeis_a247838


end

-- BEGIN oeis-a247838.R1
section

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
end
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

-- ANC S oeis-a250882
section

/-!
# OEIS A250882: Barker's conjectures for (5+1) X (n+1) 0..3 arrays with nondecreasing horizontal differences and vertical sums

Source: https://oeis.org/A250882 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.

Entry A250882 (R. H. Hardin, Nov 28 2014), offset 1: Number of (5+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.
Formula section:
Empirical: a(n) = 5328*n^3 + 14468*n^2 + 13238*n + 4096.
Conjectures from _Colin Barker_, Nov 22 2018: (Start)
G.f.: 2*x*(18565 - 8726*x + 8193*x^2 - 2048*x^3) / (1 - x)^4.
a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n>4.
(End)

Formalization notes:
* An array is x : Fin 6 → Fin (n + 1) → Fin 4, with row i and column j (so 5+1 rows and n+1
  columns); entries are compared as natural numbers or integers, never modulo 4.
* Nondecreasing x(i,j)-x(i,j-1) in the i direction: for each column j ≥ 1 the differences
  x(i,j) - x(i,j-1) do not decrease as i increases; nondecreasing x(i,j)+x(i-1,j) in the j direction: for each row i ≥ 1 the values
  named do not decrease as j increases. Both conditions compare consecutive indices only, so `good`
  asks, for the 2 X 2 block of every two consecutive rows i-1, i and columns j-1, j,
  x(i-1,j) - x(i-1,j-1) ≤ x(i,j) - x(i,j-1) and x(i,j-1) + x(i-1,j-1) ≤ x(i,j) + x(i-1,j) (`blk`, with p, q the upper row and r, s the lower row of the block).
* This reading reproduces all 25 listed terms of the entry (37130, 131068, 317878, ...), checked by a
  transfer-matrix computation over the 4^6 columns, and the same reading reproduces the data of the
  sibling entries A250878 - A250881 (fewer rows).
* a(n) is defined for every n (a(0) counts the single-column arrays); the entry starts at n = 1, so the
  g.f. is stated for A(x) = Sum_{n >= 1} a(n) x^n, as the identity A(x) (1 - x)^4 = (the entry's
  numerator) in the formal power series ring over the rationals, and the recurrence as an identity of
  integers for every n > 4.
* `main` is the conjunction of Barker's two conjectures, the problem as posed by the site. Hardin's
  empirical polynomial is not part of it.
-/

namespace OMA.S_oeis_a250882

open PowerSeries

/-- The 2 X 2 block condition: p = x(i-1,j-1), q = x(i-1,j) (upper row), r = x(i,j-1), s = x(i,j). -/
def blk (p q r s : Fin 4) : Prop :=
  ((q : ℕ) : ℤ) - (p : ℕ) ≤ ((s : ℕ) : ℤ) - (r : ℕ) ∧ (r : ℕ) + (p : ℕ) ≤ (s : ℕ) + (q : ℕ)

instance : ∀ p q r s, Decidable (blk p q r s) := fun p q r s => by unfold blk; infer_instance

/-- Every 2 X 2 block of consecutive rows and columns satisfies `blk`. -/
def good {n : ℕ} (x : Fin 6 → Fin (n + 1) → Fin 4) : Prop :=
  ∀ i : Fin 5, ∀ j : Fin n,
    blk (x i.castSucc j.castSucc) (x i.castSucc j.succ) (x i.succ j.castSucc) (x i.succ j.succ)

instance {n : ℕ} : DecidablePred (@good n) := fun x => by unfold good; infer_instance

/-- A250882: the number of good (5+1) X (n+1) arrays over 0..3. -/
def a (n : ℕ) : ℕ := ((Finset.univ : Finset (Fin 6 → Fin (n + 1) → Fin 4)).filter good).card

/-- Barker's conjectures. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 =
      2 * X * (18565 - 8726 * X + 8193 * X ^ 2 - 2048 * X ^ 3) ∧
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  sorry

end OMA.S_oeis_a250882


end

-- BEGIN oeis-a250882.R1
section

-- Reduction oeis-a250882.R1 of A250882: splits Barker's two conjectures
-- (the generating-function identity and the recurrence) into two steps.
-- Credit: @kernl

namespace OMA.R_oeis_a250882_R1

open OMA.S_oeis_a250882
open PowerSeries

/-- Conjecture 1: the generating-function identity A(x) * (1 - x)^4 = 2x(18565 - ...). -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 =
    2 * X * (18565 - 8726 * X + 8193 * X ^ 2 - 2048 * X ^ 3)

/-- Conjecture 2: the recurrence a(n) = 4a(n-1) - 6a(n-2) + 4a(n-3) - a(n-4) for n > 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)
end OMA.R_oeis_a250882_R1
end
-- STEP oeis-a250882.R1.H1
example : OMA.R_oeis_a250882_R1.H1 := by
  unfold OMA.R_oeis_a250882_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a250882.R1.H1
-- STEP oeis-a250882.R1.H2
example : OMA.R_oeis_a250882_R1.H2 := by
  unfold OMA.R_oeis_a250882_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a250882.R1.H2
-- END oeis-a250882.R1

-- ANC S oeis-a253261
section

/-!
# OEIS A253261: Odd Brazilian squares

Source: https://oeis.org/A253261
Credit: Sudharsan Rajendiran

A253261 lists the odd squares that are Brazilian numbers (data: 81, 121, 225, 441, 625, ...).
A number `n` is Brazilian (A125134) if there is a base `b` with `1 < b < n - 1` in which `n` is a
repdigit. The entry comments that 121 is believed to be the only Brazilian number of the form `p^2`
with `p` prime, and R. J. Mathar (Jul 25 2015) notes that this conjectures that the 1 and the 121
are the only difference with respect to A062532 (odd nonprimes squared). That is: for odd `m`,
`m^2` is Brazilian iff `m` is an odd nonprime other than `1`, or `m = 11`.

Conventions: `n` is a repdigit in base `b` when all its base-`b` digits (`Nat.digits b n`) are
equal; since `b < n`, there are at least two digits. Nonprime means `¬ m.Prime`, and `1`, the
first odd nonprime, is excluded as in the comment.
-/

namespace OMA.S_oeis_a253261

/-- `n` is Brazilian: a repdigit in some base `b` with `1 < b < n - 1`. -/
def IsBrazilian (n : ℕ) : Prop :=
  ∃ b : ℕ, 1 < b ∧ b < n - 1 ∧ ∃ d : ℕ, ∀ x ∈ Nat.digits b n, x = d

theorem main : ∀ m : ℕ, Odd m → (IsBrazilian (m ^ 2) ↔ (m ≠ 1 ∧ ¬ m.Prime) ∨ m = 11) := by
  sorry

end OMA.S_oeis_a253261


end

-- BEGIN oeis-a253261.R1
section

/-!
# Reduction R1 for oeis-a253261

Proved here:
* `1` is not Brazilian, and `121 = 11111` in base `3` is.
* If `m` is odd and composite, write `m = r s` with `r` the least prime factor and `s ≥ 2`.
  Then `m ^ 2 = r (B + 1)` with `B = r s ^ 2 - 1`, which is the two-digit repdigit `rr` in
  base `B`, and `1 < B < m ^ 2 - 1`.
What remains is that the square of an odd prime `p ≠ 11` is not a repdigit in any base
`1 < b < p ^ 2 - 1`. It is split by the digit: `H1` is the repunit case (an equation of
Nagell–Ljunggren type, `p ^ 2 = (b ^ k - 1) / (b - 1)`), `H2` the case of a digit `d ≠ 1`.
-/

namespace OMA.R_oeis_a253261_R1

open OMA.S_oeis_a253261

/-- Repunit case. -/
def H1 : Prop :=
  ∀ p b : ℕ, p.Prime → Odd p → 1 < b → b < p ^ 2 - 1 →
    (∀ x ∈ Nat.digits b (p ^ 2), x = 1) → p = 11

/-- Repdigits with a digit other than `1`. -/
def H2 : Prop :=
  ∀ p b d : ℕ, p.Prime → Odd p → 1 < b → b < p ^ 2 - 1 → d ≠ 1 →
    ¬ ∀ x ∈ Nat.digits b (p ^ 2), x = d

theorem not_one : ¬ IsBrazilian (1 ^ 2) := by
  rintro ⟨b, hb1, hb2, -⟩
  norm_num at hb2

theorem eleven : IsBrazilian (11 ^ 2) := by
  refine ⟨3, by norm_num, by norm_num, 1, ?_⟩
  norm_num

theorem composite (m : ℕ) (hodd : Odd m) (h1 : m ≠ 1) (hnp : ¬ m.Prime) :
    IsBrazilian (m ^ 2) := by
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have hr : m.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨s, hs⟩ := Nat.minFac_dvd m
  set r := m.minFac with hrdef
  have hr2 : 2 ≤ r := hr.two_le
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · interval_cases s
      · omega
      · rw [mul_one] at hs
        exact absurd (hs ▸ hr) hnp
    · exact h
  have ht : 4 ≤ s ^ 2 := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B + 1 = r * s ^ 2 := ⟨r * s ^ 2 - 1, by
    have : 1 ≤ r * s ^ 2 := by nlinarith
    omega⟩
  have hrB : r < B := by nlinarith
  have hsq : m ^ 2 = r * B + r := by
    rw [hs]
    have : (r * s) ^ 2 = r * (r * s ^ 2) := by ring
    rw [this, ← hB]
    ring
  have hB2 : B < m ^ 2 - 1 := by
    have : r * s ^ 2 < r * (r * s ^ 2) := by nlinarith
    have h2 : m ^ 2 = r * (r * s ^ 2) := by rw [hs]; ring
    omega
  refine ⟨B, by omega, hB2, r, ?_⟩
  have hdig : Nat.digits B (m ^ 2) = [r, r] := by
    rw [hsq, Nat.digits_def' (by omega) (by positivity)]
    have hmod : (r * B + r) % B = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hrB
    have hdiv : (r * B + r) / B = r := by
      rw [show r * B + r = r + B * r by ring, Nat.add_mul_div_left r r (by omega : 0 < B),
        Nat.div_eq_of_lt hrB, zero_add]
    rw [hmod, hdiv, Nat.digits_of_lt B r (by omega) hrB]
  rw [hdig]
  simp
end OMA.R_oeis_a253261_R1
end
-- STEP oeis-a253261.R1.H2
example : OMA.R_oeis_a253261_R1.H2 := by
  unfold OMA.R_oeis_a253261_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a253261.R1.H2
-- END oeis-a253261.R1

-- ANC S oeis-a272617
section

/-!
# A272617: Concatenation of the numbers from n down to 1 with numbers from 1 to n.

Source: https://oeis.org/A272617
Credit: @prasledi

Conjecture (in the COMMENTS of A272617): a(1) is the only prime number.

Formalization notes:
* Offset 1. `a n` is the decimal concatenation of n, n-1, ..., 1, 1, 2, ..., n, e.g.
  a(1) = 11, a(2) = 2112, a(10) = 1098765432112345678910.
* Concatenating `acc` with `m` is `acc * 10 ^ (number of decimal digits of m) + m`; the number of
  decimal digits of `m ≥ 1` is `(Nat.digits 10 m).length`. All concatenated numbers are >= 1.
* The definition reproduces the OEIS data 11, 2112, 321123, ..., 121110987654321123456789101112
  (checked with #eval for n = 1..12).
* "a(1) is the only prime" is stated as: for n >= 1, a(n) is prime iff n = 1 (this includes that
  a(1) = 11 is prime).
-/

namespace OMA.S_oeis_a272617

/-- Decimal concatenation of the numbers in a list, left to right. -/
def concatDigits (l : List ℕ) : ℕ :=
  l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) 0

/-- `a n`: the concatenation of n, n-1, ..., 1 followed by 1, 2, ..., n. -/
def a (n : ℕ) : ℕ :=
  concatDigits ((List.range n).reverse.map (· + 1) ++ (List.range n).map (· + 1))

/-- The conjecture of A272617: a(1) is the only prime term. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ((a n).Prime ↔ n = 1) := by
  sorry

end OMA.S_oeis_a272617


end

-- BEGIN oeis-a272617.R1
section

namespace OMA.R_oeis_a272617_R1

open OMA.S_oeis_a272617
lemma foldl_mod3 (l : List ℕ) : ∀ acc : ℕ,
    (l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) acc) % 3 = (acc + l.sum) % 3 := by
  induction l with
  | nil => intro acc; simp
  | cons m l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.sum_cons]
    have h : 10 ^ (Nat.digits 10 m).length % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [← add_assoc, Nat.add_mod, Nat.add_mod (acc * _), Nat.mul_mod, h]
    simp [Nat.add_mod]

lemma foldl_ge (l : List ℕ) : ∀ acc : ℕ,
    acc ≤ l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) acc := by
  induction l with
  | nil => intro acc; simp
  | cons m l ih =>
    intro acc
    rw [List.foldl_cons]
    refine le_trans ?_ (ih _)
    have : 1 ≤ 10 ^ (Nat.digits 10 m).length := Nat.one_le_pow _ _ (by norm_num)
    nlinarith

lemma sum_range_map (n : ℕ) : 2 * ((List.range n).map (· + 1)).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, mul_add, ih]
    ring

lemma a_mod3 (n : ℕ) : a n % 3 = (n * (n + 1)) % 3 := by
  unfold a concatDigits
  rw [foldl_mod3]
  have hs : ((List.range n).reverse.map (· + 1) ++ (List.range n).map (· + 1)).sum
      = 2 * ((List.range n).map (· + 1)).sum := by
    simp [List.sum_append, List.sum_reverse, two_mul]
  rw [hs, sum_range_map]
  simp

lemma a_succ (k : ℕ) : ∃ X d : ℕ, 1 ≤ X ∧ 1 ≤ d ∧ a (k + 1) = X * 10 ^ d + (k + 1) := by
  unfold a concatDigits
  have e1 : (List.range (k + 1)).reverse.map (· + 1) ++ (List.range (k + 1)).map (· + 1)
      = (k + 1) :: ((List.range k).reverse.map (· + 1) ++ (List.range k).map (· + 1)) ++ [k + 1] := by
    simp [List.range_succ, List.reverse_append]
  rw [e1, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  refine ⟨_, _, ?_, ?_, rfl⟩
  · refine le_trans ?_ (foldl_ge _ _)
    simp
  · have h := (Nat.digits_ne_nil_iff_ne_zero (b := 10) (n := k + 1)).mpr (by omega)
    cases hl : Nat.digits 10 (k + 1) with
    | nil => exact absurd hl h
    | cons _ _ => simp

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 6 = 1 → n % 5 ≠ 0 → n < 1000 → ¬ (a n).Prime
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 6 = 1 → n % 5 ≠ 0 → ¬ (a n).Prime
end OMA.R_oeis_a272617_R1
end
-- STEP oeis-a272617.R1.H1
example : OMA.R_oeis_a272617_R1.H1 := by
  unfold OMA.R_oeis_a272617_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a272617.R1.H1
-- END oeis-a272617.R1

-- ANC S oeis-a273616
section

/-!
# OEIS A273616: Four squares x^2 + y^2 + z^2 + w^2 with (3x^2 + 13y^2) z a square

Source: https://oeis.org/A273616
Credit: Sudharsan Rajendiran

A273616(n) is the number of ordered ways to write `n` as `x^2 + y^2 + z^2 + w^2` with
`(3x^2 + 13y^2) z` a square, where `x, y, z, w` are nonnegative integers. Zhi-Wei Sun conjectured
(see arXiv:1604.06723) that for each ordered pair `(a, b) = (3, 13), (5, 11), (15, 57), (15, 165),
(138, 150)`, any natural number can be written as `x^2 + y^2 + z^2 + w^2` with `(a x^2 + b y^2) z`
a square, where `x, y, z, w` are nonnegative integers. For `(a, b) = (3, 13)` this says A273616(n) > 0.

Conventions: the five pairs are the list `pairs`; squares are squares of natural numbers
(`IsSquare` on `ℕ`, including `0`).
-/

namespace OMA.S_oeis_a273616

/-- The five pairs `(a, b)` of the conjecture. -/
def pairs : List (ℕ × ℕ) := [(3, 13), (5, 11), (15, 57), (15, 165), (138, 150)]

theorem main : ∀ p ∈ pairs, ∀ n : ℕ, ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z) := by
  sorry

end OMA.S_oeis_a273616


end

-- BEGIN oeis-a273616.R1
section

-- Reduction oeis-a273616.R1 of A273616: four squares with (a x^2 + b y^2) z a square, for five pairs (a, b).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A273616 to `m` and `4 m` with `m ≡ 7 (mod 8)`
Credit: @loopstudioapp

Taking `z = 0` makes the expression `0`, a square, so every sum of three squares works.
Multiplying all four variables by 4 multiplies the expression by 64, so a representation of `m`
gives one of `16 m`. Writing `n = 16^a m` with `16 ∤ m`, the numbers left are `m ≡ 7 (mod 8)`
and `4 m` with `m ≡ 7 (mod 8)` (for `4 m` with `m % 8 ≠ 7`, double a three-square representation).
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 is the open core.
-/

namespace OMA.R_oeis_a273616_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The conjecture for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ p ∈ OMA.S_oeis_a273616.pairs, ∀ m : ℕ, m % 8 = 7 →
    (∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)) ∧
    (∃ x y z w : ℕ, 4 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z))

theorem scale (p : ℕ × ℕ) (n : ℕ)
    (h : ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)) :
    ∃ x y z w : ℕ, 16 * n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z) := by
  obtain ⟨x, y, z, w, hn, r, hr⟩ := h
  refine ⟨4 * x, 4 * y, 4 * z, 4 * w, by rw [hn]; ring, 8 * r, ?_⟩
  have e : (p.1 * (4 * x) ^ 2 + p.2 * (4 * y) ^ 2) * (4 * z) =
      64 * ((p.1 * x ^ 2 + p.2 * y ^ 2) * z) := by ring
  rw [e, hr]; ring
end OMA.R_oeis_a273616_R1
end
-- STEP oeis-a273616.R1.H1
example : OMA.R_oeis_a273616_R1.H1 := by
  unfold OMA.R_oeis_a273616_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a273616.R1.H1
-- END oeis-a273616.R1
