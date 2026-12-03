import OMAStatements.S_mo_472150
import Mathlib

namespace OMA.Aux472150
open OMA.S_mo_472150 ArithmeticFunction

lemma jordan_one (k : ℕ) : jordan k 1 = 1 := by simp [jordan]

lemma jordan_mul (k : ℕ) {m n : ℕ} (h : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    jordan k (m * n) = jordan k m * jordan k n := by
  unfold jordan
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union h.disjoint_primeFactors]
  push_cast
  ring

def J (k : ℕ) : ArithmeticFunction ℚ := ⟨fun n => if n = 0 then 0 else jordan k n, by simp⟩

lemma J_apply (k : ℕ) {n : ℕ} (hn : n ≠ 0) : J k n = jordan k n := by
  show (if n = 0 then 0 else jordan k n) = jordan k n
  rw [if_neg hn]

lemma J_mult (k : ℕ) : IsMultiplicative (J k) := by
  refine ⟨by rw [J_apply k one_ne_zero, jordan_one], fun {m n} h => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [J_apply k hm, J_apply k hn, J_apply k (mul_ne_zero hm hn), jordan_mul k h hm hn]

lemma jordan_pp (k : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    jordan k (p ^ (j + 1)) = ((p : ℚ) ^ (j + 1)) ^ k * (1 - 1 / (p : ℚ) ^ k) := by
  unfold jordan
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp, Finset.prod_singleton]
  push_cast
  ring

lemma sum_pp (k : ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), J k (p ^ j) = ((p : ℚ) ^ i) ^ k := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  induction i with
  | zero => simp [J_apply k one_ne_zero, jordan_one]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, J_apply k (pow_ne_zero _ hp.ne_zero), jordan_pp k hp]
    field_simp
    ring

lemma key (k : ℕ) :
    J k * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) = ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ ((J_mult k).mul isMultiplicative_zeta.natCast) _
    (isMultiplicative_pow.natCast)]
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_pp k hp, natCoe_apply, pow_apply,
    if_neg (by simp [hp.ne_zero])]
  push_cast
  ring

end OMA.Aux472150

open OMA.S_mo_472150 OMA.Aux472150 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  have h := congrArg (fun f : ArithmeticFunction ℚ => f n) (key k)
  simp only [coe_mul_zeta_apply, natCoe_apply, pow_apply] at h
  rw [if_neg (by omega)] at h
  rw [← Finset.sum_congr rfl (fun d hd => J_apply k (Nat.pos_of_mem_divisors hd).ne')]
  rw [h]
  push_cast
  ring
