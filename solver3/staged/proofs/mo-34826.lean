import OMAStatements.S_mo_34826
import Mathlib

namespace OMA.S_mo_34826.Proof

open OMA.S_mo_34826

variable {R : Type*} [CommRing R]

theorem dilate_one : dilate (R := R) 1 = RingHom.id _ := by
  unfold dilate
  rw [one_nsmul]
  exact AddMonoidAlgebra.mapDomainRingHom_id

theorem div_facts (n d : ℕ) (hd : d ∈ n.divisors.erase 1) : 0 < n / d ∧ 2 * (n / d) ≤ n := by
  rw [Finset.mem_erase, Nat.mem_divisors] at hd
  obtain ⟨h1, ⟨k, rfl⟩, h0⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at h0
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at h0
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  refine ⟨Nat.pos_of_ne_zero hk0, ?_⟩
  exact Nat.mul_le_mul_right k (by omega : 2 ≤ d)

theorem step_add (P Q : ℕ → LaurentPolynomial R) (n : ℕ) :
    step (fun j => P j + Q j) n = step P n + step Q n := by
  unfold step
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_add, mul_add]

theorem step_congr (P Q : ℕ → LaurentPolynomial R) (n : ℕ)
    (h : ∀ d ∈ n.divisors.erase 1, P (n / d) = Q (n / d)) : step P n = step Q n := by
  unfold step
  exact Finset.sum_congr rfl (fun d hd => by rw [h d hd])

theorem decomp (F' L' : ℕ → LaurentPolynomial R)
    (h : ∀ n, 0 < n → L' n = F' n + step F' n) :
    ∀ k n, 0 < n → step^[k] L' n = step^[k] F' n + step^[k + 1] F' n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    exact h n hn
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' step (k + 1),
      Function.iterate_succ_apply' step k, ← step_add]
    apply step_congr
    intro d hd
    have h2 := ih (n / d) (div_facts n d hd).1
    rw [Function.iterate_succ_apply'] at h2
    exact h2

theorem vanish (P : ℕ → LaurentPolynomial R) :
    ∀ k n, 0 < n → n < 2 ^ k → step^[k] P n = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn h
    simp at h
    omega
  | succ k ih =>
    intro n hn h
    rw [Function.iterate_succ_apply']
    show ∑ d ∈ n.divisors.erase 1, weight d * dilate d ((step^[k] P) (n / d)) = 0
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨h1, h2⟩ := div_facts n d hd
    rw [ih (n / d) h1 (by rw [pow_succ] at h; omega)]
    simp

theorem telescope (a : ℕ → LaurentPolynomial R) : ∀ N : ℕ,
    ∑ k ∈ Finset.range N, (-1 : LaurentPolynomial R) ^ k * (a k + a (k + 1)) =
      a 0 - (-1) ^ N * a N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end OMA.S_mo_34826.Proof

open OMA.S_mo_34826 OMA.S_mo_34826.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_34826.main := by
  intro R _ F L h n hn
  have h' : ∀ m, 0 < m → Polynomial.toLaurent (L m) =
      Polynomial.toLaurent (F m) + step (fun j => Polynomial.toLaurent (F j)) m := by
    intro m hm
    rw [← h m hm, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 hm.ne')]
    congr 1
    simp [weight, dilate_one]
  have hd := decomp (fun j => Polynomial.toLaurent (F j)) (fun j => Polynomial.toLaurent (L j)) h'
  have hsum : ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R) ^ k *
      (step^[k] (fun j => Polynomial.toLaurent (L j))) n =
      ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R) ^ k *
        ((step^[k] (fun j => Polynomial.toLaurent (F j))) n +
          (step^[k + 1] (fun j => Polynomial.toLaurent (F j))) n) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hd k n hn]
  rw [hsum, telescope (fun k => (step^[k] (fun j => Polynomial.toLaurent (F j))) n) n,
    vanish _ n n hn Nat.lt_two_pow_self]
  simp
