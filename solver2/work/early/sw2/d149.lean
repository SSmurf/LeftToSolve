import Mathlib
import FormalConjectures.OEIS.«239957»
import FormalConjectures.OEIS.«240088»
import FormalConjectures.OEIS.«2426»
import FormalConjectures.OEIS.«242775»
import FormalConjectures.OEIS.«243512»
import FormalConjectures.OEIS.«245211»
import FormalConjectures.OEIS.«245212»
import Mathlib.Dynamics.PeriodicPts.Lemmas
set_option maxHeartbeats 40000

-- BEGIN OeisA239957.conjecture.R1
section

/-!
Sun's conjecture that every prime has a primitive root of the form k^2 + 1.
Classical slice: for a safe prime p = 2q + 1 with q an odd prime, every
quadratic non-residue other than -1 is a primitive root (its order divides
2q and is not 1, 2 or q by Euler's criterion). Hence 2 = 1^2 + 1 works when
p = 3 mod 8 (second supplement), and 5 = 2^2 + 1 works when p = 2 or 3 mod 5
(quadratic reciprocity with 5). H1 is this infinite family; H2 is every
other prime, where the conjecture is still open.
-/

namespace OMA.R_OeisA239957_conjecture_R1

def H1 : Prop := ∀ q : ℕ, q.Prime → 2 < q → (2 * q + 1).Prime →
    ((2 * q + 1) % 8 = 3 ∨ (2 * q + 1) % 5 = 2 ∨ (2 * q + 1) % 5 = 3) →
    OeisA239957.A (2 * q + 1)

def H2 : Prop := ∀ p : ℕ, p.Prime →
    (∀ q : ℕ, q.Prime → 2 < q → p = 2 * q + 1 → ¬ (p % 8 = 3 ∨ p % 5 = 2 ∨ p % 5 = 3)) →
    OeisA239957.A p
end OMA.R_OeisA239957_conjecture_R1
end
-- STEP OeisA239957.conjecture.R1.H1
example : OMA.R_OeisA239957_conjecture_R1.H1 := by
  unfold OMA.R_OeisA239957_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA239957.conjecture.R1.H1
-- END OeisA239957.conjecture.R1

-- BEGIN OeisA240088.conjecture.R1
section

/-!
Triangular, square and pentagonal sums. The slice with pentagonal index
zero follows from composition of the norm x²+2y²: it suffices that each
prime in 8n+1 occurring to odd order is itself such a norm. For the other
inputs the remaining question asks for a pentagonal shift satisfying a
binary norm equation. Reduction modulo eight recovers the correct parities
of the two coordinates, as well as the triangular and square witnesses.
-/

namespace OMA.R_OeisA240088_conjecture_R1

open OeisA240088

def H1 : Prop := ∀ m : ℕ, 0 < m →
    (∀ p ∈ m.primeFactors, Odd (m.factorization p) →
      ∃ u v : ℕ, p = u^2 + 2*v^2) →
    ∃ x y : ℕ, m = x^2 + 2*y^2

def H2 : Prop := ∀ n : ℕ, (∃ p ∈ (8*n+1).primeFactors,
    Odd ((8*n+1).factorization p) ∧ ¬ ∃ u v : ℕ, p = u^2 + 2*v^2) →
    ∃ k : ℕ, k ≤ n+1 ∧ Nat.polygonalNumber 5 k ≤ n ∧
    ∃ x y : ℕ, 8*(n-Nat.polygonalNumber 5 k)+1 = x^2 + 2*y^2

section

private theorem norm_parity (m x y : ℕ) (he : 8*m+1 = x^2+2*y^2) :
    x%2=1 ∧ y%2=0 := by
  have hm := congrArg (fun a : ℕ => a%8) he
  have hx := Nat.mod_lt x (by decide : 0<8)
  have hy := Nat.mod_lt y (by decide : 0<8)
  simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod x,Nat.pow_mod y,Nat.mod_self,
    zero_mul,Nat.zero_mod,zero_add,Nat.one_mod,Nat.mod_mod] at hm
  generalize ha : x%8=a at hm hx
  generalize hb : y%8=b at hm hy
  have good : a%2=1 ∧ b%2=0 := by
    interval_cases a <;> interval_cases b <;> first | decide | norm_num at hm
  omega

private theorem split_norm (m x y : ℕ) (he : 8*m+1 = x^2+2*y^2) :
    ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Nat.triangular i + j^2 = m := by
  obtain ⟨hx,hy⟩ := norm_parity m x y he
  let i := x/2
  let j := y/2
  have h₁ : x = 2*i+1 := by dsimp [i]; omega
  have h₂ : y = 2*j := by dsimp [j]; omega
  rw [h₁,h₂] at he
  have heven : 2 ∣ i*(i+1) := by
    rcases Nat.even_or_odd i with ⟨v,hv⟩|⟨v,hv⟩
    · exact dvd_mul_of_dvd_left ⟨v,by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨v+1,by omega⟩ _
  have hhalf := Nat.div_mul_cancel heven
  have hval : Nat.triangular i+j^2=m := by
    unfold Nat.triangular
    nlinarith only [he,hhalf]
  refine ⟨i,j,?_,?_,hval⟩
  · nlinarith only [he,Nat.le_self_pow (by decide : 2≠0) i]
  · nlinarith only [he,Nat.le_self_pow (by decide : 2≠0) j]

private theorem insert_witness (n k x y : ℕ) (hk : k ≤ n+1)
    (hkn : Nat.polygonalNumber 5 k ≤ n)
    (he : 8*(n-Nat.polygonalNumber 5 k)+1 = x^2 + 2*y^2) : 0 < a n := by
  obtain ⟨i,j,hi,hj,hij⟩ := split_norm _ _ _ he
  have heq : Nat.triangular i+j^2+Nat.polygonalNumber 5 k=n := by omega
  simp only [a,Finset.sum_pos_iff,Finset.mem_range]
  refine ⟨i,by omega,j,by omega,k,by omega,?_⟩
  simp [heq]

end
end OMA.R_OeisA240088_conjecture_R1
end
-- STEP OeisA240088.conjecture.R1.H1
example : OMA.R_OeisA240088_conjecture_R1.H1 := by
  unfold OMA.R_OeisA240088_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA240088.conjecture.R1.H1
-- END OeisA240088.conjecture.R1

-- BEGIN OeisA2426.conjecture.R1
section

-- Reduction OeisA2426.conjecture.R1 of Central trinomial coefficients
-- Credit: @jagong-cmu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the known half (Z.-W. Sun): every prime p > 3 satisfies a(p) = 1 mod p^2.
-- H2 is the open half: no composite n > 3 satisfies a(n) = 1 mod n^2.

/-! Split of OeisA2426.conjecture into the known prime half and the open composite half. -/

namespace OMA.R_OeisA2426_conjecture_R1

def H1 : Prop := ∀ p : ℕ, 3 < p → p.Prime → OeisA2426.a p ≡ 1 [MOD p ^ 2]

def H2 : Prop := ∀ n : ℕ, 3 < n → ¬ n.Prime → ¬ OeisA2426.a n ≡ 1 [MOD n ^ 2]
end OMA.R_OeisA2426_conjecture_R1
end
-- STEP OeisA2426.conjecture.R1.H1
example : OMA.R_OeisA2426_conjecture_R1.H1 := by
  unfold OMA.R_OeisA2426_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA2426.conjecture.R1.H1
-- END OeisA2426.conjecture.R1

-- BEGIN OeisA242775.conjecture.R1
section

/-!
# OeisA242775.conjecture: split off the finite range

H1 is the conjecture for n ≤ 30, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 30.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA242775_conjecture_R1

/-- The finite range n ≤ 30. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 30 → 0 < OeisA242775.a n

/-- The open part: n > 30. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → 0 < OeisA242775.a n
end OMA.R_OeisA242775_conjecture_R1
end
-- STEP OeisA242775.conjecture.R1.H1
example : OMA.R_OeisA242775_conjecture_R1.H1 := by
  unfold OMA.R_OeisA242775_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA242775.conjecture.R1.H1
-- END OeisA242775.conjecture.R1

-- BEGIN OeisA243512.conjecture.R1
section

-- Reduction OeisA243512.conjecture.R1 of the OEIS A243512 conjecture
-- Credit: @marcusbuffett

/-!
# A243512: two infinite families of attained differences, and the open rest

`abundancyDiff i` is numerator minus denominator of `σ(i) / i` in lowest terms, and `a n` is the
least `i > 0` with `abundancyDiff i = n` (or `0`). The conjecture is that every `n` is attained.

* `H1` (provable): for every prime `p`, `n = p + 1` is attained (by `i = p ^ 2`, where
  `σ(p^2) / p^2 = (p^2 + p + 1) / p^2` is already reduced), and for every prime `p ≥ 5`,
  `n = (p + 3) / 2` is attained (by `i = 2 p`, where `σ(2p) / 2p = 3 (p + 1) / 2p` reduces to
  `(3 (p + 1) / 2) / p`).
* `H2` (open): every `n` outside these two families is attained.

These are elementary infinite families, not progress on the conjecture.
-/

namespace OMA.R_OeisA243512_conjecture_R1

/-- Provable: the families `p + 1` and `(p + 3) / 2` are attained. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → OeisA243512.a (p + 1) ≠ 0 ∧ (5 ≤ p → OeisA243512.a ((p + 3) / 2) ≠ 0)

/-- Open: every other difference is attained. -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, p.Prime → n ≠ p + 1) → (∀ p : ℕ, p.Prime → 5 ≤ p → n ≠ (p + 3) / 2) →
    OeisA243512.a n ≠ 0
end OMA.R_OeisA243512_conjecture_R1
end
-- STEP OeisA243512.conjecture.R1.H1
example : OMA.R_OeisA243512_conjecture_R1.H1 := by
  unfold OMA.R_OeisA243512_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA243512.conjecture.R1.H1
-- END OeisA243512.conjecture.R1

-- ANC R OeisA245211.conjecture.R2
section

namespace OMA.R_OeisA245211_conjecture_R2

open Finset

private theorem divisorSum_fixed_point {n : ℕ} (hn : n ≠ 0)
    (ha : OeisA245211.a n = n) :
    (∑ d ∈ n.divisors, d * d.divisors.card) = (n.divisors.card + 1) * n := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hn, sum_insert Nat.self_notMem_properDivisors]
  change n * n.divisors.card + OeisA245211.a n = _
  rw [ha]
  ring

private theorem divisorSum_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
      (∑ d ∈ m.divisors, d * d.divisors.card) * (∑ d ∈ n.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

private theorem squarefree_product_data (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, d * d.divisors.card) = ∏ p ∈ P, (2 * p + 1) ∧
      (∏ p ∈ P, p).divisors.card = 2 ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp' := hp p (mem_insert_self p P)
    have hP q (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ P, q) := by
      apply hp'.coprime_iff_not_dvd.mpr
      intro h
      obtain ⟨q, hq, hd⟩ := (hp'.prime.dvd_finsetProd_iff id).mp h
      exact hpP ((Nat.prime_dvd_prime_iff_eq hp' (hP q hq)).mp hd ▸ hq)
    have hdiv : p.divisors.card = 2 := by simp [hp'.divisors, Ne.symm hp'.ne_one]
    have hsum : (∑ d ∈ p.divisors, d * d.divisors.card) = 2 * p + 1 := by
      simp [hp'.divisors, Ne.symm hp'.ne_one, mul_comm, add_comm]
    obtain ⟨hs, hd⟩ := ih hP
    rw [prod_insert hpP, prod_insert hpP, card_insert_of_notMem hpP, divisorSum_mul hc,
      hc.card_divisors_mul, hdiv, hsum, hs, hd, pow_succ']
    exact ⟨rfl, rfl⟩

/-- Product equation for the distinct primes of a squarefree fixed point. -/
theorem squarefree_fixed_point_product {n : ℕ} (hs : Squarefree n) (ha : OeisA245211.a n = n) :
    (∏ p ∈ n.primeFactors, (2 * p + 1)) =
      (2 ^ n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, p := by
  have hn := Nat.prod_primeFactors_of_squarefree hs
  obtain ⟨hsum, hcard⟩ := squarefree_product_data n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [hn] at hsum hcard
  rw [← hsum, hn, divisorSum_fixed_point hs.ne_zero ha, hcard]

theorem baseProduct_lt {ι : Type*} (p : ι → ℕ) (s : Finset ι)
    (hs : s.Nonempty) (hp : ∀ i, (p i).Prime) :
    2 ^ s.card * (∏ i ∈ s, p i) < ∏ i ∈ s, (2 * p i + 1) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_lt_prod_of_nonempty (fun i _ => by have := (hp i).pos; positivity)
    (fun _ _ => Nat.lt_succ_self _) hs

theorem large_prime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hr : 2 ≤ Fintype.card ι)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (i : ι) : 2 ^ (Fintype.card ι - 1) < p i := by
  let s : Finset ι := univ.erase i
  have hcard : s.card = Fintype.card ι - 1 := by simp [s]
  have hc : s.card + 1 = Fintype.card ι := by omega
  have hs : s.Nonempty := card_pos.mp (by omega)
  have hpos : 0 < ∏ j ∈ s, p j := prod_pos fun j _ => (hp j).pos
  have hp1 : (2 * p i + 1) * (∏ j ∈ s, (2 * p j + 1)) =
      (2 ^ Fintype.card ι + 1) * (p i * ∏ j ∈ s, p j) := by
    dsimp [s]
    rw [mul_prod_erase _ (fun j => 2 * p j + 1) (mem_univ i),
      mul_prod_erase _ p (mem_univ i)]
    exact hprod
  have hlt := Nat.mul_lt_mul_of_pos_left (baseProduct_lt p s hs hp) (by positivity : 0 < 2 * p i + 1)
  rw [hp1, ← hc, pow_succ] at hlt
  simp only [← mul_assoc] at hlt
  have := (Nat.mul_lt_mul_right hpos).mp hlt
  have hgoal : 2 ^ s.card < p i := by nlinarith only [this]
  simpa [hcard] using hgoal

private theorem small_prime_product (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hsmall : P.card ≤ 2)
    (he : (∏ p ∈ P, (2 * p + 1)) = (2 ^ P.card + 1) * ∏ p ∈ P, p) :
    (∏ p ∈ P, p) = 21 := by
  rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega) with h0 | h1 | h2
  · simp [card_eq_zero.mp h0] at he
  · obtain ⟨p, hpSet⟩ := card_eq_one.mp h1
    have hp2 := (hp p (by simp [hpSet])).two_le
    rw [hpSet] at he
    norm_num at he
    omega
  · obtain ⟨p, q, hpq, hpSet⟩ := card_eq_two.mp h2
    have hp2 := (hp p (by simp [hpSet])).two_le
    have hq2 := (hp q (by simp [hpSet])).two_le
    have hprod : (2 * p + 1) * (2 * q + 1) = 5 * (p * q) := by
      simpa [h2, hpSet, hpq] using he
    have hfactor : (p - 2) * (q - 2) = 5 := by
      rw [show p = p - 2 + 2 by omega, show q = q - 2 + 2 by omega] at hprod
      nlinarith only [hprod]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨q - 2, hfactor.symm⟩ with h | h
    · rw [h] at hfactor
      have hp3 : p = 3 := by omega
      have hq7 : q = 7 := by omega
      norm_num [hpSet, hp3, hq7]
    · rw [h] at hfactor
      have hp7 : p = 7 := by omega
      have hq3 : q = 3 := by omega
      norm_num [hpSet, hp7, hq3]

private theorem even_prime_product_impossible (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hlarge : 3 ≤ P.card) (heven : Even P.card)
    (he : (∏ p ∈ P, (2 * p + 1)) = (2 ^ P.card + 1) * ∏ p ∈ P, p) : False := by
  have hc : Fintype.card P = P.card := by simp
  have htype : (∏ i : P, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card P + 1) * ∏ i : P, (i : ℕ) := by
    rw [hc]
    calc
      (∏ i : P, (2 * (i : ℕ) + 1)) = ∏ p ∈ P, (2 * p + 1) :=
        prod_coe_sort P (fun p => 2 * p + 1)
      _ = (2 ^ P.card + 1) * ∏ p ∈ P, p := he
      _ = (2 ^ P.card + 1) * ∏ i : P, (i : ℕ) :=
        congrArg (fun x : ℕ => (2 ^ P.card + 1) * x) (prod_coe_sort P (fun p => p)).symm
  have hpLarge (p : ℕ) (hm : p ∈ P) : 3 < p := by
    have hb := large_prime (fun i : P => (i : ℕ)) (fun i => hp i i.property)
      (by rw [hc]; omega) htype ⟨p, hm⟩
    change 2 ^ (Fintype.card P - 1) < p at hb
    rw [hc] at hb
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ P.card - 1 by omega)
    omega
  have hcast : (∏ p ∈ P, (2 * (p : ZMod 3) + 1)) =
        ((2 : ZMod 3) ^ P.card + 1) * ∏ p ∈ P, (p : ZMod 3) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_one, Nat.cast_ofNat]
      using congrArg (fun x : ℕ => (x : ZMod 3)) he
  have hpow : (2 : ZMod 3) ^ P.card = 1 := by
    rw [show (2 : ZMod 3) = -1 by decide, heven.neg_one_pow]
  have hnz (p : ℕ) (hm : p ∈ P) : (p : ZMod 3) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff p 3).mp hz
    have hp3 := (Nat.prime_dvd_prime_iff_eq (by decide) (hp p hm)).mp hd
    exact (hpLarge p hm).ne hp3
  have hright : ((2 : ZMod 3) ^ P.card + 1) * ∏ p ∈ P, (p : ZMod 3) ≠ 0 :=
    mul_ne_zero (by rw [hpow]; decide) (prod_ne_zero_iff.mpr hnz)
  have test : ∀ z : ZMod 3, z ≠ 0 → 2 * z + 1 ≠ 0 → z = 2 := by decide
  have ht (p : ℕ) (hm : p ∈ P) : (p : ZMod 3) = 2 := by
    apply test _ (hnz p hm)
    intro hz
    exact hright (hcast.symm.trans (prod_eq_zero hm hz))
  have hleft : (∏ p ∈ P, (2 * (p : ZMod 3) + 1)) = 1 := by
    calc
      (∏ p ∈ P, (2 * (p : ZMod 3) + 1)) = ∏ _p ∈ P, (2 : ZMod 3) :=
        prod_congr rfl fun p hm => by rw [ht p hm]; decide
      _ = 1 := by rw [prod_const, hpow]
  have hprod : (∏ p ∈ P, (p : ZMod 3)) = 1 := by
    rw [prod_congr rfl ht, prod_const, hpow]
  rw [hleft, hpow, hprod] at hcast
  exact (by decide : (1 : ZMod 3) ≠ (1 + 1) * 1) hcast

/-- Squarefree fixed points cannot have an odd prime-power number of prime factors. -/
def H1 : Prop :=
  ∀ n q k : ℕ, Squarefree n → q.Prime → Odd q → 0 < k →
    n.primeFactors.card = q ^ k → OeisA245211.a n ≠ n

/-- Exclude the remaining odd squarefree cases with fewer than 65 prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card < 65 →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → OeisA245211.a n ≠ n

/-- Exclude squarefree cases with at least 65 factors and no prime-power count. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → 65 ≤ n.primeFactors.card → Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → OeisA245211.a n ≠ n

/-- Exclude fixed points with repeated prime factors. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Squarefree n → OeisA245211.a n ≠ n
end OMA.R_OeisA245211_conjecture_R2
end

-- BEGIN OeisA245211.conjecture.R2.H3.R1
section

/-!
# Separate the 65-factor boundary case from the remaining large counts

The boundary case is stated without a bound on the integer itself.
After excluding it, oddness raises the remaining factor-count bound to 67.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1

/-- The first remaining squarefree count has no fixed point. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 65 →
    OeisA245211.a n ≠ n

/-- The remaining odd counts are at least 67 and are not prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 67 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    OeisA245211.a n ≠ n
end OMA.R_OeisA245211_conjecture_R2_H3_R1
end
-- STEP OeisA245211.conjecture.R2.H3.R1.H1
example : OMA.R_OeisA245211_conjecture_R2_H3_R1.H1 := by
  unfold OMA.R_OeisA245211_conjecture_R2_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA245211.conjecture.R2.H3.R1.H1
-- END OeisA245211.conjecture.R2.H3.R1

-- BEGIN OeisA245211.conjecture.R2.H3.R1.H2.R1
section

/-!
# Separate the 69-factor case from the remaining large counts

The non-prime-power hypothesis excludes counts 67, 71, and 73.
After excluding count 69, oddness raises the remaining bound to 75.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1

/-- The squarefree 69-factor case has no fixed point. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 69 →
    OeisA245211.a n ≠ n

/-- The remaining odd counts are at least 75 and are not prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 75 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    OeisA245211.a n ≠ n
end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1
end
-- STEP OeisA245211.conjecture.R2.H3.R1.H2.R1.H1
example : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA245211.conjecture.R2.H3.R1.H2.R1.H1
-- END OeisA245211.conjecture.R2.H3.R1.H2.R1

-- BEGIN OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1
section

/-!
# Split the large squarefree counts by the residues modulo three of the prime factors of 2^r+1

Let r be the number of prime factors of a squarefree n. A fixed point forces a
single cycle of primes with 2 * p (f i) + 1 = p i * d i and the product of the
cofactors d i equal to 2^r+1. Modulo three, a cofactor divisible by three can
only be followed by another one unless some cofactor is 2 modulo three. So if
no prime factor of 2^r+1 is 2 modulo three, all r cofactors are divisible by
three, which is impossible since 2^r+1 is below 3^r. This is H1, and it holds
for every r at least 3. It covers for example every r = 3^a * q with a at least 1
and q in 7, 13, 19, 31, 37, 43, 61 (so r = 93, 111, 117, 129, 147, 171, 183, 189, ...).
H2 is the parent hypothesis for the remaining counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1

/-- No squarefree fixed point when no prime factor of 2^r+1 is 2 modulo 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ n.primeFactors.card + 1 → p % 3 ≠ 2) →
    OeisA245211.a n ≠ n

/-- The remaining counts: some prime factor of 2^r+1 is 2 modulo 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 75 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    OeisA245211.a n ≠ n
end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1
end
-- STEP OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H1
example : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H1
-- END OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1

-- ANC R OeisA245212.conjecture.R1
section

-- Reduction OeisA245212.conjecture.R1 of Difference between $n \tau(n)$ and $\sum_{d \mid n, d < n} d \tau(d)$
-- Credit: @BetAdmin237
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Target: for n > 0, a(n) = sigma(n) iff n is a power of 2, where
-- a(n) = n tau(n) - sum over proper divisors d of n of d tau(d).
--
-- Proved outright in this file:
--  * for every prime p and k, a(p^k) = (k+1) p^k - sum_{j<k} (j+1) p^j (a_prime_pow);
--  * the backward direction: a(2^k) = 2^(k+1) - 1 = sigma(2^k) for every k (two_pow_holds);
--  * every odd prime power p^k (k >= 1) fails: a(p^k) = sigma(p^k) would force
--    sum_{j<k} (j+2) p^j = k p^k, but 2 sum_{j<k} (j+2) p^j + 2 <= (k+1) p^k for p >= 3
--    (odd_prime_pow_fails).
-- The remaining open core of the forward direction is split by the shape of n:
--  H1: odd n > 1 with at least two distinct prime factors;
--  H2: n = 2^k m with k >= 1 and m odd, m > 1.

namespace OMA.R_OeisA245212_conjecture_R1

open Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n → OeisA245212.a n ≠ (σ 1 n : ℤ)

def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → Odd m → 1 < m →
    OeisA245212.a (2 ^ k * m) ≠ (σ 1 (2 ^ k * m) : ℤ)

lemma a_prime_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    OeisA245212.a (p ^ k) =
      (p : ℤ) ^ k * (k + 1) - ∑ j ∈ range k, (p : ℤ) ^ j * (j + 1) := by
  unfold OeisA245212.a
  rw [Nat.divisors_prime_pow hp, card_map, card_range, Nat.properDivisors_prime_pow hp,
    sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.divisors_prime_pow hp, card_map, card_range]
  push_cast
  ring

lemma sigma_prime_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (σ 1 (p ^ k) : ℤ) = ∑ j ∈ range (k + 1), (p : ℤ) ^ j := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [mul_one]

lemma two_pow_sum (k : ℕ) :
    ∑ j ∈ range k, (2 : ℤ) ^ j * (j + 1) + 2 ^ (k + 1) = (k + 1) * 2 ^ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    have e : (2 : ℤ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    rw [e]
    have e2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e2] at ih ⊢
    nlinarith [ih]

lemma geom_two (k : ℕ) : ∑ j ∈ range (k + 1), (2 : ℤ) ^ j = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

lemma two_pow_holds (k : ℕ) : OeisA245212.a (2 ^ k) = (σ 1 (2 ^ k) : ℤ) := by
  rw [a_prime_pow 2 Nat.prime_two k, sigma_prime_pow 2 Nat.prime_two k]
  push_cast
  rw [geom_two]
  have := two_pow_sum k
  linarith

lemma odd_bound (p : ℕ) (hp3 : 3 ≤ p) (m : ℕ) :
    2 * (∑ j ∈ range (m + 1), (p : ℤ) ^ j * (j + 2)) + 2 ≤ (m + 2) * (p : ℤ) ^ (m + 1) := by
  have hpR : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    have hpos : (0 : ℤ) < (p : ℤ) ^ (m + 1) := by positivity
    have e : (p : ℤ) ^ (m + 1 + 1) = p * p ^ (m + 1) := by ring
    rw [e]
    have hm : (0 : ℤ) ≤ m := by exact_mod_cast Nat.zero_le m
    nlinarith [mul_le_mul_of_nonneg_right hpR hpos.le, mul_nonneg hm hpos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpR hpos.le) hm]

lemma odd_prime_pow_fails (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) :
    OeisA245212.a (p ^ k) ≠ (σ 1 (p ^ k) : ℤ) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  rw [a_prime_pow p hp k, sigma_prime_pow p hp k]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  intro h
  have hb := odd_bound p hp3 m
  have hsplit : ∑ j ∈ range (m + 1), (p : ℤ) ^ j * (j + 2) =
      ∑ j ∈ range (m + 1), (p : ℤ) ^ j * (j + 1) + ∑ j ∈ range (m + 1), (p : ℤ) ^ j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [sum_range_succ (fun j => (p : ℤ) ^ j) (m + 1)] at h
  have hpos : (0 : ℤ) < (p : ℤ) ^ (m + 1) := by positivity
  have hm : (0 : ℤ) ≤ m := by exact_mod_cast Nat.zero_le m
  push_cast at h hb
  nlinarith [mul_nonneg hm hpos.le]
end OMA.R_OeisA245212_conjecture_R1
end

-- BEGIN OeisA245212.conjecture.R1.H1.R1
section

/-! A245212 has a positive gap on every odd product of two distinct prime powers.
For such n the gap is at least n times its divisor count divided by eight.
This continues the prime-power reduction in project PR 488 for Jaroslav Krizek’s OEIS conjecture.
The remaining odd cases are separated by whether twice the totient reaches n. -/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The finite geometric sum at a prime bounded below by c + 1. -/
private lemma geom_bound (p c e : ℕ) (hp : c + 1 ≤ p) :
    c * (∑ j ∈ range (e + 1), p ^ j) ≤ (c + 1) * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ]
    simp only [pow_succ p e]
    nlinarith only [ih, Nat.mul_le_mul_right (p^e) hp]

/-- The loss of one in the leading coefficient is important for small exponents. -/
private lemma weighted_bound (p c e : ℕ) (hp : c + 1 ≤ p) :
    c * (∑ j ∈ range (e + 1), p ^ j * (j + 1)) ≤ ((c + 1) * e + c) * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hcoef : (c + 1) * e + c ≤ (e + 1) * p := by
      calc
        _ ≤ (e + 1) * (c + 1) := by nlinarith
        _ ≤ (e + 1) * p := Nat.mul_le_mul_left _ hp
    rw [sum_range_succ]
    simp only [pow_succ p e]
    nlinarith only [ih, Nat.mul_le_mul_right (p^e) hcoef]

private lemma moment_mul (u v : ℕ) (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d * d.divisors.card) =
    (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) := by
  let F : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta
  have hf : F.IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have he (n : ℕ) : F n = ∑ d ∈ n.divisors, d * d.divisors.card := by
    change ((ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta) n = _
    rw [ArithmeticFunction.mul_zeta_apply]
    simp only [pmul_apply, id_apply, sigma_zero_apply]
  simpa only [he] using hf.map_mul_of_coprime hc

private lemma moment_at_power (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d * d.divisors.card) =
    ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, card_map, card_range]

private lemma sharp_bound (p q e f : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (he : 0 < e) (hf : 0 < f) :
    8 * ((∑ d ∈ (p^e*q^f).divisors, d*d.divisors.card) + σ 1 (p^e*q^f)) ≤
      15 * ((p^e*q^f) * (p^e*q^f).divisors.card) := by
  have hc : (p^e).Coprime (q^f) := (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left e).pow_right f
  rw [moment_mul _ _ hc, moment_at_power p e hp, moment_at_power q f hq,
      isMultiplicative_sigma.map_mul_of_coprime hc, hc.card_divisors_mul]
  simp only [Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hq, card_map, card_range,
    sigma_apply_prime_pow hp, sigma_apply_prime_pow hq, mul_one]
  have hw := Nat.mul_le_mul (weighted_bound p 2 e hp3) (weighted_bound q 4 f hq5)
  have hs := Nat.mul_le_mul (geom_bound p 2 e hp3) (geom_bound q 4 f hq5)
  have hcoef : (3*e+2)*(5*f+4)+15 ≤ 15*((e+1)*(f+1)) := by nlinarith
  nlinarith only [hw, hs, Nat.mul_le_mul_right (p^e*q^f) hcoef]

private lemma gap_of_bound (n : ℕ) (hn : n ≠ 0)
    (h : 8 * ((∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n) ≤ 15 * (n*n.divisors.card)) :
    (n : ℤ)*n.divisors.card ≤ 8 * (OeisA245212.a n - (σ 1 n : ℤ)) := by
  have hs : (∑ d ∈ n.divisors, d*d.divisors.card) =
      n*n.divisors.card + ∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  rw [hs] at h
  have hz : (8:ℤ) * (((n:ℤ) * n.divisors.card +
        ∑ d ∈ n.properDivisors, (d:ℤ) * d.divisors.card) + (σ 1 n : ℤ)) ≤
        15 * ((n:ℤ) * n.divisors.card) := by exact_mod_cast h
  unfold OeisA245212.a
  omega

/-- Remaining inputs for which twice the totient is at least n. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n → n ≤ 2 * n.totient →
    (¬ ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ p ∧ 5 ≤ q ∧
      0 < e ∧ 0 < f ∧ n = p^e*q^f) → OeisA245212.a n ≠ (σ 1 n : ℤ)

/-- Remaining inputs for which twice the totient is below n. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n → 2 * n.totient < n →
    (¬ ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ p ∧ 5 ≤ q ∧
      0 < e ∧ 0 < f ∧ n = p^e*q^f) → OeisA245212.a n ≠ (σ 1 n : ℤ)
end OMA.R_OeisA245212_conjecture_R1_H1_R1
end
-- STEP OeisA245212.conjecture.R1.H1.R1.H1
example : OMA.R_OeisA245212_conjecture_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA245212.conjecture.R1.H1.R1.H1
-- END OeisA245212.conjecture.R1.H1.R1

-- BEGIN OeisA245212.conjecture.R1.H1.R1.H2.R1
section

/-! A reduction of the remaining odd A245212 branch. The quantitative H3 is
proved independently at the permanent source cited in the pull request. -/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Remaining odd inputs outside four-prime factorizations with least prime three. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n → 2 * n.totient < n →
    (¬ ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ p ∧ 5 ≤ q ∧
      0 < e ∧ 0 < f ∧ n = p^e*q^f) →
    (¬ ∃ k p q r e f g : ℕ, 0 < k ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      5 ≤ p ∧ p < q ∧ q < r ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ n = 3^k*p^e*q^f*r^g) →
    OeisA245212.a n ≠ (σ 1 n : ℤ)

/-- Four prime factors with least prime three, whose exponent is at least two. -/
def H2 : Prop :=
  ∀ k p q r e f g : ℕ, 2 ≤ k → p.Prime → q.Prime → r.Prime →
    5 ≤ p → p < q → q < r → 0 < e → 0 < f → 0 < g →
    let n := 3^k*p^e*q^f*r^g
    2 * n.totient < n → OeisA245212.a n ≠ (σ 1 n : ℤ)

/-- The sharp quantitative gap when the exponent of the least prime three is one. -/
def H3 : Prop :=
  ∀ p q r e f g : ℕ, p.Prime → q.Prime → r.Prime →
    5 ≤ p → p < q → q < r → 0 < e → 0 < f → 0 < g →
    let n := 3*p^e*q^f*r^g
    37*(n:ℤ)*n.divisors.card ≤ 288*(OeisA245212.a n - (σ 1 n : ℤ))
end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1
end
-- STEP OeisA245212.conjecture.R1.H1.R1.H2.R1.H3
example : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA245212.conjecture.R1.H1.R1.H2.R1.H3
-- END OeisA245212.conjecture.R1.H1.R1.H2.R1

-- BEGIN OeisA245212.conjecture.R1.H1.R2
section

/-! An effective search by distinct-prime rank for the odd case of A245212.
At a nonresonant prefix h the search absorbs one WHOLE bounded prime power.
A first resonance still has a bounded prefix and a bounded Euler subproduct;
only its extensions can remain unbounded at a fixed rank. The explicit
ceiling is very large. The finite test below is per rank, not one finite test
for all ranks. Credit for the original odd-input reduction: project PR 488. -/
namespace OMA.R_OeisA245212_conjecture_R1_H1_R2
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Effective dichotomy. At fixed rank the two alternatives give either a
bounded integer, or a bounded proper prefix and a finite Euler subproduct
whose largest prime divides the prefix divisor count. -/
def H1 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ n : ℕ, 1 < n → Odd n → OeisA245212.a n = (σ 1 n : ℤ) →
    let B := ceiling n.primeFactors.card 1
    n ≤ B ∨ ∃ u v : ℕ, ∃ T : Finset ℕ, ∃ non : T.Nonempty,
      u*v = n ∧ 1 < u ∧ 1 < v ∧ u ≤ B ∧ B < n ∧ u.Coprime v ∧
      u ∣ moment u ∧ moment u < 2*(u*σ 0 u) ∧ T ⊆ v.primeFactors ∧
      moment u * (∏ p ∈ T, p) = 2*(u*σ 0 u) * (∏ p ∈ T, (p-1)) ∧ T.max' non ∣ σ 0 u

/-- A finite negative test at each specified rank. Known odd prime powers
are not part of the search. -/
def H2 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ r : ℕ, ∀ n ∈ Icc 2 (ceiling r 1), n.primeFactors.card = r →
    Odd n → ¬IsPrimePow n → OeisA245212.a n ≠ (σ 1 n : ℤ)

/-- Resonant extensions beyond the finite test. At rank r, both the prefix
u and the largest prime in T range over finite explicit intervals. -/
def H3 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ u v : ℕ, 1 < u → 1 < v → Odd (u*v) → u.Coprime v →
    let B := ceiling (u*v).primeFactors.card 1
    u ≤ B → B < u*v → u ∣ moment u → moment u < 2*(u*σ 0 u) →
    ∀ T ⊆ v.primeFactors, ∀ non : T.Nonempty,
      moment u * (∏ p ∈ T, p) = 2*(u*σ 0 u) * (∏ p ∈ T, (p-1)) →
      T.max' non ∣ σ 0 u → OeisA245212.a (u*v) ≠ (σ 1 (u*v) : ℤ)
end OMA.R_OeisA245212_conjecture_R1_H1_R2
end
-- STEP OeisA245212.conjecture.R1.H1.R2.H1
example : OMA.R_OeisA245212_conjecture_R1_H1_R2.H1 := by
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA245212.conjecture.R1.H1.R2.H1
-- END OeisA245212.conjecture.R1.H1.R2

-- ANC R OeisA245212.conjecture.R1.H2.R2
section

-- Credit: @anmolspace. OpenAI Codex.
-- The divisor-sum multiplicativity and equality_nat/at_power_product helpers
-- are adapted from DomTheDeveloper, upstream reduction #1376. The exponent
-- inversion and the present reduction follow Anmol Sahu's sparsity manuscript.
namespace OMA.R_OeisA245212_conjecture_R1_H2_R2
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
private lemma moment_function :
    ∃ F : ArithmeticFunction ℕ, F.IsMultiplicative ∧
      ∀ n, F n = ∑ d ∈ n.divisors, d*d.divisors.card := by
  refine ⟨(ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta,
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta, ?_⟩
  intro n
  rw [ArithmeticFunction.mul_zeta_apply]
  simp only [pmul_apply, id_apply, sigma_zero_apply]

private lemma moment_mul (u v : ℕ) (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d*d.divisors.card) =
      (∑ d ∈ u.divisors, d*d.divisors.card)*(∑ d ∈ v.divisors, d*d.divisors.card) := by
  obtain ⟨F,hF,h⟩ := moment_function
  simpa only [h] using hF.map_mul_of_coprime hc

private lemma moment_at_power (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d*d.divisors.card) = ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, card_map, card_range]

private lemma equality_nat (n : ℕ) (hn : n ≠ 0) :
    OeisA245212.a n = (σ 1 n : ℤ) ↔
      (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2 * n * n.divisors.card := by
  have hs : (∑ d ∈ n.divisors, d*d.divisors.card) =
      n*n.divisors.card + ∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  rw [hs]
  unfold OeisA245212.a
  constructor
  · intro h
    zify
    linarith
  · intro h
    zify at h
    linarith

private lemma at_power_product (p e b : ℕ) (hp : p.Prime) (hb : b ≠ 0) (hc : p.Coprime b) :
    OeisA245212.a (p^e*b) = (σ 1 (p^e*b) : ℤ) ↔
      (∑ j ∈ range (e+1), ((j+1)*(∑ d ∈ b.divisors, d*d.divisors.card)+σ 1 b)*p^j) =
        (2*b*(e+1)*b.divisors.card)*p^e := by
  have hc' := hc.pow_left e
  rw [equality_nat _ (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hb),
    moment_mul _ _ hc', moment_at_power _ _ hp, isMultiplicative_sigma.map_mul_of_coprime hc',
    sigma_apply_prime_pow hp, hc'.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
  simp only [mul_one]
  have split : (∑ j ∈ range (e+1), ((j+1)*(∑ d ∈ b.divisors, d*d.divisors.card)+σ 1 b)*p^j) =
      (∑ j ∈ range (e+1), p^j*(j+1))*(∑ d ∈ b.divisors, d*d.divisors.card) +
        (∑ j ∈ range (e+1), p^j)*σ 1 b := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [split]
  ring_nf


private lemma geom2 (k : ℕ) : (∑ j ∈ range (k+1), 2^j) + 1 = 2^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ (2:ℕ) (k+1)]; omega

private lemma weighted2 (k : ℕ) : (∑ j ∈ range (k+1), 2^j*(j+1)) = k*2^(k+1)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,pow_succ (2:ℕ) (k+1)]
    ring

private lemma weighted_gt (m : ℕ) (hm : 1 < m) :
    m*m.divisors.card < ∑ d ∈ m.divisors, d*d.divisors.card := by
  have hone := Nat.one_mem_properDivisors_iff_one_lt.mpr hm
  have hrest : 0 < ∑ d ∈ m.properDivisors, d*d.divisors.card :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,hone,by simp⟩
  calc
    _ < m*m.divisors.card + ∑ d ∈ m.properDivisors, d*d.divisors.card := by omega
    _ = ∑ d ∈ insert m m.properDivisors, d*d.divisors.card := by rw [sum_insert Nat.self_notMem_properDivisors]
    _ = _ := by rw [Nat.insert_self_properDivisors (by omega)]

private lemma pow_gap (k : ℕ) (hk : 1 ≤ k) : k+2 < 2^(k+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have h := ih (by omega)
      rw [pow_succ (2:ℕ) (k+1+1)]
      omega

private lemma collapse (k m : ℕ) (hk : 1 ≤ k) (ho : Odd m) (hm : 1 < m)
    (heq : OeisA245212.a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    let A := m*m.divisors.card
    let F := ∑ d ∈ m.divisors, d*d.divisors.card
    let S := σ 1 m
    let x := A-S
    let y := F-A
    x / y = k ∧ 2^(k+1)*(x-k*y) = x+y := by
  dsimp only
  let A := m*m.divisors.card
  let F := ∑ d ∈ m.divisors, d*d.divisors.card
  let S := σ 1 m
  let x := A-S
  let y := F-A
  change x/y = k ∧ 2^(k+1)*(x-k*y)=x+y
  have hFA : A < F := weighted_gt m hm
  have hSA : S ≤ A := by
    change σ 1 m ≤ m*m.divisors.card
    rw [sigma_one_apply]
    calc
      _ ≤ ∑ _d ∈ m.divisors,m := sum_le_sum fun _ hd => Nat.divisor_le hd
      _ = _ := by simp [mul_comm]
  have hY : 0 < y := Nat.sub_pos_of_lt hFA
  have h1 : A = x+S := (Nat.sub_add_cancel hSA).symm
  have h2 : F = y+A := (Nat.sub_add_cancel hFA.le).symm
  have eqn := (at_power_product 2 k m Nat.prime_two (by omega) (Nat.coprime_two_left.mpr ho)).mp heq
  change (∑ j ∈ range (k+1), ((j+1)*F+S)*2^j) = (2*m*(k+1)*m.divisors.card)*2^k at eqn
  have expand : (∑ j ∈ range (k+1), ((j+1)*F+S)*2^j) =
      (∑ j ∈ range (k+1), 2^j*(j+1))*F + (∑ j ∈ range (k+1),2^j)*S := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have rhs : (2*m*(k+1)*m.divisors.card)*2^k=(k+1)*2^(k+1)*A := by
    dsimp [A]; rw [pow_succ]; ring
  rw [expand,weighted2,rhs] at eqn
  have geo := geom2 k
  have bal : 2^(k+1)*x = 2^(k+1)*(k*y) + x+y := by
    rw [h2,h1] at eqn
    nlinarith only [eqn,congrArg (fun n : ℕ => n*S) geo]
  have lo : k*y ≤ x := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^(k+1))
    omega
  have hi : x < (k+1)*y := by
    by_contra! h
    have p := pow_gap k hk
    have hh := Nat.mul_le_mul_left (2^(k+1)-1) h
    have hg := Nat.mul_lt_mul_of_pos_right p hY
    have hsub : (2^(k+1)-1)+1=2^(k+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    nlinarith only [bal,hh,hg,congrArg (fun n : ℕ => n*x) hsub,
      congrArg (fun n : ℕ => n*((k+1)*y)) hsub]
  constructor
  · exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hY).2 hi))
      ((Nat.le_div_iff_mul_le hY).2 lo)
  · rw [Nat.mul_sub]
    omega

/-- Residual single-candidate identity for odd square cofactors. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m →
    let A := m*m.divisors.card
    let F := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := A-σ 1 m
    let y := F-A
    let k := x/y
    1 ≤ k → 2^(k+1)*(x-k*y) ≠ x+y

/-- Residual single-candidate identity for odd nonsquare cofactors. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → ¬ IsSquare m →
    let A := m*m.divisors.card
    let F := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := A-σ 1 m
    let y := F-A
    let k := x/y
    1 ≤ k → 2^(k+1)*(x-k*y) ≠ x+y
end OMA.R_OeisA245212_conjecture_R1_H2_R2
end

-- BEGIN OeisA245212.conjecture.R1.H2.R2.H2.R1
section

/-! An exact two-adic exponent test and reduced Mersenne denominator
for the nonsquare odd cofactor in A245212. The earlier reduction by
anmolspace isolates k = x / y; this reduction checks its unique reduced
fraction only on compatible prime supports. -/
namespace OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R1
open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open private OMA.R_OeisA245212_conjecture_R1_H2_R2.at_power_product
  OMA.R_OeisA245212_conjecture_R1_H2_R2.geom2
  OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted2
  OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted_gt from OMAReductions.R_OeisA245212_conjecture_R1_H2_R2

private theorem numerator {a b u y : ℕ} (ha : 0<a) (eq : a*u=b*y) :
    let g := a.gcd b
    let Q := a/g
    Q∣y ∧ u=(b/g)*(y/Q) := by
  let g := a.gcd b
  let Q := a/g
  let P := b/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have aeq : Q*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have beq : P*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have qp : 0 < Q := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) gp
  have ab : Q*u=P*y := by
    apply Nat.eq_of_mul_eq_mul_right gp
    calc
      Q*u*g = Q*g*u := by ring
      _ = a*u := by rw [aeq]
      _ = b*y := eq
      _ = P*y*g := by rw [←beq]; ring
  have cp : Q.Coprime P := Nat.coprime_div_gcd_div_gcd gp
  have div : Q∣y := cp.dvd_of_dvd_mul_left (ab ▸ dvd_mul_right Q u)
  refine ⟨div,?_⟩
  apply Nat.eq_of_mul_eq_mul_left qp
  change Q*u = Q*(P*(y/Q))
  rw [ab,←Nat.mul_assoc,mul_comm Q P,Nat.mul_assoc,Nat.mul_div_cancel' div]

/-- Exact prime-exponent obstruction for a divisor equality, at any power of two. -/
def H1 : Prop :=
  ∀ k m : ℕ, Odd m → OeisA245212.a (2^k*m) = (σ 1 (2^k*m) : ℤ) →
    (let E := ∑ p : m.primeFactors, (m.factorization p+2).factorization 2
      let U := ∑ p : m.primeFactors, if Odd (m.factorization p) then ((p:ℕ)+1).factorization 2-1 else 0
      let H := 1+k+(k+1).factorization 2
      if U < H then E=m.primeFactors.card+U
      else if H < U then E=m.primeFactors.card+H else m.primeFactors.card+H<E)

/-- Only the numerator of one reduced fraction survives both the two-adic
test and the Mersenne denominator divisibility test. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → ¬ IsSquare m →
    let A := m*m.divisors.card
    let F := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := A-σ 1 m
    let y := F-A
    let k := x/y
    let D := 2^(k+1)-1
    let g := D.gcd (k+1)
    let Q := D/g
    1 ≤ k →
    (let E := ∑ p : m.primeFactors, (m.factorization p+2).factorization 2
      let U := ∑ p : m.primeFactors, if Odd (m.factorization p) then ((p:ℕ)+1).factorization 2-1 else 0
      let H := 1+k+(k+1).factorization 2
      if U < H then E=m.primeFactors.card+U
      else if H < U then E=m.primeFactors.card+H else m.primeFactors.card+H<E) → Q∣y → x%y ≠ ((k+1)/g)*(y/Q)
end OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R1
end
-- STEP OeisA245212.conjecture.R1.H2.R2.H2.R1.H1
example : OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA245212.conjecture.R1.H2.R2.H2.R1.H1
-- END OeisA245212.conjecture.R1.H2.R2.H2.R1
