import Mathlib
import FormalConjectures.ErdosProblems.«1160»
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option maxHeartbeats 40000

-- ANC R Erdos1160.erdos_1160.variants.sum.R1
section

/-!
Erdős problem 1160, sum variant. Reduction by @kamaleshanantha with Codex. This file proves the implication from H1 and H2.
The group enumeration estimates used to justify these hypotheses are due to
Yinan Li and Youming Qiao, arXiv:2610.14509v3, sections 15.5 and 15.7.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1

open Erdos1160

-- Below order 2^m, groups of 2-power order eventually account for at least half
-- of the isomorphism classes. See Corollary 15.10 at the cutoff 2^m - 1.
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (∑ n ∈ Finset.Ico 1 (2 ^ m), g n) ≤ 2 * (∑ k ∈ Finset.range m, g (2 ^ k))

-- On doubling the order from 2^m, the number of isomorphism classes eventually
-- more than triples. See the adjacent-order logarithmic estimate in section 15.7.
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, 3 * g (2 ^ m) < g (2 ^ (m + 1))

lemma sum_le_of_eventual_growth (a : ℕ → ℕ)
    (h : ∀ᶠ m : ℕ in atTop, 3 * a m < a (m + 1)) :
    ∀ᶠ m : ℕ in atTop, 2 * (∑ k ∈ Finset.range m, a k) ≤ a m := by
  obtain ⟨N, hg⟩ := Filter.eventually_atTop.mp h
  let S (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, a k
  have hs (m : ℕ) : S (m + 1) = S m + a m := Finset.sum_range_succ a m
  -- After N, each step recovers at least one unit of the initial cumulative deficit.
  have bound (t : ℕ) : 2 * S (N + t) + t ≤ a (N + t) + 2 * S N := by
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      omega
    | succ t ih =>
      have inc := hg (N + t) (by omega)
      change 2 * S ((N + t) + 1) + (t + 1) ≤ a ((N + t) + 1) + 2 * S N
      rw [hs]
      omega
  refine Filter.eventually_atTop.mpr ⟨N + 2 * S N, ?_⟩
  intro m hm
  have ht : 2 * S N ≤ m - N := by omega
  have he : N + (m - N) = m := by omega
  have hb := bound (m - N)
  rw [he] at hb
  change 2 * S m ≤ a m
  omega
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1
end

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H1.R1
section

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1

/-- Abelian groups at all smaller orders use at most half the available count of smaller 2-groups. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    2 * (∑ n ∈ Finset.Ico 1 (2 ^ m),
      (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ∀ a b : G, a * b = b * a}).ncard)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- It remains enough to bound the nonabelian contribution by three halves of that count. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    2 * ((∑ n ∈ Finset.Ico 1 (2 ^ m), g n) -
      (∑ n ∈ Finset.Ico 1 (2 ^ m),
        (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = n ∧ ∀ a b : G, a * b = b * a}).ncard))
      ≤ 3 * (∑ k ∈ Finset.range m, g (2 ^ k))

lemma add_contributions (a s p : ℕ) (ha : 2 * a ≤ p) (hn : 2 * (s - a) ≤ 3 * p) :
    s ≤ 2 * p := by omega
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H1
-- END Erdos1160.erdos_1160.variants.sum.R1.H1.R1

-- ANC R Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1
section

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1 of step Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2
-- Credit: @graydeveloper01

/-!
Split of the orders n < 2^m by the deficit of their 2-part.

The target only needs: the orders below 2^m that are not powers of two carry at most
half as many groups as the 2-power orders. Write d = 2^(m-r) for a fixed r.

* H1 (large deficit): the orders n < 2^m that are not multiples of 2^(m-r), all together,
  carry at most a quarter of g(2^(m-1)).
* H2 (bounded deficit): for a fixed q < 2^r that is not a power of two, the single order
  2^k * q carries at most a 2^(-(r+2)) fraction of g(2^(k+r-1)); the threshold on k may
  depend on r and q.

main is elementary: every n < 2^m is a power of two, or not a multiple of 2^(m-r), or
of the form 2^(m-r) * q with q < 2^r not a power of two (fewer than 2^r such orders).
The abelian classes are not needed: 2 * (S - A) ≤ 2 * S.

Both hypotheses are consequences of the 2-group domination theorem announced by
Yinan Li and Youming Qiao, arXiv:2610.14509 (together with the growth of g(2^k));
neither is known to follow from the classical Higman, Sims and Pyber estimates.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1

/-- Large deficit: for some fixed r, the orders below 2^m that are not multiples of
2^(m-r) carry in total at most a quarter of the number of groups of order 2^(m-1). -/
def H1 : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ᶠ m : ℕ in atTop,
    4 * (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter (fun n => ¬ 2 ^ (m - r) ∣ n), g n)
      ≤ g (2 ^ (m - 1))

/-- Bounded deficit: for fixed r and fixed q < 2^r not a power of two, the order 2^k * q
eventually carries at most a 2^(-(r+2)) fraction of the groups of order 2^(k+r-1). -/
def H2 : Prop :=
  ∀ r q : ℕ, 0 < r → q < 2 ^ r → (∀ j : ℕ, q ≠ 2 ^ j) → ∀ᶠ k : ℕ in atTop,
    2 ^ (r + 2) * g (2 ^ k * q) ≤ g (2 ^ (k + r - 1))

lemma pow_two_injective : Function.Injective (fun k : ℕ => 2 ^ k) :=
  Nat.pow_right_injective (le_refl 2)

lemma sum_union_le' (s t : Finset ℕ) (f : ℕ → ℕ) :
    ∑ n ∈ s ∪ t, f n ≤ ∑ n ∈ s, f n + ∑ n ∈ t, f n := by
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

/-- Every order below 2^m lies in one of the three populations. -/
lemma cover (m r : ℕ) (hrm : r ≤ m) :
    Finset.Ico 1 (2 ^ m) ⊆
      ((Finset.range m).image (fun k => 2 ^ k) ∪
        (Finset.Ico 1 (2 ^ m)).filter (fun n => ¬ 2 ^ (m - r) ∣ n)) ∪
        ((Finset.range (2 ^ r)).filter (fun q => ∀ j ∈ Finset.range r, q ≠ 2 ^ j)).image
          (fun q => 2 ^ (m - r) * q) := by
  intro n hn
  have hn' := Finset.mem_Ico.mp hn
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  by_cases hp : ∃ k, n = 2 ^ k
  · obtain ⟨k, rfl⟩ := hp
    exact Or.inl (Or.inl ⟨k, (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hn'.2, rfl⟩)
  · by_cases hd : 2 ^ (m - r) ∣ n
    · obtain ⟨q, rfl⟩ := hd
      refine Or.inr ⟨q, ⟨?_, ?_⟩, rfl⟩
      · have h2 : 2 ^ m = 2 ^ (m - r) * 2 ^ r := by
          rw [← pow_add]; congr 1; omega
        have h3 := hn'.2
        rw [h2] at h3
        exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
      · intro j _ hq
        apply hp
        exact ⟨m - r + j, by rw [hq, pow_add]⟩
    · exact Or.inl (Or.inr ⟨hn, hd⟩)
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1
end

-- ANC R Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1
section

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1
-- Reduces the large-deficit sum bound in R1 to four modular ingredients:
-- H1: dyadic cubic comparison on powers of two (already proved in R3 via W(0,a) + Higman)
-- H2: elementary pc-presentation bound for prime powers (already proved in R3.H1.R1.H2.R1.H1)
-- H3: solvable prescribed-Sylow bound (already proved by chief-series argument)
-- H4: non-solvable prescribed-Sylow bound (the sole CFSG-dependent piece)

open Filter Finset CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1

/-- Cubic comparison on powers of two with quadratic slack. -/
def H1 : Prop := ∃ C : ℕ, ∀ a m : ℕ, 3 ≤ m → a ≤ m →
  2^(2*m^3) * g (2^a)^27 ≤ g (2^m)^27 * 2^(2*a^3 + C*(m+1)^2)

/-- Elementary pc-presentation bound for prime powers. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → g (p^a)^6 * p^a ≤ p^(a^3)

/-- Prescribed-Sylow bound for solvable groups. -/
def H3 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2^m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤
    2^(E*(m+1)^2) * ∏ p ∈ n.primeFactors, g (p^n.factorization p)

/-- Prescribed-Sylow bound for non-solvable groups. -/
def H4 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2^m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G}).ncard ≤
    2^(E*(m+1)^2) * ∏ p ∈ n.primeFactors, g (p^n.factorization p)

lemma g_one_pos : 1 ≤ g 1 := by
  have hmem : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Equiv.Perm (Fin 1))) ∈
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 1} :=
    ⟨FiniteGrp.of (Equiv.Perm (Fin 1)), by change Nat.card (Equiv.Perm (Fin 1)) = 1; simp, rfl⟩
  have hfin : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 1}).Finite := by
    classical
    let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 1}
    have hcard : ∀ x : S, Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = 1 := by
      rintro ⟨_, G, hG, rfl⟩
      obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
      let e : (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G :=
        Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)
      exact (Nat.card_congr e.toEquiv).trans hG
    let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin 1 := fun x =>
      (Finite.equivFin _).trans (finCongr (hcard x))
    let tab : S → Fin 1 → Fin 1 → Fin 1 := fun x a b => e x ((e x).symm a * (e x).symm b)
    have hinj : Function.Injective tab := by
      intro x y hxy
      let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
        { toEquiv := (e x).trans (e y).symm
          map_mul' := fun a b => by
            have h := congrFun (congrFun hxy (e x a)) (e x b)
            simp only [tab, Equiv.symm_apply_apply] at h
            show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
            rw [h, Equiv.symm_apply_apply] }
      apply Subtype.ext
      calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
            (Quotient.out_eq _).symm
        _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
            Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
              (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
        _ = y.1 := Quotient.out_eq _
    have : Finite S := Finite.of_injective tab hinj
    exact Set.toFinite S
  exact Set.ncard_pos hfin |>.mpr ⟨_, hmem⟩

lemma profile_mul_le (a q : ℕ) (hq : Odd q) :
    (∏ p ∈ (2^a * q).primeFactors, g (p ^ (2^a * q).factorization p)) ≤
      g (2^a) * ∏ p ∈ q.primeFactors, g (p ^ q.factorization p) := by
  have hqpos : 0 < q := by obtain ⟨u, hu⟩ := hq; omega
  have hcop : (2^a).Coprime q := hq.coprime_two_left.pow_left a
  have htwo : (2^a) ≠ 0 := (Nat.two_pow_pos a).ne'
  rw [Nat.primeFactors_mul htwo hqpos.ne', Finset.prod_union hcop.disjoint_primeFactors]
  have side {u v : ℕ} (hv : v ≠ 0) (huv : u.Coprime v) :
      ∀ p ∈ u.primeFactors, (u * v).factorization p = u.factorization p := by
    intro p hp
    have hnd : ¬ p ∣ v := fun hd => Finset.disjoint_left.mp huv.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hv⟩)
    rw [Nat.factorization_mul_of_coprime huv, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, Nat.add_zero]
  have hright : (∏ p ∈ q.primeFactors, g (p ^ (2^a * q).factorization p)) =
      ∏ p ∈ q.primeFactors, g (p ^ q.factorization p) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.mul_comm (2^a) q, side htwo hcop.symm p hp]
  rw [hright]
  apply Nat.mul_le_mul_right
  cases a with
  | zero =>
    simp only [pow_zero, Nat.primeFactors_one, Finset.prod_empty]
    exact g_one_pos
  | succ k =>
    have hpf : (2^(k+1)).primeFactors = {2} := Nat.primeFactors_prime_pow (by omega) (by decide)
    rw [hpf, Finset.prod_singleton]
    have h2 : (2^(k+1) * q).factorization 2 = k + 1 := by
      rw [side hqpos.ne' hcop 2 (by simp [hpf]), Nat.Prime.factorization_pow (by decide)]
      simp
    rw [h2]

lemma odd_prime_pow_bound (hpc : H2) {p e t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hle : p^e ≤ 2^t) :
    g (p^e)^162 ≤ (p^e)^(11 * t^2) := by
  have hx : 11 * e ≤ 7 * t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc (2:ℕ)^(11*e) = (2^11)^e := pow_mul ..
      _ ≤ (p^7)^e := Nat.pow_le_pow_left
          ((by decide : 2^11 ≤ 3^7).trans (Nat.pow_le_pow_left hp3 7)) _
      _ = (p^e)^7 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2^t)^7 := Nat.pow_le_pow_left hle _
      _ = 2^(7*t) := by rw [← pow_mul, Nat.mul_comm]
  have hs : 27 * e^2 ≤ 11 * t^2 := by
    nlinarith only [Nat.pow_le_pow_left hx 2, Nat.zero_le (t^2)]
  have hb : g (p^e)^6 ≤ p^(e^3) :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)).trans (hpc p e hp)
  calc g (p^e)^162 = (g (p^e)^6)^27 := by rw [← pow_mul]
    _ ≤ (p^(e^3))^27 := Nat.pow_le_pow_left hb 27
    _ = (p^e)^(27 * e^2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (p^e)^(11 * t^2) := Nat.pow_le_pow_right (Nat.pow_pos hp.pos) hs

lemma odd_profile_bound (hpc : H2) {q t : ℕ} (ho : Odd q) (hq : q < 2^t) :
    (∏ p ∈ q.primeFactors, g (p ^ q.factorization p))^162 ≤ 2^(11 * t^3) := by
  have hqpos : 0 < q := by obtain ⟨u, hu⟩ := ho; omega
  have hlocal : ∀ p ∈ q.primeFactors, g (p ^ q.factorization p)^162 ≤ (p ^ q.factorization p)^(11 * t^2) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by
      have hn2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hprime.two_le
      omega
    have hle : p ^ q.factorization p ≤ 2^t :=
      (Nat.le_of_dvd hqpos (Nat.ordProj_dvd q p)).trans hq.le
    exact odd_prime_pow_bound hpc hprime hp3 hle
  calc (∏ p ∈ q.primeFactors, g (p ^ q.factorization p))^162
      = ∏ p ∈ q.primeFactors, g (p ^ q.factorization p)^162 := (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ q.primeFactors, (p ^ q.factorization p)^(11 * t^2) := Finset.prod_le_prod' hlocal
    _ = q^(11 * t^2) := by
        have he : (∏ p ∈ q.primeFactors, p ^ q.factorization p) = q :=
          Nat.prod_factorization_pow_eq_self hqpos.ne'
        rw [Finset.prod_pow, he]
    _ ≤ (2^t)^(11 * t^2) := Nat.pow_le_pow_left hq.le _
    _ = 2^(11 * t^3) := by rw [← pow_mul]; congr 1; ring

lemma exponent_budget {a s C E : ℕ} (hs : 9 * (6 * C + 162 * E + 162 + 80) + 100 ≤ s) :
    162 * (a + s + 3) + 12 * a^3 + 6 * C * (a + s + 1)^2 + 162 * E * (a + s + 2)^2 + 11 * (s + 1)^3 ≤
      12 * (a + s)^3 := by
  have h1 : 1 ≤ a + s := by omega
  have h2 : (a + s + 1)^2 ≤ 9 * (a + s)^2 := by
    have : a + s + 1 ≤ 3 * (a + s) := by omega
    have hsq := Nat.pow_le_pow_left this 2
    linarith [show (3 * (a + s))^2 = 9 * (a + s)^2 by ring]
  have h3 : (a + s + 2)^2 ≤ 9 * (a + s)^2 := by
    have : a + s + 2 ≤ 3 * (a + s) := by omega
    have hsq := Nat.pow_le_pow_left this 2
    linarith [show (3 * (a + s))^2 = 9 * (a + s)^2 by ring]
  have h4 : a + s + 3 ≤ 9 * (a + s)^2 := by
    have hsq : a + s ≤ (a + s)^2 := by simpa only [pow_two] using Nat.le_mul_self (a + s)
    linarith
  have h5 : 33 * s^2 + 33 * s + 11 ≤ 80 * (a + s)^2 := by
    have hs1 : 1 ≤ s := by omega
    have hssq : s ≤ s^2 := by simpa only [pow_two] using Nat.le_mul_self s
    have hle : s^2 ≤ (a + s)^2 := Nat.pow_le_pow_left (Nat.le_add_left s a) 2
    linarith
  have h6 : 9 * (6 * C + 162 * E + 162 + 80) * (a + s)^2 ≤ s * (a + s)^2 :=
    Nat.mul_le_mul_right _ (by linarith)
  have hcub : 12 * (a + s)^3 = 12 * a^3 + 36 * a^2 * s + 36 * a * s^2 + 12 * s^3 := by ring
  have hsq : s * (a + s)^2 = a^2 * s + 2 * a * s^2 + s^3 := by ring
  have hsp : 11 * (s + 1)^3 = 11 * s^3 + 33 * s^2 + 33 * s + 11 := by ring
  have hC := Nat.mul_le_mul_left (6 * C) h2
  have hE := Nat.mul_le_mul_left (162 * E) h3
  have h162 := Nat.mul_le_mul_left 162 h4
  have hdist : 9 * (6 * C + 162 * E + 162 + 80) * (a + s)^2 =
      6 * C * (9 * (a + s)^2) + 162 * E * (9 * (a + s)^2) + 162 * (9 * (a + s)^2) + 720 * (a + s)^2 := by
    ring
  linarith [Nat.zero_le (a^2 * s), Nat.zero_le (a * s^2), Nat.zero_le ((a + s)^2)]

lemma sub_ge_of_lt_sub {a m r : ℕ} (hm : r + 4 ≤ m) (ha : a < m - r) : r ≤ m - 1 - a := by
  omega

lemma mul_rearrange (A B D1 D2 X2 : ℕ) :
    B * (A * (D1 * X2 * D2)) = (B * D1 * D2) * (A * X2) := by
  ring
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1
end

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1
section

/-!
Split the cubic comparison on powers of two (`R1.H1.R1.H2.R1.H1.R1.H1`) into:
* `H1`: the sharp quadratic-error upper bound on groups of order `2^m`,
  `g (2^m)^27 * 2^(9 * m^2) ≤ 2^(2 * m^3)` eventually;
* `H2`: Higman's lower bound `2^(2 * m^3) ≤ g (2^m)^27 * 2^(12 * m^2)` for `3 ≤ m`.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, g (2^m)^27 * 2 ^ (9 * m^2) ≤ 2 ^ (2 * m^3)

def H2 : Prop := ∀ m : ℕ, 3 ≤ m → 2^(2*m^3) ≤ g (2^m)^27 * 2^(12*m^2)

theorem upper_all (h1 : H1) : ∃ K : ℕ, ∀ a : ℕ, g (2^a)^27 ≤ 2^(2*a^3 + K) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h1
  refine ⟨∑ a ∈ range A, g (2^a)^27, fun a => ?_⟩
  by_cases ha : A ≤ a
  · calc g (2^a)^27 ≤ g (2^a)^27 * 2 ^ (9 * a^2) := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ 2 ^ (2 * a^3) := hA a ha
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · have hmem : a ∈ range A := mem_range.mpr (by omega)
    calc g (2^a)^27 ≤ ∑ a ∈ range A, g (2^a)^27 :=
          single_le_sum (f := fun a => g (2^a)^27) (fun _ _ => Nat.zero_le _) hmem
      _ ≤ 2 ^ (∑ a ∈ range A, g (2^a)^27) := Nat.lt_two_pow_self.le
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- END Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1
section

/-! Split the upper estimate by the binary class-two quotient and the
generator-rank interval. These are the root, bounded-width, central wide,
and off-strip populations in the proof of Su and Xia, arXiv:2610.11092.
The bounded-width estimate is allowed to overlap the other populations. -/

open Filter Erdos1160 CategoryTheory
open scoped commutatorElement
namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    K = ⊥}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

def H2 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    Nat.card F ≤ 2^192000*Nat.card K}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

def H3 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    let d := Nat.log 2 (frattini G).index
    K ≠ ⊥ ∧ 2^192000*Nat.card K < Nat.card F ∧ (1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

def H4 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    let d := Nat.log 2 (frattini G).index
    K ≠ ⊥ ∧ ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

lemma count_from_cover {X : Type*} (B C D E : Set X)
    (cover : ∀x, x∈B ∨ x∈C ∨ x∈D ∨ x∈E) :
    Nat.card X ≤ B.ncard+C.ncard+D.ncard+E.ncard := by
  classical
  by_cases h : Finite X
  · let _ := h
    have eq : Set.univ = (B∪C∪D∪E) := by
      ext x
      simpa only [Set.mem_univ,Set.mem_union,true_iff,or_assoc] using cover x
    rw [←Set.ncard_univ,eq]
    have a := Set.ncard_union_le (B∪C∪D) E
    have b := Set.ncard_union_le (B∪C) D
    have c := Set.ncard_union_le B C
    omega
  · let _ : Infinite X := not_finite_iff_infinite.mp h
    simp

lemma max_budget (a b c d n f z : ℕ) (h : n≤a+b+c+d)
    (ha : (4*a)^27*f≤z) (hb : (4*b)^27*f≤z)
    (hc : (4*c)^27*f≤z) (hd : (4*d)^27*f≤z) : n^27*f≤z := by
  let T := max (max a b) (max c d)
  have H : (4*T)^27*f≤z := by
    have hT : T=a ∨ T=b ∨ T=c ∨ T=d := by dsimp [T];omega
    rcases hT with e|e|e|e <;> rw [e] <;> assumption
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [T];omega : n≤4*T) 27)).trans H
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4
-- END Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1
section

/-!
Reduce the non-solvable prescribed-Sylow bound `R1.H1.R1.H2.R1.H1.R1.H4` to:
* `H1`, `H2`: the two minimal simple-group inputs (2-generation of finite nonabelian simple
  groups and at most two nonisomorphic finite nonabelian simple groups of any given order,
  identical to `R3.H1.R1.H3.R2.H1` and `H2`).
* `H3`: Pyber's prescribed-Sylow assembly conditional on polynomial bounds for the count and
  automorphism group size of finite nonabelian simple groups.
-/

open CategoryTheory Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1

/-- Every finite nonabelian simple group is 2-generated. -/
def H1 : Prop := ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
  ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤

/-- At most two nonisomorphic finite nonabelian simple groups have any given order. -/
def H2 : Prop := ∀ s : ℕ,
  Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

/-- Conditional prescribed-Sylow assembly for all finite groups of order `n < 2^m`. -/
def H3 : Prop :=
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  (∀ s : ℕ, Nat.card (simples s) ≤ s ^ 2) →
  (∀ (s : ℕ) (z : simples s), Nat.card (MulAut z.val.property.choose) ≤ s ^ 2) →
  ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2 ^ m →
    g n ≤ 2 ^ (E * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

lemma aut_card_of_generating_pair {S : Type*} [Group S] [Finite S] {u v : S}
    (hgen : Subgroup.closure ({u, v} : Set S) = ⊤) : Nat.card (MulAut S) ≤ Nat.card S ^ 2 := by
  let code (a : MulAut S) := (a u, a v)
  have inj : Function.Injective code := by
    intro a b he
    have eq : a.toMonoidHom = b.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      rcases hx with rfl | hx
      · exact congrArg Prod.fst he
      · obtain rfl : x = v := hx
        exact congrArg Prod.snd he
    ext x
    exact DFunLike.congr_fun eq x
  simpa only [Nat.card_prod, pow_two] using Nat.card_le_card_of_injective code inj

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  have hcard : ∀ x : S, Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = n := by
    rintro ⟨_, G, hG, rfl⟩
    obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
    let e : (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G :=
      Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)
    exact (Nat.card_congr e.toEquiv).trans hG
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (hcard x))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3
-- END Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H2.R1
section

/-!
Reduction of the adjacent-order growth estimate to lower and upper bounds for
groups of order 2^m. The powers of 27 express both bounds using integers.
The lower bound follows from explicit families of central extensions. The
upper bound would follow from Li and Qiao, arXiv:2610.14509v3, Theorem 1.1.
-/

open Filter Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1

def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m^3) ≤ g (2^m)^27 * 2 ^ (13 * m^2)

def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, g (2^m)^27 * 2 ^ (9 * m^2) ≤ 2 ^ (2 * m^3)

lemma rearrange_four_factors (p q r s : ℕ) :
    (p*q)*r*s = (q*s)*(p*r) := by ring

lemma exponent_gap (m : ℕ) (hm : 64 ≤ m) :
    2*m^3 + 54 + 13*(m+1)^2 < 2*(m+1)^3 + 9*m^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  apply Nat.lt_iff_add_one_le.mpr
  apply Nat.le.intro (k := 2*k^2+236*k+6846)
  ring

lemma compare_bounds (a b m : ℕ) (hm : 64 ≤ m)
    (hup : a^27 * 2^(9*m^2) ≤ 2^(2*m^3))
    (hlo : 2^(2*(m+1)^3) ≤ b^27 * 2^(13*(m+1)^2)) : 3*a < b := by
  apply lt_of_not_ge
  intro bad
  have three : (3:ℕ)^27 ≤ 2^54 := calc
    (3:ℕ)^27 ≤ (2^2)^27 := Nat.pow_le_pow_left (by decide) _
    _ = 2^54 := (Nat.pow_mul 2 2 27).symm
  have bound : (2:ℕ) ^ (2*(m+1)^3 + 9*m^2) ≤ 2 ^ (2*m^3 + 54 + 13*(m+1)^2) := calc
    _ = 2^(2*(m+1)^3) * 2^(9*m^2) := Nat.pow_add _ _ _
    _ ≤ (b^27 * 2^(13*(m+1)^2)) * 2^(9*m^2) := Nat.mul_le_mul_right _ hlo
    _ ≤ ((3*a)^27 * 2^(13*(m+1)^2)) * 2^(9*m^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bad _))
    _ = (a^27 * 2^(9*m^2)) * (3^27 * 2^(13*(m+1)^2)) := by
      rw [Nat.mul_pow]
      exact rearrange_four_factors _ _ _ _
    _ ≤ 2^(2*m^3) * (2^54 * 2^(13*(m+1)^2)) :=
      Nat.mul_le_mul hup (Nat.mul_le_mul_right _ three)
    _ = (2^(2*m^3) * 2^54) * 2^(13*(m+1)^2) := (Nat.mul_assoc _ _ _).symm
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add]
  exact (Nat.not_le_of_gt (exponent_gap m hm))
    ((Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp bound)
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1
-- END Erdos1160.erdos_1160.variants.sum.R1.H2.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1
section

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1

/-- Groups with central elementary abelian Frattini subgroup. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (2 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
        frattini G ≤ Subgroup.center G ∧ (∀ x : frattini G, x*x = 1)}).ncard)^27 *
        2^(9*m^2) ≤ 2^(2*m^3)

/-- Groups whose Frattini subgroup fails at least one of the two conditions. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (2 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
        ¬ (frattini G ≤ Subgroup.center G ∧ (∀ x : frattini G, x*x = 1))}).ncard)^27 *
        2^(9*m^2) ≤ 2^(2*m^3)

lemma union_bound {α : Type*} (A B : Set α) (t u : ℕ)
    (ha : (2*A.ncard)^27*t ≤ u) (hb : (2*B.ncard)^27*t ≤ u) :
    (A∪B).ncard^27*t ≤ u := by
  have hs := Set.ncard_union_le A B
  rcases le_total A.ncard B.ncard with h | h
  · exact (Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by omega : (A∪B).ncard ≤ 2*B.ncard) 27)).trans hb
  · exact (Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by omega : (A∪B).ncard ≤ 2*A.ncard) 27)).trans ha
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.H1
-- END Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2
section

/-! Split the upper estimate by the binary class-two quotient and the
generator-rank interval. These are the root, bounded-width, central wide,
and off-strip populations in the proof of Su and Xia, arXiv:2610.11092.
The bounded-width estimate is allowed to overlap the other populations. -/

open Filter Erdos1160 CategoryTheory
open scoped commutatorElement
namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2

def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    K = ⊥}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

def H2 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    Nat.card F ≤ 2^192000*Nat.card K}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

def H3 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    let d := Nat.log 2 (frattini G).index
    K ≠ ⊥ ∧ 2^192000*Nat.card K < Nat.card F ∧ (1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

def H4 : Prop := ∀ᶠ m : ℕ in atTop,
  let A : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    let d := Nat.log 2 (frattini G).index
    K ≠ ⊥ ∧ ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3)

lemma count_from_cover {X : Type*} (B C D E : Set X)
    (cover : ∀x, x∈B ∨ x∈C ∨ x∈D ∨ x∈E) :
    Nat.card X ≤ B.ncard+C.ncard+D.ncard+E.ncard := by
  classical
  by_cases h : Finite X
  · let _ := h
    have eq : Set.univ = (B∪C∪D∪E) := by
      ext x
      simpa only [Set.mem_univ,Set.mem_union,true_iff,or_assoc] using cover x
    rw [←Set.ncard_univ,eq]
    have a := Set.ncard_union_le (B∪C∪D) E
    have b := Set.ncard_union_le (B∪C) D
    have c := Set.ncard_union_le B C
    omega
  · let _ : Infinite X := not_finite_iff_infinite.mp h
    simp

lemma max_budget (a b c d n f z : ℕ) (h : n≤a+b+c+d)
    (ha : (4*a)^27*f≤z) (hb : (4*b)^27*f≤z)
    (hc : (4*c)^27*f≤z) (hd : (4*d)^27*f≤z) : n^27*f≤z := by
  let T := max (max a b) (max c d)
  have H : (4*T)^27*f≤z := by
    have hT : T=a ∨ T=b ∨ T=c ∨ T=d := by dsimp [T];omega
    rcases hT with e|e|e|e <;> rw [e] <;> assumption
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [T];omega : n≤4*T) 27)).trans H
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H1
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H2
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H2
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H3
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H3 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H3
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H4
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H4 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R2.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2.H4
-- END Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R2

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R3
section

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R3 of step Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2
-- Credit: @gertjanvdgoot

/-!
Split the groups of order 2^m by d, where 2^d is the index of the subgroup F generated by the
squares (G/F is elementary abelian of rank d).

* H1 (large rank, 5m ≤ 6d): elementary. The pc-presentation count with the series through F
  bounds these classes by (m+1) * 2^((91/1296) m^3), so 27 * log2 (2 * count) is about
  1.896 m^3 + O(log m), far below 2 m^3 - 9 m^2.
* H2 (smaller rank, 6d < 5m): the bulk of the groups; this is the sharp upper bound
  log2 g(2^m) ≤ (2/27) m^3 - (1/3) m^2 restricted to these classes (Li and Qiao,
  arXiv:2610.14509, give (2/27) m^3 - (4/9) m^2 + O(m)).

main: g(2^m) is at most the sum of the two counts, hence at most twice the larger one.
-/

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R3

/-- Twice the classes of order 2^m with a large square-subgroup index satisfy the cubic bound. -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  (2 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
    5*m ≤ 6*Nat.log 2 (Subgroup.closure (Set.range (fun x : G => x*x))).index}).ncard)^27 *
    2^(9*m^2) ≤ 2^(2*m^3)

/-- The same for the classes of order 2^m with a smaller square-subgroup index. -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop,
  (2 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
    ¬ 5*m ≤ 6*Nat.log 2 (Subgroup.closure (Set.range (fun x : G => x*x))).index}).ncard)^27 *
    2^(9*m^2) ≤ 2^(2*m^3)

/-- The classes of order n split along any property of the representative. -/
theorem split_le (n : ℕ) (P : FiniteGrp.{0} → Prop) :
    g n ≤ (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ P G}).ncard +
      (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ P G}).ncard := by
  unfold g
  have h : {G : FiniteGrp.{0} | Nat.card G = n} =
      {G : FiniteGrp.{0} | Nat.card G = n ∧ P G} ∪ {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ P G} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  rw [h, Set.image_union]
  exact Set.ncard_union_le _ _
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R3
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R3.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R3.H1
-- END Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R3

-- BEGIN Erdos1160.erdos_1160.variants.sum.R1.H2.R2
section

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H2.R2 of step Erdos1160.erdos_1160.variants.sum.R1.H2
-- Credit: @gertjanvdgoot

/-!
Split the groups of order 2^m by d, where 2^d is the index of the subgroup F generated by the
squares (so G/F is elementary abelian of rank d).

* H1 (large rank, 5m ≤ 6d): elementary. Running the pc-presentation count with the series through
  F, all power and commutator codes vanish in the first d coordinates, so these classes number at
  most 2^(C(m+1,3) - C(d+1,3)) ≤ 2^((m^3 - d^3)/6) ≤ 2^((91/1296) m^3) ≈ 2^(0.0702 m^3), while
  Higman gives g(2^(m+1)) ≥ 2^(0.0741 m^3 - O(m^2)).
* H2 (smaller rank, 6d < 5m): contains the bulk of the groups (Higman's family has d ≈ 2m/3); the
  bound is the growth of g(2^m), i.e. the sharp two-group enumeration (Li and Qiao,
  arXiv:2610.14509).

main: g(2^m) is at most the sum of the two counts.
-/

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2

/-- Classes of order 2^m whose square subgroup has index at least 2^(5m/6), times six, are
fewer than the groups of order 2^(m+1). -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  6 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
    5*m ≤ 6*Nat.log 2 (Subgroup.closure (Set.range (fun x : G => x*x))).index}).ncard < g (2^(m+1))

/-- The same for the classes whose square subgroup has index below 2^(5m/6). -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop,
  6 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
    ¬ 5*m ≤ 6*Nat.log 2 (Subgroup.closure (Set.range (fun x : G => x*x))).index}).ncard < g (2^(m+1))

/-- The classes of order n split along any property of the representative. -/
theorem split_le (n : ℕ) (P : FiniteGrp.{0} → Prop) :
    g n ≤ (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ P G}).ncard +
      (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ P G}).ncard := by
  unfold g
  have h : {G : FiniteGrp.{0} | Nat.card G = n} =
      {G : FiniteGrp.{0} | Nat.card G = n ∧ P G} ∪ {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ P G} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  rw [h, Set.image_union]
  exact Set.ncard_union_le _ _
end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2
end
-- STEP Erdos1160.erdos_1160.variants.sum.R1.H2.R2.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R1.H2.R2.H1
-- END Erdos1160.erdos_1160.variants.sum.R1.H2.R2

-- ANC R Erdos1160.erdos_1160.variants.sum.R2
section

-- Reduction Erdos1160.erdos_1160.variants.sum.R2 of Erdős Problem 1160 — sum
-- Credit: @exehamza
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2

def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2 * ∑ k ∈ Finset.range m, g (2 ^ k) ≤ g (2 ^ m)

def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m) * g (2 ^ (m - 2)) ≤ g (2 ^ m)
end OMA.R_Erdos1160_erdos_1160_variants_sum_R2
end

-- BEGIN Erdos1160.erdos_1160.variants.sum.R2.H1.R1
section

-- Reduction Erdos1160.erdos_1160.variants.sum.R2.H1.R1 of step Erdos1160.erdos_1160.variants.sum.R2.H1
-- Credit: @gertjanvdgoot

/-!
Split the two-power terms g(2^k), k < m, at 4k ≤ 3m.

* H1 (low powers, k ≤ 3m/4): elementary. The pc-presentation bound g(2^k)^6 ≤ 2^(k^3) gives
  g(2^k) ≤ 2^((27/64) m^3 / 6) ≈ 2^(0.0703 m^3), while Higman's lower bound gives
  g(2^m) ≥ 2^((2 m^3 - 12 m^2)/27) ≈ 2^(0.0741 m^3). The cubic margin absorbs the factor 4m.
* H2 (high powers, 3m/4 < k < m): needs growth of g(2^k) between k and m with m - k < m/4,
  i.e. the sharp two-group enumeration (Li and Qiao, arXiv:2610.14509). This is the hard range.

main adds the two halves.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1

/-- Four times the low two-power terms stay below g(2^m). -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  4 * ∑ k ∈ (Finset.range m).filter (fun k => 4 * k ≤ 3 * m), g (2 ^ k) ≤ g (2 ^ m)

/-- Four times the high two-power terms stay below g(2^m). -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop,
  4 * ∑ k ∈ (Finset.range m).filter (fun k => ¬ 4 * k ≤ 3 * m), g (2 ^ k) ≤ g (2 ^ m)
end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H1
-- END Erdos1160.erdos_1160.variants.sum.R2.H1.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1
section

-- Reduction Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1 of step Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2
-- Credit: @FarzanAhmedHossain

/-!
The high two-power terms are controlled by the two-group frontier alone.

* H1 is the Higman-type lower bound, word for word the solved step
  Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1: 2^(2m^3) ≤ g(2^m)^27 * 2^(13 m^2).
* H2 is the two-group frontier, word for word Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2:
  g(2^m)^27 * 2^(9 m^2) ≤ 2^(2 m^3), i.e. log₂ g(2^m) ≤ (2/27) m^3 - m^2/3
  (Li and Qiao, arXiv:2610.14509v3, Theorem 1.1, gives -4/9 instead of -1/3).

For 3m/4 < k < m the exponent gap is 2m^3 + 9k^2 - 2k^3 - 13m^2 ≥ 2m^2 - 24m + 11, which beats the
factor (4m)^27 ≤ 2^(27(m+2)) once m ≥ 30, so each term satisfies 4 m g(2^k) ≤ g(2^m), and summing
the at most m terms gives the step. The same frontier statement closes R1.H2, R2.H3 and
R3.H1.R1.H1, so this ties R2.H1 to the single open 2-group estimate.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1

/-- The Higman-type lower bound for groups of order `2^m`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m^3) ≤ g (2^m)^27 * 2 ^ (13 * m^2)

/-- The two-group frontier: an upper bound with second-order term `-m^2/3`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, g (2^m)^27 * 2 ^ (9 * m^2) ≤ 2 ^ (2 * m^3)

/-- `2k^3 - 9k^2` is nondecreasing from `k = 3` on (additive form). -/
lemma cubic_mono (k j : ℕ) (h3 : 3 ≤ k) (hkj : k ≤ j) :
    2 * k^3 + 9 * j^2 ≤ 2 * j^3 + 9 * k^2 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have h1 : 18 * k ≤ 6 * k^2 := by nlinarith
  have h2 : 9 * e ≤ 6 * k * e := by nlinarith
  nlinarith [Nat.mul_le_mul_left e h1, Nat.mul_le_mul_left e h2, Nat.zero_le (e^3)]

/-- The exponent inequality at the top term `k = j = m - 1`. -/
lemma exponent_gap_top (j : ℕ) (hj : 39 ≤ j) :
    27 * (j + 1 + 2) + 2 * j^3 + 13 * (j + 1)^2 ≤ 2 * (j + 1)^3 + 9 * j^2 := by
  nlinarith

/-- The exponent inequality for one high term. -/
lemma exponent_gap (m k : ℕ) (hm : 40 ≤ m) (hk : k + 1 ≤ m) (hk' : 3 * m < 4 * k) :
    27 * (m + 2) + 2 * k^3 + 13 * m^2 ≤ 2 * m^3 + 9 * k^2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hmono := cubic_mono k j (by omega) (by omega)
  have htop := exponent_gap_top j (by omega)
  linarith

lemma four_mul_le_two_pow (m : ℕ) : 4 * m ≤ 2 ^ (m + 2) := by
  calc 4 * m ≤ 4 * 2 ^ m := Nat.mul_le_mul_left 4 (Nat.lt_two_pow_self (n := m)).le
    _ = 2 ^ (m + 2) := by rw [pow_add]; ring

/-- One high term, from the two bounds. -/
lemma term_le {a b m k : ℕ} (hm : 40 ≤ m) (hk : k + 1 ≤ m) (hk' : 3 * m < 4 * k)
    (hup : a ^ 27 * 2 ^ (9 * k^2) ≤ 2 ^ (2 * k^3))
    (hlo : 2 ^ (2 * m^3) ≤ b ^ 27 * 2 ^ (13 * m^2)) : 4 * m * a ≤ b := by
  have hpos : 0 < 2 ^ (9 * k^2) * 2 ^ (13 * m^2) := by positivity
  have key : (4 * m * a) ^ 27 * (2 ^ (9 * k^2) * 2 ^ (13 * m^2)) ≤
      b ^ 27 * (2 ^ (9 * k^2) * 2 ^ (13 * m^2)) := by
    calc (4 * m * a) ^ 27 * (2 ^ (9 * k^2) * 2 ^ (13 * m^2))
        = (4 * m) ^ 27 * (a ^ 27 * 2 ^ (9 * k^2)) * 2 ^ (13 * m^2) := by ring
      _ ≤ (2 ^ (m + 2)) ^ 27 * 2 ^ (2 * k^3) * 2 ^ (13 * m^2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (four_mul_le_two_pow m) _) hup)
      _ = 2 ^ (27 * (m + 2) + 2 * k^3 + 13 * m^2) := by
          rw [← pow_mul, ← pow_add, ← pow_add, mul_comm (m + 2) 27]
      _ ≤ 2 ^ (2 * m^3 + 9 * k^2) := Nat.pow_le_pow_right (by norm_num) (exponent_gap m k hm hk hk')
      _ = 2 ^ (2 * m^3) * 2 ^ (9 * k^2) := pow_add _ _ _
      _ ≤ b ^ 27 * 2 ^ (13 * m^2) * 2 ^ (9 * k^2) := Nat.mul_le_mul_right _ hlo
      _ = b ^ 27 * (2 ^ (9 * k^2) * 2 ^ (13 * m^2)) := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num : (27 : ℕ) ≠ 0)).mp (Nat.le_of_mul_le_mul_right key hpos)
end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H1
-- END Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.R1
section

-- Credit: @LordMike
-- Port of reductions/Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.lean by @kamaleshanantha (PR #626) onto the identical hypothesis statement Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1

/-- Groups with central elementary abelian Frattini subgroup. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (2 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
        frattini G ≤ Subgroup.center G ∧ (∀ x : frattini G, x*x = 1)}).ncard)^27 *
        2^(9*m^2) ≤ 2^(2*m^3)

/-- Groups whose Frattini subgroup fails at least one of the two conditions. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (2 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
        ¬ (frattini G ≤ Subgroup.center G ∧ (∀ x : frattini G, x*x = 1))}).ncard)^27 *
        2^(9*m^2) ≤ 2^(2*m^3)

lemma union_bound {α : Type*} (A B : Set α) (t u : ℕ)
    (ha : (2*A.ncard)^27*t ≤ u) (hb : (2*B.ncard)^27*t ≤ u) :
    (A∪B).ncard^27*t ≤ u := by
  have hs := Set.ncard_union_le A B
  rcases le_total A.ncard B.ncard with h | h
  · exact (Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by omega : (A∪B).ncard ≤ 2*B.ncard) 27)).trans hb
  · exact (Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by omega : (A∪B).ncard ≤ 2*A.ncard) 27)).trans ha
end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.R1.H1
-- END Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.R1
