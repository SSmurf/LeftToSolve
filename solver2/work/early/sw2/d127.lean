import Mathlib
import FormalConjectures.ErdosProblems.«939»
import FormalConjectures.ErdosProblems.«940»
import FormalConjectures.ErdosProblems.«945»
import FormalConjectures.ErdosProblems.«946»
import FormalConjectures.ErdosProblems.«94»
import FormalConjectures.ErdosProblems.«950»
import FormalConjectures.ErdosProblems.«951»
import FormalConjectures.ErdosProblems.«955»
set_option maxHeartbeats 40000

-- BEGIN Erdos939.erdos_939.R1
section

/-!
The exponent-five example of Cambie handles the middle case. The
[discussion of Erdős Problem 939](https://www.erdosproblems.com/forum/thread/939)
gives a binomial construction for the range starting at six. The remaining
Diophantine question is the existence of a primitive triple at exponent four.
-/

namespace OMA.R_Erdos939_erdos_939_R1

/-- A positive primitive solution of the exponent-four equation. -/
def H1 : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧
    (4 : ℕ).Full a ∧ (4 : ℕ).Full b ∧ (4 : ℕ).Full (a + b)

/-- The large-exponent range addressed by the binomial construction. -/
def H2 : Prop :=
  ∀ r ≥ 6, (Erdos939.Erdos939Sums r).Nonempty

lemma four_iff_primitive_triple : (Erdos939.Erdos939Sums 4).Nonempty ↔ H1 := by
  constructor
  · rintro ⟨s, hcard, hcop, hsum, hterms⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ ({a, b} : Finset ℕ) := Finset.mem_insert_self _ _
    have hb : b ∈ ({a, b} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hab' : a ∉ ({b} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hab
    rw [Finset.sum_insert hab', Finset.sum_singleton] at hsum
    exact ⟨a, b, (hterms a ha).1, (hterms b hb).1, (Finset.Coprime_pair_iff _ _ _ rfl).mp hcop,
      (hterms a ha).2, (hterms b hb).2, hsum⟩
  · rintro ⟨a, b, ha, hb, hcop, hfa, hfb, hsum⟩
    have hab : a ≠ b := by
      intro heq
      subst b
      have hgcd : Nat.gcd a a = 1 := hcop
      rw [Nat.gcd_self] at hgcd
      subst a
      have htwo : 2 ∈ (2 : ℕ).primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two, dvd_rfl, by decide⟩
      have hdvd : (2 : ℕ)^4 ∣ 2 := hsum 2 htwo
      norm_num at hdvd
    have hab' : a ∉ ({b} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hab
    refine ⟨{a, b}, ?_, (Finset.Coprime_pair_iff _ _ _ rfl).mpr hcop, ?_, ?_⟩
    · simp only [Finset.card_insert_of_notMem hab', Finset.card_singleton]
    · simpa only [Finset.sum_insert hab', Finset.sum_singleton] using hsum
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | h
      · exact ⟨ha, hfa⟩
      · rw [Finset.mem_singleton.mp h]
        exact ⟨hb, hfb⟩

/-- Cambie's example, also recorded in the upstream proof of the existential variant. -/
lemma five_nonempty : (Erdos939.Erdos939Sums 5).Nonempty := by
  unfold Erdos939.Erdos939Sums
  simp [Set.Nonempty]
  use {2^8 * 3^10 * 5^7, 2^12 * 23^6, 11^5 * 13^5}
  simp
  constructor
  · unfold Finset.Coprime
    aesop
  · norm_num [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]
end OMA.R_Erdos939_erdos_939_R1
end
-- STEP Erdos939.erdos_939.R1.H2
example : OMA.R_Erdos939_erdos_939_R1.H2 := by
  unfold OMA.R_Erdos939_erdos_939_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos939.erdos_939.R1.H2
-- END Erdos939.erdos_939.R1

-- BEGIN Erdos94.erdos_94.variants.regular_ngon.R1
section

-- Reduction Erdos94.erdos_94.variants.regular_ngon.R1 of Erdős Problem 94 — regular ngon
-- Credit: @OrangeHeadz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write f(u) for the multiplicity of the distance u and S(P) for the sum of the f(u)^2.
-- The regular n-gon has S = n^2 (n-1) / 2 for odd n and S = n^3 / 2 - 3 n^2 / 4 for even n;
-- call this value B(n). The split isolates where the open difficulty lives:
--   H1  the regular n-gon reaches B(n) (an explicit computation, valid for every n);
--   H2  any n points in which no distance occurs more than n times have S at most B(n).
--       This is pure counting: the f(u) sum to n (n-1) / 2 and each is at most n, so for odd n
--       S <= n * (n (n-1) / 2), and for even n the sum of f (n - f) is at least n^2 / 4 because
--       g(f) = f (n - f) satisfies g(a) + g(b) >= g((a + b) mod n) and the f(u) sum to n / 2 mod n.
--       No convexity is needed; in particular every concyclic point set is covered;
--   H3  the remaining, genuinely open case: convex n-gons in which some distance occurs MORE
--       than n times (such polygons exist, e.g. the Edelsbrunner-Hajnal 2n - 7 construction).

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1

open Filter EuclideanGeometry Erdos94

-- The regular n-gon attains the value B(n).
def H1 : Prop :=
  ∀ n : ℕ,
    (if n % 2 = 1 then (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2
      else (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4) ≤
      ∑ u ∈ distanceSet (regularNGon n), (distanceMultiplicity (regularNGon n) u : ℝ) ^ 2

-- If no distance occurs more than n times, the bound B(n) holds (no convexity needed).
def H2 : Prop :=
  ∀ (n : ℕ) (P : Finset ℝ²), P.card = n →
    (∀ u ∈ distanceSet P, distanceMultiplicity P u ≤ n) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (if n % 2 = 1 then (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2
        else (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4)

-- The open core: convex n-gons in which some distance occurs more than n times.
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (if n % 2 = 1 then (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2
        else (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4)
end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1
end
-- STEP Erdos94.erdos_94.variants.regular_ngon.R1.H1
example : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1.H1 := by
  unfold OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos94.erdos_94.variants.regular_ngon.R1.H1
-- STEP Erdos94.erdos_94.variants.regular_ngon.R1.H2
example : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1.H2 := by
  unfold OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos94.erdos_94.variants.regular_ngon.R1.H2
-- END Erdos94.erdos_94.variants.regular_ngon.R1

-- BEGIN Erdos940.erdos_940.variants.three_powerful.R1
section

/-!
# Sums of three powerful numbers: reduction to the residue class `7` modulo `8`

Heath-Brown's theorem says that every large integer is a sum of at most three `2`-full numbers.
Legendre's three-square theorem (`H1`) settles every `n` that is not of the form
`4 ^ a * (8 * b + 7)`, since squares are `2`-full. This file shows that Legendre's theorem also
settles every multiple of `4`, so that only the integers `n ≡ 7 (mod 8)` remain (`H2`).

Let `n = 4 * m`.

* If `2 * m` is not of the form `4 ^ a * (8 * b + 7)`, write `2 * m = P ^ 2 + Q ^ 2 + R ^ 2`.
  The sum is even, so after reordering `R` is even and `P ≡ Q (mod 2)`. With `P = Q + 2 * y`
  and `R = 2 * z` this gives `m = (Q + y) ^ 2 + y ^ 2 + 2 * z ^ 2`, hence
  `n = (2 * (Q + y)) ^ 2 + (2 * y) ^ 2 + 8 * z ^ 2`, and `8 * z ^ 2` is `2`-full.
* If `2 * m = 4 ^ a * (8 * b + 7)`, then `n = 2 * 4 ^ a * (8 * b + 7)` has odd `2`-adic
  valuation, so `n` itself is not of the form `4 ^ c * (8 * d + 7)` and is a sum of three squares.

If `4 ∤ n` and `n` is not `7` modulo `8`, then `n` is not of the form `4 ^ a * (8 * b + 7)`.
-/

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R1

/-- Legendre's three-square theorem (the direction that produces a representation). -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2

/-- Heath-Brown's theorem restricted to the residue class `7` modulo `8`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, n % 8 = 7 →
    ∃ x y z : ℕ, Nat.Full 2 x ∧ Nat.Full 2 y ∧ Nat.Full 2 z ∧ n = x + y + z

lemma sq_full (x : ℕ) : Nat.Full 2 (x ^ 2) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow h.2.1) 2

lemma eight_sq_full (z : ℕ) : Nat.Full 2 (8 * z ^ 2) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  rcases h.1.dvd_mul.mp h.2.1 with hd | hd
  · have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8] at hd
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_two).1 (h.1.dvd_of_dvd_pow hd)
    rw [hp2]
    exact dvd_mul_of_dvd_left (by norm_num) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow hd) 2) _

lemma of_triple {n x y z : ℕ} (hx : Nat.Full 2 x) (hy : Nat.Full 2 y) (hz : Nat.Full 2 z)
    (h : n = x + y + z) :
    ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ s ∈ S, Nat.Full 2 s) ∧ n = S.sum := by
  refine ⟨x ::ₘ y ::ₘ z ::ₘ 0, ?_, ?_, ?_⟩
  · simp
  · intro s hs
    rcases Multiset.mem_cons.1 hs with h1 | hs
    · rw [h1]
      exact hx
    rcases Multiset.mem_cons.1 hs with h1 | hs
    · rw [h1]
      exact hy
    rcases Multiset.mem_cons.1 hs with h1 | hs
    · rw [h1]
      exact hz
    exact absurd hs (Multiset.notMem_zero s)
  · rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero, h]
    omega

/-- A number with odd `2`-adic valuation is not of the form `4 ^ c * v` with `v` odd. -/
lemma val_parity : ∀ (a c u v : ℕ), u % 2 = 1 → v % 2 = 1 → 2 * (4 ^ a * u) ≠ 4 ^ c * v := by
  intro a
  induction a with
  | zero =>
    intro c u v hu hv h
    rcases c with _ | c
    · simp only [pow_zero, one_mul] at h
      omega
    · simp only [pow_zero, one_mul] at h
      have h' : 2 * u = 4 * (4 ^ c * v) := by
        rw [h, pow_succ]
        ring
      omega
  | succ a ih =>
    intro c u v hu hv h
    rcases c with _ | c
    · simp only [pow_zero, one_mul] at h
      omega
    · apply ih c u v hu hv
      have h' : 4 * (2 * (4 ^ a * u)) = 4 * (4 ^ c * v) := by
        calc 4 * (2 * (4 ^ a * u)) = 2 * (4 ^ (a + 1) * u) := by
              rw [pow_succ]
              ring
          _ = 4 ^ (c + 1) * v := h
          _ = 4 * (4 ^ c * v) := by
              rw [pow_succ]
              ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h'

lemma sq_mod_two (t : ℕ) : t ^ 2 % 2 = t % 2 := by
  obtain ⟨k, hk | hk⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
  · rw [hk]
    have h : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    omega
  · rw [hk]
    have h : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    omega

/-- From a three-square representation of `2 * m` with `P ≡ Q (mod 2)` and `R` even. -/
lemma rep_of_parity (m P Q R : ℕ) (h : 2 * m = P ^ 2 + Q ^ 2 + R ^ 2) (hle : Q ≤ P)
    (hPQ : P % 2 = Q % 2) (hR : R % 2 = 0) :
    ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + 2 * z ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, P = Q + 2 * y := ⟨(P - Q) / 2, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, R = 2 * z := ⟨R / 2, by omega⟩
  refine ⟨Q + y, y, z, ?_⟩
  have h2 : 2 * m = 2 * ((Q + y) ^ 2 + y ^ 2 + 2 * z ^ 2) := by
    rw [h, hy, hz]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

lemma rep_of_parity' (m P Q R : ℕ) (h : 2 * m = P ^ 2 + Q ^ 2 + R ^ 2)
    (hPQ : P % 2 = Q % 2) (hR : R % 2 = 0) :
    ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + 2 * z ^ 2 := by
  rcases le_total Q P with hle | hle
  · exact rep_of_parity m P Q R h hle hPQ hR
  · refine rep_of_parity m Q P R ?_ hle hPQ.symm hR
    rw [h]
    ring

/-- Legendre's theorem gives representations by `x ^ 2 + y ^ 2 + 2 * z ^ 2`. -/
lemma rep_one_one_two (h1 : H1) (m : ℕ) (hm : ∀ a b : ℕ, 2 * m ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + 2 * z ^ 2 := by
  obtain ⟨A, B, C, hABC⟩ := h1 (2 * m) hm
  have hA := sq_mod_two A
  have hB := sq_mod_two B
  have hC := sq_mod_two C
  rcases Nat.mod_two_eq_zero_or_one C with hc | hc
  · exact rep_of_parity' m A B C hABC (by omega) hc
  · rcases Nat.mod_two_eq_zero_or_one B with hb | hb
    · refine rep_of_parity' m A C B ?_ (by omega) hb
      rw [hABC]
      ring
    · refine rep_of_parity' m B C A ?_ (by omega) (by omega)
      rw [hABC]
      ring
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R1
end
-- STEP Erdos940.erdos_940.variants.three_powerful.R1.H1
example : OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.H1 := by
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos940.erdos_940.variants.three_powerful.R1.H1
-- END Erdos940.erdos_940.variants.three_powerful.R1

-- BEGIN Erdos940.erdos_940.variants.three_powerful.R1.H2.R1
section

/-! Heath-Brown's fixed-coefficient form x²+y²+125z² is obtained from
representations of 5n by three squares with a coordinate divisible by 25.
We only need distribution in this congruence class when 25 does not
divide n. In the other case an ordinary representation of 5(n/25)
suffices because one coordinate vanishes modulo 5. The analytic
estimates are the three-square class number lower bound and the fixed
level theta-series bound of Blomer, Acta Arith. 114 (2004), Theorem 1. -/
namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R1
open Finset Filter Real
open scoped Classical

private lemma divide_pair {a b m:ℕ} (he:5*m=a^2+b^2) : ∃ u v:ℕ,m=u^2+v^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h4
  obtain ⟨pp,pd,m0⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨pp⟩
  have h5 : ¬p∣5 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp h
    omega
  have pm : p∈(5*m).primeFactors := Nat.mem_primeFactors.mpr ⟨pp,dvd_mul_of_dvd_right pd _,mul_ne_zero (by decide) m0⟩
  have ev := Nat.eq_sq_add_sq_iff.mp ⟨a,b,he⟩ p pm h4
  simpa [padicValNat.mul (by decide : (5:ℕ)≠0) m0,padicValNat.eq_zero_of_not_dvd h5] using ev

private lemma descend {a b t n:ℕ} (he:5*n=a^2+b^2+(5*t)^2) :
    ∃ u v:ℕ,n=u^2+v^2+5*t^2 := by
  have le : 5*t^2≤n := by nlinarith only [he,Nat.zero_le (a^2+b^2)]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨u,v,eq⟩ := divide_pair (a:=a) (b:=b) (m:=m) (by nlinarith only [hm,he])
  exact ⟨u,v,by omega⟩

private lemma ordinary {a b c n:ℕ} (he:5*n=a^2+b^2+c^2) :
    ∃ u v t:ℕ,n=u^2+v^2+5*t^2 := by
  have tab : ∀ x y z:ZMod 5,x^2+y^2+z^2=0 → x=0 ∨ y=0 ∨ z=0 := by decide +kernel
  have hz := congrArg (fun j:ℕ => (j:ZMod 5)) he
  push_cast at hz
  have hit := tab a b c (by simpa [show (5:ZMod 5)=0 by decide] using hz.symm)
  rcases hit with ha | hb | hc
  · obtain ⟨t,ta⟩ := (ZMod.natCast_eq_zero_iff ..).mp ha
    obtain ⟨u,v,e⟩ := descend (a:=b) (b:=c) (t:=t) (n:=n) (by rw [ta] at he; nlinarith only [he])
    exact ⟨u,v,t,e⟩
  · obtain ⟨t,tb⟩ := (ZMod.natCast_eq_zero_iff ..).mp hb
    obtain ⟨u,v,e⟩ := descend (a:=a) (b:=c) (t:=t) (n:=n) (by rw [tb] at he; nlinarith only [he])
    exact ⟨u,v,t,e⟩
  · obtain ⟨t,tc⟩ := (ZMod.natCast_eq_zero_iff ..).mp hc
    obtain ⟨u,v,e⟩ := descend (a:=a) (b:=b) (t:=t) (n:=n) (by rwa [←tc])
    exact ⟨u,v,t,e⟩

private lemma full125 (t:ℕ) : Nat.Full 2 (125*t^2) := by
  intro p hp
  obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp hp
  rcases pp.dvd_mul.mp div with h | h
  · change p ∣ 5^3 at h
    have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp (pp.dvd_of_dvd_pow h)
    subst p
    exact dvd_mul_of_dvd_left (by decide : 5^2∣125) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow h) 2) _

private lemma finish {u v t n:ℕ} (eq:n=u^2+v^2+125*t^2) :
    ∃ x y z:ℕ,Nat.Full 2 x ∧ Nat.Full 2 y ∧ Nat.Full 2 z ∧ n=x+y+z :=
  ⟨_,_,_,OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.sq_full u,
    OMA.R_Erdos940_erdos_940_variants_three_powerful_R1.sq_full v,full125 t,eq⟩

-- The three-square class number lower bound at 5n, including square factors.
def H1 : Prop :=
  let S := fun n:ℕ => ((range (5*n+1)) ×ˢ ((range (5*n+1)) ×ˢ (range (5*n+1)))).filter
    (fun v:ℕ×ℕ×ℕ => 5*n=v.1^2+v.2.1^2+v.2.2^2)
  ∀ᶠ n:ℕ in atTop,n%8=7 → (n:ℝ)^(49/100:ℝ)≤(S n).card

-- A fixed-level congruence class occupies positive mass on the sphere.
-- Its local density ratio is bounded below for v_5(n) at most one.
-- The spinor error n^(13/28+epsilon) is smaller than n^(47/100).
def H2 : Prop :=
  let S := fun n:ℕ => ((range (5*n+1)) ×ˢ ((range (5*n+1)) ×ˢ (range (5*n+1)))).filter
    (fun v:ℕ×ℕ×ℕ => 5*n=v.1^2+v.2.1^2+v.2.2^2)
  ∃ c C:ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop, n%8=7 → ¬25∣n →
    c*((S n).card:ℝ) ≤ (((S n).filter (fun v => 25∣v.2.2)).card:ℝ)+C*(n:ℝ)^(47/100:ℝ)
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R1
end
-- STEP Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1
example : OMA.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1
-- END Erdos940.erdos_940.variants.three_powerful.R1.H2.R1

-- ANC R Erdos940.erdos_940.variants.three_powerful.R2
section

/-! # Three powerful summands in a square class

Multiplication by a square preserves every representation. Consequently the bad
multipliers of a fixed squarefree kernel form a divisor-closed set. Such a set
is finite if it contains only finitely many primes and omits some power of each
of those primes. This separates the large squarefree kernels, prime multipliers,
and individual prime-power towers. All three conditions follow from the original
eventual assertion as well.
-/

-- Credit: @AlfredMelson
namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2
open Filter Finset

/-- The squarefree instances of the original assertion. -/
def H1 : Prop := ∀ᶠ s : ℕ in atTop, Squarefree s →
  ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ s = S.sum

/-- For each exceptional squarefree kernel, all sufficiently large prime multipliers repair it. -/
def H2 : Prop :=
  let R (x : ℕ) := ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x = S.sum
  ∀ s : ℕ, Squarefree s → ¬ R s → ∀ᶠ p : ℕ in atTop, p.Prime → R (s*p^2)

/-- Each exceptional prime multiplier is repaired somewhere along its own tower. -/
def H3 : Prop :=
  let R (x : ℕ) := ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x = S.sum
  ∀ s p : ℕ, Squarefree s → p.Prime → ¬ R (s*p^2) → ∃ e : ℕ, R (s*(p^e)^2)

lemma kernel_decomposition (n : ℕ) (hn : 0 < n) : ∃ s m : ℕ, Squarefree s ∧ n = s*m^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · exact ⟨n,1,hs,by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p,hp,a,ha⟩ := hs
      have ha0 : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha; omega
      have hlt : a < n := by
        rw [ha]
        exact lt_mul_of_one_lt_left ha0 (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
      obtain ⟨s,m,hs,hm⟩ := ih a hlt ha0
      exact ⟨s,p*m,hs,by rw [ha,hm]; ring⟩

lemma full_mul_square {n : ℕ} (h : Nat.Full 2 n) (m : ℕ) : Nat.Full 2 (n*m^2) := by
  intro p hp
  obtain ⟨pp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  rcases pp.dvd_mul.mp hd with hd|hd
  · exact dvd_mul_of_dvd_left (h p (Nat.mem_primeFactors.mpr ⟨pp,hd,left_ne_zero_of_mul hn⟩)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow hd) 2) _

lemma scale_rep (x m : ℕ) (h : ∃ S : Multiset ℕ, S.card ≤ 3 ∧
    (∀ t ∈ S, Nat.Full 2 t) ∧ x = S.sum) :
    ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x*m^2 = S.sum := by
  obtain ⟨S,hS,hf,rfl⟩ := h
  refine ⟨S.map (· * m^2),by simpa using hS,?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp ht
    exact full_mul_square (hf a ha) m
  · simpa using (Multiset.sum_map_mul_right (s := S) (f := id) (a := m^2)).symm

/-- A divisor-closed exceptional set with bounded primes and bounded exponents is bounded. -/
lemma eventual_of_prime_tests (P : ℕ → Prop) (up : ∀ a b, a ∣ b → P a → P b)
    (primes : ∀ᶠ p : ℕ in atTop, p.Prime → P p)
    (towers : ∀ p : ℕ, p.Prime → ∃ e : ℕ, P (p^e)) : ∀ᶠ m : ℕ in atTop, P m := by
  classical
  obtain ⟨B,hB⟩ := eventually_atTop.mp primes
  let S := (range B).filter Nat.Prime
  have exp : ∀ p ∈ S, ∃ e : ℕ, P (p^e) := fun p hp => towers p (mem_filter.mp hp).2
  choose e he using exp
  let f (p : ℕ) := if hp : p ∈ S then e p hp else 0
  let limit := ∏ p ∈ S, p^(f p)
  filter_upwards [eventually_gt_atTop limit] with m hm
  by_contra hbad
  have hm0 : m ≠ 0 := by omega
  have sub : m.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by
      by_contra! h
      exact hbad (up _ _ hd (hB p h pp))),pp⟩
  have powbound (p) (hp : p ∈ m.primeFactors) : m.factorization p ≤ f p := by
    by_contra! h
    have hit : P (p^(f p)) := by simpa [f,sub hp] using he p (sub hp)
    exact hbad (up _ _ ((pow_dvd_pow p h.le).trans (Nat.ordProj_dvd m p)) hit)
  have hd : m ∣ limit := by
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization hm0
      _ ∣ ∏ p ∈ m.primeFactors, p ^ f p := Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => pow_dvd_pow p (powbound p hp))
      _ ∣ limit := Finset.prod_dvd_prod_of_subset _ _ _ sub
  have hpos : 0 < limit := Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  exact (not_le_of_gt hm) (Nat.le_of_dvd hpos hd)
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2
end

-- BEGIN Erdos940.erdos_940.variants.three_powerful.R2.H3.R1
section

-- Reduction Erdos940.erdos_940.variants.three_powerful.R2.H3.R1 of step Erdos940.erdos_940.variants.three_powerful.R2.H3
-- Credit: @kfrancis
--
-- Squares and numbers q^3 * x^2 are 2-full. If s * p^2 is not a sum of three squares then, by
-- Legendre's three-square theorem (H1), it is 4^a * (8b+7); squarefreeness of s forces s = 7 mod 8.
-- For p = 2 the number 8s is a sum of three squares, and for odd p with p not 1 mod 8 the number
-- s * p^3 is; multiplying by p^3 gives three 2-full summands of s * (p^3)^2.
-- Only the tower of a prime p = 1 mod 8 over a kernel s = 7 mod 8 is left (H2): there every
-- s * p^k is 7 mod 8, so no sum of squares and multiples of 8 can reach it.

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1

/-- Legendre's three-square theorem, the existence direction. -/
def H1 : Prop := ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2

/-- The residual tower: a prime `p ≡ 1 (mod 8)` over a squarefree kernel `s ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  let R (x : ℕ) := ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x = S.sum
  ∀ s p : ℕ, Squarefree s → p.Prime → s % 8 = 7 → p % 8 = 1 → ¬ R (s*p^2) →
    ∃ e : ℕ, R (s*(p^e)^2)

lemma full_cube_sq (q x : ℕ) : Nat.Full 2 (q ^ 3 * x ^ 2) := by
  intro r hr
  obtain ⟨hrp, hd, _⟩ := Nat.mem_primeFactors.mp hr
  rcases hrp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left
      ((pow_dvd_pow_of_dvd (hrp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow q (by norm_num))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hrp.dvd_of_dvd_pow h) 2) _

lemma rep3 (c n x y z : ℕ) (h : n = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ c ^ 3 * n = S.sum := by
  refine ⟨c ^ 3 * x ^ 2 ::ₘ c ^ 3 * y ^ 2 ::ₘ c ^ 3 * z ^ 2 ::ₘ 0, by simp, ?_, ?_⟩
  · intro t ht
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact full_cube_sq _ _
  · subst h
    simp only [Multiset.sum_cons, Multiset.sum_zero]
    ring
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1
end
-- STEP Erdos940.erdos_940.variants.three_powerful.R2.H3.R1.H1
example : OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos940.erdos_940.variants.three_powerful.R2.H3.R1.H1
-- END Erdos940.erdos_940.variants.three_powerful.R2.H3.R1

-- BEGIN Erdos945.erdos_945.R1
section
/-
Copyright 2026 Jonathan Kleid.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! A squarefree-gap criterion for the maximal run of distinct divisor counts.
The lemmas about the maximal run are adapted from Jonathan Kleid,
jkleid/erdos945-equivalence@a8ec707e749946646455ecd749afd45169098840,
Apache-2.0. The squarefree block argument follows the observation proposed in
the pinned formal-conjectures statement. -/
-- Credit: @marcusbuffett

open Filter Real

namespace Erdos945

/- ### Groundwork on F -/

/-- The witness set defining F x. -/
private def runSet (x : ℝ) : Set ℕ := {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

lemma F_def' (x : ℝ) : F x = sSup (runSet x) := rfl

lemma runSet_bddAbove (x : ℝ) : BddAbove (runSet x) := by
  refine ⟨⌊x⌋.toNat, fun k hk => ?_⟩
  obtain ⟨n, hnk, -⟩ := hk
  have h1 : (k : ℝ) ≤ x :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) hnk
  have h2 : (k : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have h3 := Int.toNat_le_toNat h2
  simpa using h3

lemma zero_mem_runSet {x : ℝ} (hx : 0 ≤ x) : 0 ∈ runSet x :=
  ⟨0, by simpa using hx, by simp⟩

lemma F_mem_runSet {x : ℝ} (hx : 0 ≤ x) : F x ∈ runSet x :=
  Nat.sSup_mem ⟨0, zero_mem_runSet hx⟩ (runSet_bddAbove x)

end Erdos945

namespace OMA.R_Erdos945_erdos_945_R1
open Erdos945 Filter Real

/-- A uniform polylogarithmic bound on the gaps between squarefree integers,
on the dyadic scale n ≤ 2^m. -/
def H1 : Prop := ∃ A D : ℕ, ∀ m n : ℕ, n ≤ 2^m →
  ∃ q : ℕ, n < q ∧ q ≤ n + D*(m+1)^A ∧ Squarefree q

/-- The exact divisor count of a squarefree integer. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → τ n = 2^n.primeFactors.card

private theorem length_le (spec : ∀ n : ℕ, Squarefree n → τ n = 2^n.primeFactors.card) {m n k L : ℕ} (hmax : n+k ≤ 2^m)
    (hrun : (Set.Ioc n (n+k)).InjOn τ)
    (hits : ∀ a : ℕ, a ≤ 2^m → ∃ b : ℕ, a < b ∧ b ≤ a+L ∧ Squarefree b) :
    k ≤ (m+2)*L := by
  classical
  by_contra! hlong
  have hstart (j : Fin (m+2)) : n+j.val*L ≤ 2^m := by
    have hb := Nat.mul_le_mul_right L j.isLt.le
    omega
  choose q hqlo hqhi hsq using fun j : Fin (m+2) => hits _ (hstart j)
  have hmem (j : Fin (m+2)) : q j ∈ Set.Ioc n (n+k) := by
    have hh := hqhi j
    have hlo := hqlo j
    have hb' := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hb'
    exact ⟨by omega, by omega⟩
  have hmono : StrictMono q := by
    intro i j hij
    have hb := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (show i.val < j.val from hij))
    rw [Nat.succ_mul] at hb
    have h₁ := hqhi i
    have h₂ := hqlo j
    omega
  have hexp (j : Fin (m+2)) : (q j).primeFactors.card ≤ m := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).1
    rw [←spec _ (hsq j)]
    exact (Nat.card_divisors_le_self _).trans ((hmem j).2.trans hmax)
  let f (j : Fin (m+2)) : Fin (m+1) := ⟨(q j).primeFactors.card, Nat.lt_succ_of_le (hexp j)⟩
  have hf : Function.Injective f := by
    intro i j he
    apply hmono.injective
    apply hrun (hmem i) (hmem j)
    rw [spec _ (hsq i), spec _ (hsq j)]
    exact congrArg (fun t : ℕ => 2^t) (congrArg Fin.val he)
  have hn := Fintype.card_le_of_injective f hf
  simp at hn
end OMA.R_Erdos945_erdos_945_R1
end
-- STEP Erdos945.erdos_945.R1.H2
example : OMA.R_Erdos945_erdos_945_R1.H2 := by
  unfold OMA.R_Erdos945_erdos_945_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos945.erdos_945.R1.H2
-- END Erdos945.erdos_945.R1

-- BEGIN Erdos945.erdos_945.variants.constant.R1
section

-- Reduction Erdos945.erdos_945.variants.constant.R1 of Erdős Problem 945, interval form
-- Source: https://www.erdosproblems.com/945 (the squarefree-gap observation recorded there)
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Repeated divisor counts in short intervals from squarefree gaps

The interval form of Erdős Problem 945 asks for a constant `C` such that, for all large `x`,
the interval `[x, x + (log x)^C]` contains two integers with the same number of divisors.

* `H1` (open core): gaps between squarefree integers are polylogarithmic, uniformly on the dyadic
  scale `n ≤ 2^m`. This is the only non-elementary input. It is word for word `H1` of
  `Erdos945.erdos_945.R1` (by @marcusbuffett), so one proof closes both trees. It follows from
  Cramér's conjecture, since primes are squarefree.
* `H2` (elementary): a squarefree `n` has `2^ω(n)` divisors. It is word for word `H2` of
  `Erdos945.erdos_945.R1`.

`main` is a pigeonhole argument. Take `2x ≤ 2^m` and `L = D (m + 1)^A`. By `H1` the block
`(⌈x⌉, ⌈x⌉ + (m + 2) L]` contains `m + 2` squarefree integers, one in each sub-block of length
`L`. Each is at most `2^m`, so by `H2` each has `ω ≤ m`. Two of them share `ω`, hence share the
divisor count. The block has length at most `(log x)^(2A + 3)`, so `C = 2A + 4` works.
-/

namespace OMA.R_Erdos945_erdos_945_variants_constant_R1

open Erdos945 Filter Real

/-- A uniform polylogarithmic bound on the gaps between squarefree integers,
on the dyadic scale n ≤ 2^m. -/
def H1 : Prop := ∃ A D : ℕ, ∀ m n : ℕ, n ≤ 2^m →
  ∃ q : ℕ, n < q ∧ q ≤ n + D*(m+1)^A ∧ Squarefree q

/-- The exact divisor count of a squarefree integer. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → τ n = 2^n.primeFactors.card

/-- Pigeonhole: a block of `m + 2` sub-blocks below `2^m`, each containing a squarefree integer,
contains two integers with the same divisor count. -/
lemma exists_pair (spec : H2) {m n L : ℕ} (hmax : n + (m + 2) * L ≤ 2 ^ m)
    (hits : ∀ a : ℕ, a ≤ 2 ^ m → ∃ b : ℕ, a < b ∧ b ≤ a + L ∧ Squarefree b) :
    ∃ a b : ℕ, a ≠ b ∧ (n < a ∧ a ≤ n + (m + 2) * L) ∧ (n < b ∧ b ≤ n + (m + 2) * L) ∧
      τ a = τ b := by
  have hstart (j : Fin (m + 2)) : n + j.val * L ≤ 2 ^ m := by
    have hb := Nat.mul_le_mul_right L j.isLt.le
    omega
  choose q hqlo hqhi hsq using fun j : Fin (m + 2) => hits _ (hstart j)
  have hmem (j : Fin (m + 2)) : n < q j ∧ q j ≤ n + (m + 2) * L := by
    have hh := hqhi j
    have hlo := hqlo j
    have hb' := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hb'
    exact ⟨by omega, by omega⟩
  have hmono : StrictMono q := by
    intro i j hij
    have hb := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (show i.val < j.val from hij))
    rw [Nat.succ_mul] at hb
    have h₁ := hqhi i
    have h₂ := hqlo j
    omega
  have hexp (j : Fin (m + 2)) : (q j).primeFactors.card ≤ m := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).1
    rw [← spec _ (hsq j)]
    exact (Nat.card_divisors_le_self _).trans ((hmem j).2.trans hmax)
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (m + 2) => (⟨(q j).primeFactors.card, Nat.lt_succ_of_le (hexp j)⟩ : Fin (m + 1)))
    (by simp)
  refine ⟨q i, q j, hmono.injective.ne hij, hmem i, hmem j, ?_⟩
  rw [spec _ (hsq i), spec _ (hsq j)]
  exact congrArg (fun t : ℕ => 2 ^ t) (congrArg Fin.val he)
end OMA.R_Erdos945_erdos_945_variants_constant_R1
end
-- STEP Erdos945.erdos_945.variants.constant.R1.H2
example : OMA.R_Erdos945_erdos_945_variants_constant_R1.H2 := by
  unfold OMA.R_Erdos945_erdos_945_variants_constant_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos945.erdos_945.variants.constant.R1.H2
-- END Erdos945.erdos_945.variants.constant.R1

-- BEGIN Erdos946.erdos_946.variants.hildebrand_lower_bound.R1
section

/-! Quantitative counting of Hildebrand's seven translates for the divisor problem. -/

namespace OMA.R_Erdos946_erdos_946_variants_hildebrand_lower_bound_R1
open Filter Finset Real Erdos946 ArithmeticFunction

def H1 : Prop := ∀ c : Fin 7 → ℕ, (∀ i, 0 < c i) → (∑ i, c i) ≤ 27 →
  ∃ i j, i < j ∧ c i=c j

lemma seven_collision : H1 := by
  intro c pos small
  by_contra fail
  have inj : Function.Injective c := by
    intro i j eqn
    rcases lt_trichotomy i j with h|h|h
    · exact (fail ⟨i,j,h,eqn⟩).elim
    · exact h
    · exact (fail ⟨j,i,h,eqn.symm⟩).elim
  let S := univ.image c
  have card : S.card=7 := by simp [S,card_image_of_injective _ inj]
  let f := S.orderEmbOfFin card
  have base (i : Fin 7) : 0 < f i := by
    have hm := S.orderEmbOfFin_mem card i
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact hj ▸ pos j
  have bound (j : ℕ) (hj : j < 7) : j+1 ≤ f ⟨j,hj⟩ := by
    induction j with
    | zero => exact base _
    | succ j ih =>
      have hlt : f ⟨j,by omega⟩ < f ⟨j+1,hj⟩ := f.strictMono (by exact Nat.lt_succ_self j)
      have hh := ih (by omega)
      omega
  have total : (∑ i, f i) = ∑ i, c i := by
    calc
      (∑ i, f i) = ∑ a ∈ S, a := by
        rw [← S.image_orderEmbOfFin_univ card, sum_image]
        exact f.injective.injOn
      _ = _ := sum_image inj.injOn
  have hh := sum_le_sum (s:=(univ : Finset (Fin 7))) (fun i (_:i∈univ) => bound i.val i.isLt)
  have ex : (∑ i : Fin 7, ((i:ℕ)+1))=28 := by decide +kernel
  rw [ex,total] at hh
  omega

lemma tau_squarefree {q : ℕ} (hq : Squarefree q) : sigma 0 q=2^q.primeFactors.card := by
  have ne := hq.ne_zero
  rw [sigma_zero_apply,Nat.card_divisors ne]
  calc
    _ = ∏ _p ∈ q.primeFactors,(2:ℕ) := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hq (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by simp

/-- The reciprocal-mass and rough-value estimates in Hildebrand §4, for disjoint
families of translates, with the divisor multipliers after normalization. -/
def H2 : Prop := ∃ (a : Fin 7 → ℕ) (K D : ℝ), StrictMono a ∧ 0 < K ∧ 0 < D ∧
    ∀ᶠ x : ℝ in atTop, ∃ (M : Finset (Fin 7 → ℕ)) (T : (Fin 7 → ℕ) → Finset ℕ),
    (log x)^7/(log (log x))^3 ≤ K * ∑ m ∈ M, (1:ℝ)/(∏ i, (m i:ℝ)) ∧
    (∀ m ∈ M, x/(log x)^7*((1:ℝ)/(∏ i, (m i:ℝ))) ≤ D*(T m).card) ∧
    (M : Set (Fin 7 → ℕ)).PairwiseDisjoint T ∧
    ∀ m ∈ M, ∀ t ∈ T m, (∀ i, t+a i ≤ ⌊x⌋₊) ∧ ∃ q : Fin 7 → ℕ,
      (∀ i, Squarefree (q i) ∧ 0 < (q i).primeFactors.card) ∧
      (∑ i, (q i).primeFactors.card) ≤ 27 ∧
      ∀ i j, i < j → let d := a j-a i
        d ∣ t+a i ∧ ∃ w : ℕ,
          sigma 0 ((t+a i)/d)=w*sigma 0 (q i) ∧ sigma 0 ((t+a j)/d)=w*sigma 0 (q j)

lemma reconstruct {a : Fin 7 → ℕ} (asort : StrictMono a) {t N : ℕ}
    (bounds : ∀ i, t+a i ≤ N) {q : Fin 7 → ℕ} (sf : ∀ i, Squarefree (q i))
    {i j : Fin 7} (ij : i < j) (counts : (q i).primeFactors.card=(q j).primeFactors.card)
    (h : (a j-a i) ∣ t+a i ∧ ∃ w : ℕ,
      sigma 0 ((t+a i)/(a j-a i))=w*sigma 0 (q i) ∧
      sigma 0 ((t+a j)/(a j-a i))=w*sigma 0 (q j)) :
    ∃ n : ℕ, n ≤ N ∧ sigma 0 n = sigma 0 (n+1) ∧ t+a i=(a j-a i)*n := by
  let d := a j-a i
  have hd : 0 < d := Nat.sub_pos_of_lt (asort ij)
  let n := (t+a i)/d
  obtain ⟨dv,w,eqi,eqj⟩ := h
  have ax : t+a i=d*n := (Nat.mul_div_cancel' dv).symm
  have bx : (t+a j)/d=n+1 := by
    have : t+a j=(t+a i)+d := by dsimp [d]; omega
    rw [this,Nat.add_div_right _ hd]
  change sigma 0 n=w*sigma 0 (q i) at eqi
  change sigma 0 ((t+a j)/d)=w*sigma 0 (q j) at eqj
  rw [bx,tau_squarefree (sf j),←counts,←tau_squarefree (sf i)] at eqj
  exact ⟨n,(Nat.div_le_self _ _).trans (bounds i),eqi.trans eqj.symm,ax⟩
end OMA.R_Erdos946_erdos_946_variants_hildebrand_lower_bound_R1
end
-- STEP Erdos946.erdos_946.variants.hildebrand_lower_bound.R1.H1
example : OMA.R_Erdos946_erdos_946_variants_hildebrand_lower_bound_R1.H1 := by
  unfold OMA.R_Erdos946_erdos_946_variants_hildebrand_lower_bound_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos946.erdos_946.variants.hildebrand_lower_bound.R1.H1
-- END Erdos946.erdos_946.variants.hildebrand_lower_bound.R1

-- BEGIN Erdos950.erdos_950.variants.weaker_pi.R1
section

/-!
# The weaker conjecture on π follows from f(n) = o(log log n)

Suppose that x violates the conjecture for ε: every y < x has π(x) ≥ π(y) + ε π(x - y). Then each
window (x - k, x] with 1 ≤ k ≤ x holds at least ε π(k) primes. Partial summation against the
decreasing weights 1 / j turns this into f(x + 1) ≥ ε ∑_{p ≤ x} 1 / p. By Mertens the right side
is at least ε (log log x - C), which contradicts f(x + 1) ≤ (ε / 2) log log (x + 1) for large x.

H1 is part (iii) of Erdős Problem 950 (open). H2 is the lower half of the second theorem of
Mertens (1874), a known elementary estimate that Mathlib does not have.

Source: Erdős, Problems and results on combinatorial number theory III, Number theory day
(Proc. Conf., Rockefeller Univ., New York, 1976), 43-72, and erdosproblems.com/950.
-/
-- Reduction Erdos950.erdos_950.variants.weaker_pi.R1 of Erdős Problem 950
-- Credit: @LordMike

open Filter Finset
open scoped Asymptotics Nat.Prime

namespace OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1

/-- Part (iii) of Erdős Problem 950: f(n) = o(log log n). -/
def H1 : Prop := Erdos950.f =o[atTop] (fun n : ℕ ↦ Real.log (Real.log n))

/-- Mertens: the sum of 1 / p over the primes p ≤ x is at least log log x - C. -/
def H2 : Prop := ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
    Real.log (Real.log x) - C ≤ ∑ p ∈ (range (x + 1)).filter Nat.Prime, (1 : ℝ) / p

/-- Partial summation: nonnegative partial sums stay nonnegative under the weights 1 / j. -/
lemma abel (d : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (h : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ ∑ j ∈ Icc 1 k, d j) :
    (∑ j ∈ Icc 1 N, d j) / N ≤ ∑ j ∈ Icc 1 N, d j / j := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have ih' := ih hn (fun k hk hkn ↦ h k hk (by omega))
      have hD := h n hn (by omega)
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
      have h1 : (∑ j ∈ Icc 1 n, d j) / ((n : ℝ) + 1) ≤ (∑ j ∈ Icc 1 n, d j) / n :=
        div_le_div_of_nonneg_left hD hn' (by linarith)
      push_cast
      rw [add_div]
      linarith

lemma pi_succ (m : ℕ) : π (m + 1) = π m + if (m + 1).Prime then 1 else 0 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  rfl

lemma sum_prime_ind (k : ℕ) :
    (∑ j ∈ Icc 1 k, (if j.Prime then (1 : ℝ) else 0)) = π k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, pi_succ]
    push_cast
    rfl

lemma sum_window (x k : ℕ) (hk : k ≤ x) :
    (∑ j ∈ Icc 1 k, (if (x + 1 - j).Prime then (1 : ℝ) else 0)) = (π x : ℝ) - π (x - k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih (by omega)]
    have h := pi_succ (x - (n + 1))
    rw [show x - (n + 1) + 1 = x - n by omega] at h
    rw [show x + 1 - (n + 1) = x - n by omega, h]
    push_cast
    ring

lemma f_succ (x : ℕ) :
    Erdos950.f (x + 1) = ∑ j ∈ Icc 1 x, (if (x + 1 - j).Prime then (1 : ℝ) else 0) / j := by
  unfold Erdos950.f
  have hite : ∀ j ∈ Icc 1 x, (if (x + 1 - j).Prime then (1 : ℝ) else 0) / j =
      if (x + 1 - j).Prime then (1 : ℝ) / j else 0 := by
    intro j _
    split_ifs <;> simp
  rw [sum_congr rfl hite, ← sum_filter]
  refine sum_nbij' (fun p ↦ x + 1 - p) (fun j ↦ x + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
    have h2 := hp.2.nat_prime.two_le
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show x + 1 - (x + 1 - p) = p by omega]
    exact hp.2.nat_prime
  · intro j hj
    simp only [mem_filter, mem_range, mem_Icc] at hj ⊢
    exact ⟨by omega, hj.2.prime⟩
  · intro p hp
    simp only [mem_filter, mem_range] at hp
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    omega
  · intro p hp
    simp only [mem_filter, mem_range] at hp
    rw [Nat.cast_sub (by omega)]

lemma sum_inv_primes (x : ℕ) :
    (∑ j ∈ Icc 1 x, (if j.Prime then (1 : ℝ) else 0) / j) =
      ∑ p ∈ (range (x + 1)).filter Nat.Prime, (1 : ℝ) / p := by
  have hite : ∀ j ∈ Icc 1 x, (if j.Prime then (1 : ℝ) else 0) / j =
      if j.Prime then (1 : ℝ) / j else 0 := by
    intro j _
    split_ifs <;> simp
  rw [sum_congr rfl hite, ← sum_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

/-- A violation at x forces f(x + 1) to dominate the sum of the prime reciprocals up to x. -/
lemma key (ε : ℝ) (x : ℕ) (hx : 1 ≤ x)
    (h : ∀ y < x, (π y : ℝ) + ε * (π (x - y) : ℝ) ≤ (π x : ℝ)) :
    ε * ∑ p ∈ (range (x + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ Erdos950.f (x + 1) := by
  have hD : ∀ k, 1 ≤ k → k ≤ x → 0 ≤ ∑ j ∈ Icc 1 k,
      ((if (x + 1 - j).Prime then (1 : ℝ) else 0) - ε * (if j.Prime then (1 : ℝ) else 0)) := by
    intro k hk1 hkx
    rw [sum_sub_distrib, ← mul_sum, sum_window x k hkx, sum_prime_ind]
    have := h (x - k) (by omega)
    rw [show x - (x - k) = k by omega] at this
    linarith
  have h1 := abel _ x hx hD
  have h0 := div_nonneg (hD x hx le_rfl) (Nat.cast_nonneg (α := ℝ) x)
  have h2 : ∑ j ∈ Icc 1 x,
      ((if (x + 1 - j).Prime then (1 : ℝ) else 0) - ε * (if j.Prime then (1 : ℝ) else 0)) / j =
      Erdos950.f (x + 1) - ε * ∑ p ∈ (range (x + 1)).filter Nat.Prime, (1 : ℝ) / p := by
    rw [f_succ, ← sum_inv_primes, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  linarith
end OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1
end
-- STEP Erdos950.erdos_950.variants.weaker_pi.R1.H2
example : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1.H2 := by
  unfold OMA.R_Erdos950_erdos_950_variants_weaker_pi_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos950.erdos_950.variants.weaker_pi.R1.H2
-- END Erdos950.erdos_950.variants.weaker_pi.R1

-- BEGIN Erdos951.erdos_951.R1
section

open Filter
open scoped Nat.Prime

-- Reduction of Erdős Problem 951: the Beurling-prime counting bound.
--
-- H1 is the upstream-proved transfer lemma `erdos_951.variants.isBeurlingPrimes`:
-- the target's hypotheses (1 < a 0, StrictMono a, Erdos951Prop a) are exactly
-- the assumptions of that lemma, and its conclusion is `IsBeurlingPrimes a`.
-- H2 isolates the genuinely open core: for a Beurling prime sequence, the
-- counting function #{a i <= x} is eventually bounded by the ordinary prime
-- counting function pi(floor x).  main composes the proved transfer with H2.
-- Neither H is a conjunct of the target and neither is stronger than it.

namespace OMA.R_Erdos951_erdos_951_R1

def H1 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a → IsBeurlingPrimes a

def H2 : Prop :=
  ∀ a : ℕ → ℝ, IsBeurlingPrimes a →
    ∀ᶠ x : ℝ in Filter.atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊
end OMA.R_Erdos951_erdos_951_R1
end
-- STEP Erdos951.erdos_951.R1.H1
example : OMA.R_Erdos951_erdos_951_R1.H1 := by
  unfold OMA.R_Erdos951_erdos_951_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos951.erdos_951.R1.H1
-- END Erdos951.erdos_951.R1

-- ANC R Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1
section

/-! Reduction of the Pollack--Pomerance--Thompson density statement to the uniform theorem of
their paper (Divisor-sum fibers, Mathematika 64 (2018)) and an elementary bound for the
sum-of-divisors function. Every n below x has s(n) below x (1 + log x), so only the part of A
below that bound matters, and that part has at most x ^ (1/2 + o(1)) elements. -/

namespace OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1

open Filter Topology

/-- Pollack, Pomerance and Thompson, uniformly in the set: if eps tends to 0 then the number of
n up to x whose sum of proper divisors lies in a set of at most x ^ (1/2 + eps x) positive
integers is o(x), uniformly over such sets. -/
def H1 : Prop :=
  ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ x : ℕ in atTop, ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) →
      (A.card : ℝ) ≤ (x : ℝ) ^ ((1 / 2 : ℝ) + ε x) →
      (((Finset.Icc 1 x).filter (fun n => Erdos955.s n ∈ A)).card : ℝ) ≤ δ * x

/-- The elementary bound sigma(n) <= n (1 + log n), from sigma(n) / n = sum of 1 / d over the
divisors d of n. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (ArithmeticFunction.sigma 1 n : ℝ) ≤ n * (1 + Real.log n)

lemma s_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Erdos955.s n := by
  have h1 : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h2 : ∑ d ∈ ({1, n} : Finset ℕ), d = 1 + n := Finset.sum_pair (by omega)
  have h3 : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset h1
  have h4 : ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
    simp [ArithmeticFunction.sigma_one_apply]
  unfold Erdos955.s
  omega

lemma tendsto_log_ratio :
    Tendsto (fun b : ℕ => Real.log ((b : ℝ) * (2 + Real.log b)) / Real.log b) atTop (𝓝 1) := by
  have hL : Tendsto (fun b : ℕ => 2 + Real.log (b : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun b : ℕ => Real.log (2 + Real.log (b : ℝ)) / Real.log b) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hL
    refine h.congr (fun b => ?_)
    simp only [Function.comp_apply, pow_one]
    congr 1
    ring
  have h1 : Tendsto (fun b : ℕ => 1 + Real.log (2 + Real.log (b : ℝ)) / Real.log b) atTop
      (𝓝 1) := by
    simpa using h0.const_add 1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with b hb
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  rw [Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), add_div,
    div_self hlog.ne']
end OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1
end

-- BEGIN Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1
section

/-! Pollack, Pomerance and Thompson, Divisor-sum fibers (2018), section 2,
arXiv:1706.03120. Split Theorem 1.2 at the four exceptional classes in its proof.
Outside those classes a fixed positive value has few preimages. Summation over the
target set and the two exceptional-set estimates give the uniform conclusion. -/

namespace OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1
open Filter Topology Finset
open scoped Classical

/-- The near-square-root divisor window in condition (b) of Theorem 1.2. -/
def H1 : Prop :=
  ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℕ in atTop,
    let η := max (ε x) (1 / Real.log (Real.log x))
    let window := fun n : ℕ => ∃ d ∈ n.divisors,
      (x : ℝ) ^ ((1 / 2 : ℝ) - 10 * η) < d ∧ (d : ℝ) < (x : ℝ) ^ ((1 / 2 : ℝ) + 10 * η)
    (((Icc 1 x).filter window).card : ℝ) ≤ δ * x

/-- The small-prime, squarefull-divisor, and small-integer exceptions (a), (c), (d). -/
def H2 : Prop :=
  ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℕ in atTop,
    let η := max (ε x) (1 / Real.log (Real.log x))
    let other := fun n : ℕ => (¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℝ) ≤ Real.log x) ∨
      (∃ q ∈ n.divisors, (x : ℝ) ^ (2 * η) < q ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ^ 2 ∣ q) ∨ n ^ 2 ≤ x
    (((Icc 1 x).filter other).card : ℝ) ≤ δ * x

/-- A uniform bound on one positive fiber after deleting the four exceptional classes.
K bounds each individual fiber, including when the value is larger than x. -/
def H3 : Prop :=
  ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℕ in atTop,
    let η := max (ε x) (1 / Real.log (Real.log x))
    let window := fun n : ℕ => ∃ d ∈ n.divisors,
      (x : ℝ) ^ ((1 / 2 : ℝ) - 10 * η) < d ∧ (d : ℝ) < (x : ℝ) ^ ((1 / 2 : ℝ) + 10 * η)
    let other := fun n : ℕ => (¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℝ) ≤ Real.log x) ∨
      (∃ q ∈ n.divisors, (x : ℝ) ^ (2 * η) < q ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ^ 2 ∣ q) ∨ n ^ 2 ≤ x
    let good := (Icc 1 x).filter (fun n => ¬ window n ∧ ¬ other n)
    ∃ K : ℕ, (x : ℝ) ^ ((1 / 2 : ℝ) + ε x) * K ≤ δ * x ∧
      ∀ a : ℕ, 0 < a → (good.filter (fun n => Erdos955.s n = a)).card ≤ K

lemma finite_fiber_split (S A : Finset ℕ) (s : ℕ → ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (K : ℕ)
    (fiber : ∀ a ∈ A, ((S.filter (fun n => ¬ P n ∧ ¬ Q n)).filter
      (fun n => s n = a)).card ≤ K) :
    (S.filter (fun n => s n ∈ A)).card ≤
      (S.filter P).card + (S.filter Q).card + A.card * K := by
  let G := S.filter (fun n => ¬ P n ∧ ¬ Q n)
  have sub : S.filter (fun n => s n ∈ A) ⊆
      (S.filter P ∪ S.filter Q) ∪ G.filter (fun n => s n ∈ A) := by
    intro n hn
    obtain ⟨hnS, hnA⟩ := mem_filter.mp hn
    by_cases hp : P n
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnS, hp⟩))
    by_cases hq : Q n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hnS, hq⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hnS,hp,hq⟩,hnA⟩)
  have good : (G.filter (fun n => s n ∈ A)).card ≤ A.card * K := by
    rw [← sum_card_fiberwise_eq_card_filter G A s]
    calc
      _ ≤ ∑ _a ∈ A, K := sum_le_sum fiber
      _ = _ := by simp
  exact (card_le_card sub).trans <| (card_union_le ..).trans <|
    Nat.add_le_add (card_union_le ..) good
end OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1
end
-- STEP Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1.H1
example : OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1.H1
-- STEP Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1.H2
example : OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1.H2
-- STEP Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1.H3
example : OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos955_erdos_955_variants_pollack_pomerance_thompson_bound_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1.H3
-- END Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound.R1.H1.R1

-- BEGIN Erdos955.erdos_955.variants.troupe_unusually_many_prime_factors.R1
section

/-! Reduction of Troupe's upper-tail statement for the number of prime factors of s(n) to the
same statement normalised by log log n instead of log log s(n), together with the elementary
bound s(n) ^ 2 >= n for composite n. A prime n has s(n) = 1 and is never in the exceptional
set; for composite n the bound gives log log s(n) >= log log n - log 2, which is absorbed by
halving epsilon once n is large. -/

namespace OMA.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1

open Filter Topology

/-- Troupe (J. Number Theory 2015), upper half of the normal-order theorem for the number of
distinct prime factors of s(n), with the normalisation log log n. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {n : ℕ | (1 + ε) * Real.log (Real.log (n : ℝ)) <
      (ArithmeticFunction.cardDistinctFactors (Erdos955.s n) : ℝ)}.HasDensity 0

/-- A composite n has a proper divisor at least sqrt n, so s(n) ^ 2 >= n. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → n ≤ Erdos955.s n ^ 2

lemma s_prime {p : ℕ} (hp : p.Prime) : Erdos955.s p = 1 := by
  have h : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors]
  unfold Erdos955.s
  omega
end OMA.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1
end
-- STEP Erdos955.erdos_955.variants.troupe_unusually_many_prime_factors.R1.H1
example : OMA.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1.H1 := by
  unfold OMA.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos955.erdos_955.variants.troupe_unusually_many_prime_factors.R1.H1
-- STEP Erdos955.erdos_955.variants.troupe_unusually_many_prime_factors.R1.H2
example : OMA.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1.H2 := by
  unfold OMA.R_Erdos955_erdos_955_variants_troupe_unusually_many_prime_factors_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos955.erdos_955.variants.troupe_unusually_many_prime_factors.R1.H2
-- END Erdos955.erdos_955.variants.troupe_unusually_many_prime_factors.R1
