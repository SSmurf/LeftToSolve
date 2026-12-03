import Mathlib
import FormalConjectures.ErdosProblems.«430»
import FormalConjectures.ErdosProblems.«436»
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Order.LiminfLimsup
set_option maxHeartbeats 40000

-- BEGIN Erdos430.erdos_430.R1
section

/-!
# Erdős 430: reduction to semiprimes just below a shifted prime

The sequence of the problem for `n` is the set `terms n` of integers `1 < m < n` all of whose
prime factors exceed `n - m`. Its largest element is `n - 1`, so when `n - 1` is composite the
sequence already contains a composite. The question is therefore only about `n = P + 1` with
`P` prime.

A semiprime `p q` with `p ≤ q` lies in `terms n` as soon as `p q < n < p q + p`: both prime
factors are at least `p`, and `n - p q < p`. So it is enough that every large `n` with `n - 1`
prime has a semiprime `p q` in the window `(n - p, n)`, where `p` is its smaller prime factor.
Equivalently, some prime `p` with `p ^ 2 < n` and `p ∤ n` has `⌊(n - 1) / p⌋` prime.

* `H1` is this statement about semiprimes below shifted primes. It is the open core. It is
  sufficient for the problem and not known to be equivalent to it.
* `H2` is the elementary fact that such a semiprime belongs to `terms n`.

Numerical evidence (a machine search, not part of the proof): for `n ≤ 6 · 10^7` with `n - 1`
prime, `H1` fails for exactly 121 values of `n`, the largest being `267680`, and all terms are
prime for exactly 101 values of `n`, the largest again `267680`.
-/

open Filter

namespace OMA.R_Erdos430_erdos_430_R1

/-- Every large `n` with `n - 1` prime has a semiprime `p q`, `p ≤ q`, with `p q < n < p q + p`. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, (n - 1).Prime →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q < n ∧ n < p * q + p

/-- A semiprime `p q`, `p ≤ q`, with `p q < n < p q + p` is a term of the sequence for `n`. -/
def H2 : Prop := ∀ n p q : ℕ, p.Prime → q.Prime → p ≤ q → p * q < n → n < p * q + p →
  p * q ∈ Erdos430.terms n
end OMA.R_Erdos430_erdos_430_R1
end
-- STEP Erdos430.erdos_430.R1.H2
example : OMA.R_Erdos430_erdos_430_R1.H2 := by
  unfold OMA.R_Erdos430_erdos_430_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos430.erdos_430.R1.H2
-- END Erdos430.erdos_430.R1

-- BEGIN Erdos436.erdos_436.parts.ii.R1
section

-- Reduction Erdos436.erdos_436.parts.ii.R1 of Erdős Problem 436, part ii
-- Credit: @LordMike
-- Credit: @NickLeko (PR #3655): H1 is H1 of the merged Erdos436.erdos_436.variants.three_three.R1,
-- and lift_sum and upper below generalise its lemmas lift_sum and upper from 3 to k.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Three consecutive `k`th power residues, from a statement about additive labelings

`Λ(k, 3) < ∞` for every odd `k ≥ 3` is reduced to a statement with no primes `p`, no residues
and no limsup: every completely additive map from the positive integers to `ZMod k` vanishes at
three successive integers below a bound that depends only on `k`.

* `H1` (known, finite): the case `k = 3` with the sharp bound `23532` of Lehmer, Lehmer, Mills
  and Selfridge. It is the same statement, character for character, as `H1` of the merged
  reduction `Erdos436.erdos_436.variants.three_three.R1`, which is proved upstream.
* `H2` (open): for every odd `k ≥ 5` there is `N` such that every labeling `w` of the primes by
  `ZMod k`, extended additively over prime factors with multiplicity, has `n ≤ N` with zero sums
  at `n`, `n + 1` and `n + 2`.

`main`: for a prime `p > N + 2` take a generator `g` of the units of `ZMod p` and label each
prime `q < p` by its discrete logarithm modulo `k`. If the label sum of `n` is zero then the
discrete logarithm of `n` is a multiple of `k`, so `n` is a `k`th power modulo `p`. Hence
`r(k, 3, p) ≤ N` for all large primes `p`, whatever `gcd(k, p - 1)` is.

`H2` is not weaker than the target in strength: by Kummer theory and Chebotarev every labeling of
the primes up to `N + 2` is realised by the `k`th power residue character of infinitely many
primes `p ≡ 1 (mod k)` (this is `H2` of the `three_three` reduction for `k = 3`), so `H2` is
equivalent to the target for odd `k ≥ 5`. The gain is that the open part is now purely
combinatorial.
-/

namespace OMA.R_Erdos436_erdos_436_parts_ii_R1
open Filter Erdos436

/-- Every labeling of the small primes modulo three has three successive zero sums. -/
def H1 : Prop :=
  ∀ w : ℕ → ZMod 3, ∃ n ∈ Finset.Icc 1 23532,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
      ((n+2).primeFactorsList.map w).sum = 0

/-- For odd `k ≥ 5`, every labeling of the primes modulo `k` has three successive zero sums
below a bound depending only on `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ∃ N : ℕ, ∀ w : ℕ → ZMod k, ∃ n ∈ Finset.Icc 1 N,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
      ((n+2).primeFactorsList.map w).sum = 0

lemma lift_sum {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (e : ℕ → ℤ)
    (l : List ℕ) (h : ∀ q ∈ l, ((g ^ e q : (ZMod p)ˣ) : ZMod p) = q) :
    ((g ^ (l.map e).sum : (ZMod p)ˣ) : ZMod p) = l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,zpow_add,Units.val_mul,Nat.cast_mul]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

lemma upper {k N : ℕ}
    (search : ∀ w : ℕ → ZMod k, ∃ n ∈ Finset.Icc 1 N,
      (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
        ((n+2).primeFactorsList.map w).sum = 0)
    {p : ℕ} (hp : p.Prime) (hbig : N + 2 < p) :
    r k 3 p ≤ N := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let unit (q : ℕ) : (ZMod p)ˣ := if h : (q : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hexp (q : ℕ) : ∃ t : ℤ, g ^ t = unit q := hg (unit q)
  choose e he using hexp
  have nz {n : ℕ} (hn : 0 < n) (hs : n ≤ N + 2) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.not_le.mpr (hs.trans_lt hbig)) (Nat.le_of_dvd hn d)
  have power {n : ℕ} (hn : 0 < n) (hs : n ≤ N + 2)
      (hc : (n.primeFactorsList.map (fun q => (e q : ZMod k))).sum = 0) :
      IsPowerResidue k p n := by
    have hc' : (((n.primeFactorsList.map e).sum : ℤ) : ZMod k) = 0 := by
      simpa [List.map_map, Function.comp_def] using hc
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hc'
    have h := lift_sum g e n.primeFactorsList (fun q hq => by
      rw [he]
      simp [unit,nz (Nat.pos_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs)])
    rw [Nat.prod_primeFactorsList hn.ne', ha, mul_comm, zpow_mul] at h
    exact ⟨nz hn hs, ((g ^ a : (ZMod p)ˣ) : ZMod p), by simpa using h⟩
  obtain ⟨n,hi,hn,hn',hn''⟩ := search (fun q => (e q : ZMod k))
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hr : 1 ≤ n ∧ ∀ i < 3, IsPowerResidue k p (n+i) := by
    refine ⟨hl,?_⟩
    intro i hi
    interval_cases i
    · simpa using power (by omega) (by omega) hn
    · exact power (by omega) (by omega) hn'
    · exact power (by omega) (by omega) hn''
  exact (iInf₂_le n hr).trans (by exact_mod_cast hu)

lemma finite_of_search {k N : ℕ}
    (search : ∀ w : ℕ → ZMod k, ∃ n ∈ Finset.Icc 1 N,
      (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
        ((n+2).primeFactorsList.map w).sum = 0) :
    runLimsup k 3 < ⊤ := by
  rw [runLimsup, Filter.limsup_eq]
  refine lt_of_le_of_lt (sInf_le (a := (N : ℕ∞)) ?_) (ENat.natCast_lt_top N)
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_gt_atTop (N + 2)] with p hp hprime
  exact upper search hprime hp
end OMA.R_Erdos436_erdos_436_parts_ii_R1
end
-- STEP Erdos436.erdos_436.parts.ii.R1.H1
example : OMA.R_Erdos436_erdos_436_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.parts.ii.R1.H1
-- END Erdos436.erdos_436.parts.ii.R1

-- BEGIN Erdos436.erdos_436.variants.five_two.R1
section

-- Reduction Erdos436.erdos_436.variants.five_two.R1 of Erdős Problem 436 — five two
-- Credit: @luciusacarr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `Λ(5, 2) = 7888`

* `H1` is a finite search: every labelling `w` of the primes by `ZMod 5` has some `n ≤ 7888` such
  that the `w`-weighted prime factor sums of `n` and of `n + 1` both vanish.  Applied to `w = ` the
  discrete logarithm modulo `5` with respect to a primitive root of `ZMod p`, it gives two
  consecutive fifth powers `n, n + 1 ≤ 7889` modulo every prime `p > 7889`, hence the upper bound.
  (This lifting follows the approach of the merged reduction
  `Erdos436.erdos_436.variants.three_two.R1`.)
* `H2` is the lower bound of Lehmer, Lehmer and Mills: for infinitely many primes `p` the first
  pair of consecutive fifth power residues starts at `7888` or later.
-/

namespace OMA.R_Erdos436_erdos_436_variants_five_two_R1

open Filter Erdos436

/-- Every labelling of the primes modulo `5` has two successive zero sums below `7889`. -/
def H1 : Prop :=
  ∀ w : ℕ → ZMod 5, ∃ n ∈ Finset.Icc 1 7888,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0

/-- Lehmer–Lehmer–Mills: arbitrarily large primes have no consecutive fifth power residues
below `7888`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ 7888 ≤ r 5 2 p

lemma lift_sum {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (e : ℕ → ℤ)
    (l : List ℕ) (h : ∀ q ∈ l, ((g ^ e q : (ZMod p)ˣ) : ZMod p) = q) :
    ((g ^ (l.map e).sum : (ZMod p)ˣ) : ZMod p) = l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, zpow_add, Units.val_mul,
      Nat.cast_mul]
    rw [h q (by simp), ih (fun a ha => h a (by simp [ha]))]

lemma upper (search : H1) {p : ℕ} (hp : p.Prime) (hbig : 7889 < p) :
    r 5 2 p ≤ 7888 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let unit (q : ℕ) : (ZMod p)ˣ := if h : (q : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hexp (q : ℕ) : ∃ t : ℤ, g ^ t = unit q := hg (unit q)
  choose e he using hexp
  have nz {n : ℕ} (hn : 0 < n) (hs : n ≤ 7889) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.not_le.mpr (hs.trans_lt hbig)) (Nat.le_of_dvd hn d)
  have fifth {n : ℕ} (hn : 0 < n) (hs : n ≤ 7889)
      (hc : (n.primeFactorsList.map (fun q => (e q : ZMod 5))).sum = 0) :
      IsPowerResidue 5 p n := by
    have hc' : (((n.primeFactorsList.map e).sum : ℤ) : ZMod 5) = 0 := by
      simpa [List.map_map, Function.comp_def] using hc
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hc'
    have h := lift_sum g e n.primeFactorsList (fun q hq => by
      rw [he]
      simp [unit, nz (Nat.pos_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs)])
    rw [Nat.prod_primeFactorsList hn.ne', ha, mul_comm, zpow_mul] at h
    exact ⟨nz hn hs, ((g ^ a : (ZMod p)ˣ) : ZMod p), by simpa using h⟩
  obtain ⟨n, hi, hn, hn'⟩ := search (fun q => (e q : ZMod 5))
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  have hr : 1 ≤ n ∧ ∀ i < 2, IsPowerResidue 5 p (n + i) := by
    refine ⟨hl, ?_⟩
    intro i hi
    interval_cases i
    · simpa using fifth (by omega) (by omega) hn
    · exact fifth (by omega) (by omega) hn'
  exact (iInf₂_le n hr).trans (by exact_mod_cast hu)
end OMA.R_Erdos436_erdos_436_variants_five_two_R1
end
-- STEP Erdos436.erdos_436.variants.five_two.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_five_two_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_five_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.five_two.R1.H1
-- STEP Erdos436.erdos_436.variants.five_two.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_five_two_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_five_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.five_two.R1.H2
-- END Erdos436.erdos_436.variants.five_two.R1

-- BEGIN Erdos436.erdos_436.variants.five_two.R1.H2.R1
section

/-! Lehmer, Lehmer and Mills, Pairs of consecutive power residues, Canadian J. Math. 15
(1963), 172–177. Negating the case vector of their formula (12) yields nonnegative
weights zero, one and two. The finite extremality test and the prime character
prescription are independent. The multiplicative calculation below extends the
character prescription on primes to composite integers. -/
namespace OMA.R_Erdos436_erdos_436_variants_five_two_R1_H2_R1
open Erdos436

def H1 : Prop :=
  let w (p : ℕ) : ℕ := if p ∈ ([3,5,29] : List ℕ) then 0 else
    if p ∈ ([13,19,23,31,41,43,211,277] : List ℕ) then 2 else 1
  ∀ n : ℕ, 1 ≤ n → n < 7888 →
    (n.primeFactorsList.map w).sum % 5 ≠ 0 ∨ ((n+1).primeFactorsList.map w).sum % 5 ≠ 0

def H2 : Prop :=
  let w (p : ℕ) : ℕ := if p ∈ ([3,5,29] : List ℕ) then 0 else
    if p ∈ ([13,19,23,31,41,43,211,277] : List ℕ) then 2 else 1
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ 5 ∣ p-1 ∧
    ∃ u : ZMod p, IsPrimitiveRoot u 5 ∧
      ∀ q : ℕ, q.Prime → q ≤ 7888 → (q : ZMod p)^((p-1)/5) = u^(w q)

lemma char_prod {p k : ℕ} (u : ZMod p) (w : ℕ → ℕ) (l : List ℕ)
    (h : ∀ q ∈ l, (q : ZMod p)^((p-1)/k) = u^(w q)) :
    (l.prod : ZMod p)^((p-1)/k) = u^(l.map w).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.prod_cons,Nat.cast_mul,mul_pow,List.map_cons,List.sum_cons,pow_add]
    rw [h q (by simp),ih (fun a ha => h _ (by simp [ha]))]

lemma zero_weight {p k M : ℕ} (hp : p.Prime) (hk : k ∣ p-1)
    {u : ZMod p} (hu : IsPrimitiveRoot u k) (w : ℕ → ℕ)
    (h : ∀ q : ℕ, q.Prime → q ≤ M → (q : ZMod p)^((p-1)/k) = u^(w q))
    {n : ℕ} (hn : 0 < n) (hle : n ≤ M) (hr : IsPowerResidue k p n) (hk0 : 0 < k) :
    (n.primeFactorsList.map w).sum % k = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have he := char_prod u w n.primeFactorsList fun q hq => h q
    (Nat.prime_of_mem_primeFactorsList hq) ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hle)
  rw [Nat.prod_primeFactorsList hn.ne'] at he
  obtain ⟨hne,x,hx⟩ := hr
  have xne : x ≠ 0 := by rintro rfl; simp [hk0.ne'] at hx; exact hne hx.symm
  apply Nat.mod_eq_zero_of_dvd
  apply hu.dvd_of_pow_eq_one
  rw [← he,← hx,← pow_mul,Nat.mul_div_cancel' hk]
  exact ZMod.pow_card_sub_one_eq_one xne
end OMA.R_Erdos436_erdos_436_variants_five_two_R1_H2_R1
end
-- STEP Erdos436.erdos_436.variants.five_two.R1.H2.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_five_two_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_five_two_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.five_two.R1.H2.R1.H1
-- STEP Erdos436.erdos_436.variants.five_two.R1.H2.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_five_two_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_five_two_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.five_two.R1.H2.R1.H2
-- END Erdos436.erdos_436.variants.five_two.R1.H2.R1

-- BEGIN Erdos436.erdos_436.variants.four_two.R1
section

/-! Separate the finite search over quartic characters from the realization of one
extremal character pattern by arbitrarily large primes. H1 only needs the values
at the primes up to 1225. H2 prescribes Euler's quartic character on rational primes.
The proof checks the entire lower obstruction through 1223 and lifts the upper
search to a primitive root of the finite field. -/

namespace OMA.R_Erdos436_erdos_436_variants_four_two_R1
open Filter Erdos436

/-- Every labeling of the small primes modulo four has two successive zero sums. -/
def H1 : Prop :=
  ∀ w : ℕ → ZMod 4, ∃ n ∈ Finset.Icc 1 1224,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0

/-- Realize one explicit quartic character pattern at arbitrarily large primes. -/
def H2 : Prop :=
  let weight := fun q : ℕ =>
    ((0x400000000000000000000400000000000000000000000004000004000000400404400000000004000400004400000004400004400000000000000000400000000000000000000404000400004000400000000000404000000000004000000000000000004400004400000000000000000004000000004000004000000000000000000000000000400400000004400000000400000000000000000000000000400000004400000000000000000000000000000000400000404000000000000004000000000004400004400004000404000000404004004000400404000000000000000404404000000000004000004400400400400000000404400000000000000404400000000000404004004000004400404000000408004400000800400004400004400400404404008400004404404410 : ℕ) >>> (2*q)) % 4
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ 4 ∣ p - 1 ∧
    ∃ u : ZMod p, IsPrimitiveRoot u 4 ∧ ∀ q : ℕ, q.Prime → q ≤ 1224 →
      (q : ZMod p)^((p-1)/4) = u^(weight q : ℕ)

lemma lift_sum {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (e : ℕ → ℤ)
    (l : List ℕ) (h : ∀ q ∈ l, ((g ^ e q : (ZMod p)ˣ) : ZMod p) = q) :
    ((g ^ (l.map e).sum : (ZMod p)ˣ) : ZMod p) = l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,zpow_add,Units.val_mul,Nat.cast_mul]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

private lemma upper (search : H1) {p : ℕ} (hp : p.Prime) (hbig : 1225 < p) :
    r 4 2 p ≤ 1224 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let unit (q : ℕ) : (ZMod p)ˣ := if h : (q : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hexp (q : ℕ) : ∃ t : ℤ, g ^ t = unit q := hg (unit q)
  choose e he using hexp
  have nz {n : ℕ} (hn : 0 < n) (hs : n ≤ 1225) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.not_le.mpr (hs.trans_lt hbig)) (Nat.le_of_dvd hn d)
  have quartic {n : ℕ} (hn : 0 < n) (hs : n ≤ 1225)
      (hc : (n.primeFactorsList.map (fun q => (e q : ZMod 4))).sum = 0) :
      IsPowerResidue 4 p n := by
    have hc' : (((n.primeFactorsList.map e).sum : ℤ) : ZMod 4) = 0 := by
      simpa [List.map_map, Function.comp_def] using hc
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hc'
    have h := lift_sum g e n.primeFactorsList (fun q hq => by
      rw [he]
      simp [unit,nz (Nat.pos_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs)])
    rw [Nat.prod_primeFactorsList hn.ne', ha, mul_comm, zpow_mul] at h
    exact ⟨nz hn hs, ((g ^ a : (ZMod p)ˣ) : ZMod p), by simpa using h⟩
  obtain ⟨n,hi,hn,hn'⟩ := search (fun q => (e q : ZMod 4))
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hr : 1 ≤ n ∧ ∀ i < 2, IsPowerResidue 4 p (n+i) := by
    refine ⟨hl,?_⟩
    intro i hi
    interval_cases i
    · simpa using quartic (by omega) (by omega) hn
    · exact quartic (by omega) (by omega) hn'
  exact (iInf₂_le n hr).trans (by exact_mod_cast hu)

private lemma factor_character {p : ℕ} (u : ZMod p) (w : ℕ → ℕ) (m : ℕ)
    (l : List ℕ) (h : ∀ q ∈ l, (q : ZMod p)^m = u^(w q)) :
    (l.prod : ZMod p)^m = u^(l.map w).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons,Nat.cast_mul,mul_pow,List.map_cons,List.sum_cons,pow_add]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma lower (primes : H2) (B : ℕ) : ∃ p > B, p.Prime ∧ 1224 ≤ r 4 2 p := by
  let w (q : ℕ) : ℕ :=
    ((0x400000000000000000000400000000000000000000000004000004000000400404400000000004000400004400000004400004400000000000000000400000000000000000000404000400004000400000000000404000000000004000000000000000004400004400000000000000000004000000004000004000000000000000000000000000400400000004400000000400000000000000000000000000400000004400000000000000000000000000000000400000404000000000000004000000000004400004400004000404000000404004004000400404000000000000000404404000000000004000004400400400400000000404400000000000000404400000000000404004004000004400404000000408004400000800400004400004400400404404008400004404404410 : ℕ) >>> (2*q)) % 4
  have obstruct : ∀ j : Fin 1223,
      ¬ (4 ∣ (((j.val+1).primeFactorsList.map w).sum) ∧
         4 ∣ (((j.val+2).primeFactorsList.map w).sum)) := by decide +kernel
  obtain ⟨p,hpB,hp,hd,u,hu,hpr⟩ := primes B
  let : Fact p.Prime := ⟨hp⟩
  have vanishes {n : ℕ} (hn : 0 < n) (hs : n ≤ 1224) (hc : IsPowerResidue 4 p n) :
      4 ∣ (n.primeFactorsList.map w).sum := by
    obtain ⟨hnz,x,hx⟩ := hc
    have hx0 : x ≠ 0 := fun he => hnz (by simpa [he] using hx.symm)
    have hf := factor_character u w ((p-1)/4) n.primeFactorsList (fun q hq =>
      hpr q (Nat.prime_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs))
    rw [Nat.prod_primeFactorsList hn.ne', ← hx, ← pow_mul, Nat.mul_div_cancel' hd,
      ZMod.pow_card_sub_one_eq_one hx0] at hf
    exact (hu.pow_eq_one_iff_dvd _).mp hf.symm
  refine ⟨p,hpB,hp,le_iInf₂ (fun n ⟨hn,hr⟩ => ?_)⟩
  suffices h : 1224 ≤ n by exact_mod_cast h
  by_contra! h
  let j : Fin 1223 := ⟨n-1,by omega⟩
  have hj : j.val+1 = n := by dsimp [j]; omega
  have hj' : j.val+2 = n+1 := by dsimp [j]; omega
  apply obstruct j
  rw [hj,hj']
  exact ⟨vanishes hn (by omega) (by simpa using hr 0 (by decide)),
    vanishes (by omega) (by omega) (hr 1 (by decide))⟩
end OMA.R_Erdos436_erdos_436_variants_four_two_R1
end
-- STEP Erdos436.erdos_436.variants.four_two.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_four_two_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_four_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.four_two.R1.H1
-- STEP Erdos436.erdos_436.variants.four_two.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_four_two_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_four_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.four_two.R1.H2
-- END Erdos436.erdos_436.variants.four_two.R1

-- BEGIN Erdos436.erdos_436.variants.ge_four.R1
section

/-! Each interval of length four contains a number twice an odd integer. To
exclude such a number choose a prime modulo which 2 is a nonpower but the
small odd primes are powers. It suffices to use a prime divisor of the exponent.
The quadratic prescription follows from Dirichlet and quadratic reciprocity:
for the product P of the prescribed odd primes, use primes 1+4P modulo 8P.
The odd prime prescription is a special case of Kummer theory and Chebotarev. -/

namespace OMA.R_Erdos436_erdos_436_variants_ge_four_R1
open Erdos436 Filter

def H1 : Prop := ∀ M B : ℕ, ∃ p > B, p.Prime ∧
  (¬ ∃ x : ZMod p, x^2 = 2) ∧
  ∀ q : ℕ, q.Prime → Odd q → q ≤ M → ∃ x : ZMod p, x^2 = q

def H2 : Prop := ∀ d : ℕ, d.Prime → Odd d → ∀ M B : ℕ, ∃ p > B, p.Prime ∧
  (¬ ∃ x : ZMod p, x^d = 2) ∧
  ∀ q : ℕ, q.Prime → Odd q → q ≤ M → ∃ x : ZMod p, x^d = q

private lemma odd_power {d M p : ℕ}
    (hq : ∀ q : ℕ, q.Prime → Odd q → q ≤ M → ∃ x : ZMod p, x^d = q)
    {a : ℕ} (ha : Odd a) (hM : a ≤ M) : ∃ x : ZMod p, x^d = a := by
  induction a using induction_on_primes with
  | zero => simp at ha
  | one => exact ⟨1, by simp⟩
  | prime_mul q a hp ih =>
    obtain ⟨ho,ha⟩ := Nat.odd_mul.mp ha
    have ap : 0 < a := by obtain ⟨k,hk⟩ := ha; omega
    obtain ⟨x,hx⟩ := hq q hp ho ((Nat.le_mul_of_pos_right q ap).trans hM)
    obtain ⟨y,hy⟩ := ih ha ((Nat.le_mul_of_pos_left a hp.pos).trans hM)
    exact ⟨x*y, by rw [mul_pow,hx,hy,Nat.cast_mul]⟩

private lemma obstruction {k d l M p : ℕ} (hp : p.Prime) (hd : d ∣ k)
    (hl : 4 ≤ l) (hpM : M+4 < p) (hnon : ¬ ∃ x : ZMod p, x^d = 2)
    (hq : ∀ q : ℕ, q.Prime → Odd q → q ≤ M+4 → ∃ x : ZMod p, x^d = q) :
    (M : ℕ∞) ≤ r k l p := by
  letI : Fact p.Prime := ⟨hp⟩
  apply le_iInf₂
  rintro n ⟨one,allpow⟩
  suffices M ≤ n by exact_mod_cast this
  by_contra! small
  let i := (6 - n % 4) % 4
  have hi : i < 4 := Nat.mod_lt _ (by decide)
  let a := (n+i)/2
  have ha : Odd a := by rw [Nat.odd_iff]; dsimp [a,i]; omega
  have eq : n+i = 2*a := by dsimp [a,i]; omega
  have ap : 0 < a := by obtain ⟨j,hj⟩ := ha; omega
  obtain ⟨y,hy⟩ := odd_power hq ha (by omega)
  obtain ⟨_,x,hx⟩ := allpow i (hi.trans_le hl)
  have anz : (a : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (by omega : ¬p ≤ a) (Nat.le_of_dvd ap h)
  obtain ⟨e,he⟩ := hd
  apply hnon
  refine ⟨x^e / y,?_⟩
  rw [div_pow, ← pow_mul, Nat.mul_comm e d, ← he, hx,hy,eq,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_div_cancel_right₀ _ anz
end OMA.R_Erdos436_erdos_436_variants_ge_four_R1
end
-- STEP Erdos436.erdos_436.variants.ge_four.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_ge_four_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_ge_four_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.ge_four.R1.H1
-- STEP Erdos436.erdos_436.variants.ge_four.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_ge_four_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_ge_four_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.ge_four.R1.H2
-- END Erdos436.erdos_436.variants.ge_four.R1

-- BEGIN Erdos436.erdos_436.variants.ge_four.R2
section

/-!
Reduction `Erdos436.erdos_436.variants.ge_four.R2` of Erdős Problem 436 — ge four.
-/

-- Reduction Erdos436.erdos_436.variants.ge_four.R2 of Erdős Problem 436 — ge four
-- Credit: @PEELY350
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos436_erdos_436_variants_ge_four_R2

open Filter Erdos436

private lemma isPowerResidue_of_dvd {q k p a : ℕ} (hqk : q ∣ k) (ha : IsPowerResidue k p a) :
    IsPowerResidue q p a := by
  rcases hqk with ⟨m, rfl⟩
  rcases ha with ⟨hne, x, hx⟩
  refine ⟨hne, x ^ m, ?_⟩
  rw [← pow_mul, mul_comm, hx]

private lemma isPowerResidue_one {q p : ℕ} (hp : 1 < p) : IsPowerResidue q p 1 := by
  have : Fact (1 < p) := ⟨hp⟩
  refine ⟨?_, 1, by simp⟩
  norm_num

private lemma isPowerResidue_mul {q p a b : ℕ} (hp : p.Prime) (ha : IsPowerResidue q p a)
    (hb : IsPowerResidue q p b) : IsPowerResidue q p (a * b) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases ha with ⟨hna, x, hx⟩
  rcases hb with ⟨hnb, y, hy⟩
  refine ⟨?_, x * y, ?_⟩
  · push_cast
    exact mul_ne_zero hna hnb
  · rw [mul_pow, hx, hy]
    push_cast
    rfl

private lemma not_isPowerResidue_mul_of_left_not_of_right {q p a b : ℕ}
    (hp : p.Prime) (hna : ¬ IsPowerResidue q p a) (hb : IsPowerResidue q p b) :
    ¬ IsPowerResidue q p (a * b) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hab
  apply hna
  rcases hb with ⟨hnb, y, hy⟩
  rcases hab with ⟨hnab, z, hz⟩
  refine ⟨?_, z * y⁻¹, ?_⟩
  · intro ha0
    apply hnab
    push_cast
    rw [ha0, zero_mul]
  · rw [mul_pow, hz, inv_pow, hy]
    push_cast
    rw [mul_assoc, mul_inv_cancel₀ hnb, mul_one]

private lemma isPowerResidue_of_odd_le {q p M : ℕ} (hp : p.Prime)
    (hodd : ∀ r : ℕ, r.Prime → 2 < r → r ≤ M → IsPowerResidue q p r) :
    ∀ u : ℕ, 0 < u → Odd u → u ≤ M → IsPowerResidue q p u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu_pos hu_odd hu_le
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hu_pos) with rfl | hu_gt1
    · exact isPowerResidue_one hp.one_lt
    · let r := u.minFac
      have hr_prime : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ u := Nat.minFac_dvd u
      have hr_ne2 : r ≠ 2 := by
        intro h2
        rw [h2] at hr_dvd
        exact (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr hr_dvd)
      have hr_gt2 : 2 < r := lt_of_le_of_ne hr_prime.two_le (Ne.symm hr_ne2)
      have hr_le : r ≤ u := Nat.minFac_le hu_pos
      have hr_res : IsPowerResidue q p r := hodd r hr_prime hr_gt2 (hr_le.trans hu_le)
      rcases hr_dvd with ⟨m, hm⟩
      rcases eq_or_lt_of_le (show 1 ≤ m by nlinarith) with rfl | hm_gt1
      · simpa [hm] using hr_res
      · have hm_lt : m < u := by nlinarith [hr_prime.two_le]
        have hm_odd : Odd m := by
          have : Odd (r * m) := hm ▸ hu_odd
          exact (Nat.odd_mul.mp this).2
        have hm_res : IsPowerResidue q p m := ih m hm_lt (by omega) hm_odd (hm_lt.le.trans hu_le)
        rw [hm]
        exact isPowerResidue_mul hp hr_res hm_res

private lemma exists_two_mul_odd_in_four_consec (n : ℕ) :
    ∃ i < 4, ∃ u : ℕ, Odd u ∧ n + i = 2 * u := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨2, by norm_num, 2 * m + 1, ⟨m, rfl⟩, by ring⟩
    · refine ⟨0, by norm_num, m + m + 1, ⟨m, by ring⟩, by ring⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨1, by norm_num, 2 * m + 1, ⟨m, rfl⟩, by ring⟩
    · refine ⟨3, by norm_num, 2 * m + 3, ⟨m + 1, by ring⟩, by ring⟩

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q → ∀ M : ℕ,
    {p : ℕ | p.Prime ∧ ¬ IsPowerResidue q p 2 ∧
      ∀ r : ℕ, r.Prime → 2 < r → r ≤ M → IsPowerResidue q p r}.Infinite

def H2 : Prop :=
  ∀ M : ℕ,
    {p : ℕ | p.Prime ∧ ¬ IsPowerResidue 2 p 2 ∧
      ∀ r : ℕ, r.Prime → 2 < r → r ≤ M → IsPowerResidue 2 p r}.Infinite
end OMA.R_Erdos436_erdos_436_variants_ge_four_R2
end
-- STEP Erdos436.erdos_436.variants.ge_four.R2.H1
example : OMA.R_Erdos436_erdos_436_variants_ge_four_R2.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_ge_four_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.ge_four.R2.H1
-- STEP Erdos436.erdos_436.variants.ge_four.R2.H2
example : OMA.R_Erdos436_erdos_436_variants_ge_four_R2.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_ge_four_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.ge_four.R2.H2
-- END Erdos436.erdos_436.variants.ge_four.R2

-- BEGIN Erdos436.erdos_436.variants.seven_two.R1
section

/-!
Brillhart, Lehmer and Lehmer reduce the upper bound to the case-vector
search and give a maximal vector in Table II. The lower bound uses
verification of this vector and its realization at arbitrarily large
primes. Taking exponents in the cyclic unit group transfers a
zero case-vector weight to a seventh-power residue.
-/

-- Credit: @dk8827

open Filter Finset
open scoped BigOperators

namespace OMA.R_Erdos436_erdos_436_variants_seven_two_R1

private theorem transfer (p : ℕ) (hp : p.Prime) :
    ∃ f : ℕ → ZMod 7, ∀ n : ℕ, 0 < n → n < p →
      (∑ q ∈ n.primeFactors, (n.factorization q : ZMod 7) * f q) = 0 →
      Erdos436.IsPowerResidue 7 p n := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have cast_ne (n : ℕ) (hn : 0 < n) (hpn : n < p) : (n : ZMod p) ≠ 0 := by
    intro he
    exact (not_le_of_gt hpn) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).1 he))
  have hnth (q : ℕ) : ∃ e : ℕ, 0 < q → q < p → (g : ZMod p) ^ e = (q : ZMod p) := by
    by_cases hq : 0 < q ∧ q < p
    · let u : (ZMod p)ˣ := Units.mk0 (q : ZMod p) (cast_ne q hq.1 hq.2)
      obtain ⟨e, he⟩ := (mem_powers_iff_mem_zpowers.2 (hg u) : u ∈ Submonoid.powers g)
      refine ⟨e, fun _ _ => ?_⟩
      simpa [u] using congrArg (fun a : (ZMod p)ˣ => (a : ZMod p)) he
    · exact ⟨0, fun hq₀ hqp => (hq ⟨hq₀, hqp⟩).elim⟩
  choose e he using hnth
  refine ⟨fun q => (e q : ZMod 7), fun n hn hnp hz => ?_⟩
  let E : ℕ := ∑ q ∈ n.primeFactors, e q * n.factorization q
  have hE : (E : ZMod 7) = 0 := by
    simpa only [E, Nat.cast_sum, Nat.cast_mul, mul_comm] using hz
  have hexp : (g : ZMod p) ^ E = (n : ZMod p) := by
    rw [← prod_pow_eq_pow_sum]
    calc
      _ = ∏ q ∈ n.primeFactors, (q : ZMod p) ^ n.factorization q := by
        apply prod_congr rfl
        intro q hq
        rw [pow_mul, he q (Nat.prime_of_mem_primeFactors hq).pos
          ((Nat.le_of_mem_primeFactors hq).trans_lt hnp)]
      _ = _ := by
        have hs := congrArg (fun m : ℕ => (m : ZMod p))
          (Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hn)).symm
        simpa only [Nat.cast_prod, Nat.cast_pow] using hs
  obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff E 7).1 hE
  refine ⟨cast_ne n hn hnp, (g : ZMod p) ^ j, ?_⟩
  rw [← pow_mul, mul_comm j, ← hj, hexp]

/-- The case-vector search for the upper bound. -/
def H1 : Prop :=
  ∀ f : ℕ → ZMod 7, ∃ n : ℕ, 1 ≤ n ∧ n ≤ 1649375 ∧
    (∑ q ∈ n.primeFactors, (n.factorization q : ZMod 7) * f q) = 0 ∧
    (∑ q ∈ (n + 1).primeFactors, ((n + 1).factorization q : ZMod 7) * f q) = 0

/-- The vector in Table II excludes every earlier pair. -/
def H2 : Prop :=
  let f (q : ℕ) : ZMod 7 := if q ∈ ([3, 41] : List ℕ) then 0 else
    if q ∈ ([79, 137, 197, 233, 269, 277, 463, 467, 797, 1709, 2647, 2903, 15791] : List ℕ)
    then 2 else 1
  ∀ n : ℕ, 1 ≤ n → n < 1649375 →
    (∑ q ∈ n.primeFactors, (n.factorization q : ZMod 7) * f q) ≠ 0 ∨
    (∑ q ∈ (n + 1).primeFactors, ((n + 1).factorization q : ZMod 7) * f q) ≠ 0

/-- The maximal vector is realized at an unbounded set of primes. -/
def H3 : Prop :=
  let f (q : ℕ) : ZMod 7 := if q ∈ ([3, 41] : List ℕ) then 0 else
    if q ∈ ([79, 137, 197, 233, 269, 277, 463, 467, 797, 1709, 2647, 2903, 15791] : List ℕ)
    then 2 else 1
  ∀ X : ℕ, ∃ p : ℕ, X ≤ p ∧ p.Prime ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 1649375 →
    (Erdos436.IsPowerResidue 7 p n ↔
      (∑ q ∈ n.primeFactors, (n.factorization q : ZMod 7) * f q) = 0)
end OMA.R_Erdos436_erdos_436_variants_seven_two_R1
end
-- STEP Erdos436.erdos_436.variants.seven_two.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_seven_two_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_seven_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.seven_two.R1.H1
-- STEP Erdos436.erdos_436.variants.seven_two.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_seven_two_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_seven_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.seven_two.R1.H2
-- STEP Erdos436.erdos_436.variants.seven_two.R1.H3
example : OMA.R_Erdos436_erdos_436_variants_seven_two_R1.H3 := by
  unfold OMA.R_Erdos436_erdos_436_variants_seven_two_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.seven_two.R1.H3
-- END Erdos436.erdos_436.variants.seven_two.R1

-- BEGIN Erdos436.erdos_436.variants.seven_two.R1.H3.R1
section

/-! The case vector in Table II of Brillhart, Lehmer and Lehmer prescribes
characters on primes. The power character multiplies along factorizations,
and the finite-field criterion detects seventh powers from its kernel. -/
namespace OMA.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1
open Erdos436 Finset

def H1 : Prop :=
  let w (q : ℕ) : ℕ := if q ∈ ([3,41] : List ℕ) then 0 else
    if q ∈ ([79,137,197,233,269,277,463,467,797,1709,2647,2903,15791] : List ℕ) then 2 else 1
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ 7 ∣ p-1 ∧
    ∃ u : ZMod p, IsPrimitiveRoot u 7 ∧ ∀ q : ℕ, q.Prime → q ≤ 1649375 →
      (q : ZMod p)^((p-1)/7) = u^(w q)

def H2 : Prop := ∀ (p : ℕ), p.Prime → 7 ∣ p-1 → ∀ a : ZMod p, a ≠ 0 →
  ((∃ x : ZMod p, x^7=a) ↔ a^((p-1)/7)=1)

lemma character {p k : ℕ} (u : ZMod p) (w : ℕ → ℕ) (n : ℕ) (hn : 0<n)
    (h : ∀ q ∈ n.primeFactors, (q : ZMod p)^((p-1)/k) = u^(w q)) :
    (n : ZMod p)^((p-1)/k) = u^(∑ q ∈ n.primeFactors, n.factorization q*w q) := by
  have np : (n : ZMod p) = ∏ q ∈ n.primeFactors,(q : ZMod p)^(n.factorization q) := by
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun a : ℕ => (a : ZMod p)) (Nat.prod_primeFactors_pow_factorization hn.ne')
  rw [np,← Finset.prod_pow,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro q hq
  rw [← pow_mul,Nat.mul_comm,pow_mul,h _ hq,← pow_mul,Nat.mul_comm]
end OMA.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1
end
-- STEP Erdos436.erdos_436.variants.seven_two.R1.H3.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.seven_two.R1.H3.R1.H1
-- STEP Erdos436.erdos_436.variants.seven_two.R1.H3.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.seven_two.R1.H3.R1.H2
-- END Erdos436.erdos_436.variants.seven_two.R1.H3.R1

-- BEGIN Erdos436.erdos_436.variants.six_two.R1
section

-- Reduction Erdos436.erdos_436.variants.six_two.R1 of Erdős Problem 436 — six two
-- Credit: @luciusacarr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `Λ(6, 2) = 202124`

* `H1` is a finite search: every labelling `w` of the primes by `ZMod 6` has some `n ≤ 202124` such
  that the `w`-weighted prime factor sums of `n` and of `n + 1` both vanish.  Applied to `w = ` the
  discrete logarithm modulo `6` with respect to a primitive root of `ZMod p`, it gives two
  consecutive sixth powers `n, n + 1 ≤ 202125` modulo every prime `p > 202125`, hence the upper bound.
  (This lifting follows the approach of the merged reduction
  `Erdos436.erdos_436.variants.three_two.R1`.)
* `H2` is the lower bound of Lehmer, Lehmer and Mills: for infinitely many primes `p` the first
  pair of consecutive sixth power residues starts at `202124` or later.
-/

namespace OMA.R_Erdos436_erdos_436_variants_six_two_R1

open Filter Erdos436

/-- Every labelling of the primes modulo `6` has two successive zero sums below `202125`. -/
def H1 : Prop :=
  ∀ w : ℕ → ZMod 6, ∃ n ∈ Finset.Icc 1 202124,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0

/-- Lehmer–Lehmer–Mills: arbitrarily large primes have no consecutive sixth power residues
below `202124`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ 202124 ≤ r 6 2 p

lemma lift_sum {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (e : ℕ → ℤ)
    (l : List ℕ) (h : ∀ q ∈ l, ((g ^ e q : (ZMod p)ˣ) : ZMod p) = q) :
    ((g ^ (l.map e).sum : (ZMod p)ˣ) : ZMod p) = l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, zpow_add, Units.val_mul,
      Nat.cast_mul]
    rw [h q (by simp), ih (fun a ha => h a (by simp [ha]))]

lemma upper (search : H1) {p : ℕ} (hp : p.Prime) (hbig : 202125 < p) :
    r 6 2 p ≤ 202124 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let unit (q : ℕ) : (ZMod p)ˣ := if h : (q : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hexp (q : ℕ) : ∃ t : ℤ, g ^ t = unit q := hg (unit q)
  choose e he using hexp
  have nz {n : ℕ} (hn : 0 < n) (hs : n ≤ 202125) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.not_le.mpr (hs.trans_lt hbig)) (Nat.le_of_dvd hn d)
  have sixth {n : ℕ} (hn : 0 < n) (hs : n ≤ 202125)
      (hc : (n.primeFactorsList.map (fun q => (e q : ZMod 6))).sum = 0) :
      IsPowerResidue 6 p n := by
    have hc' : (((n.primeFactorsList.map e).sum : ℤ) : ZMod 6) = 0 := by
      simpa [List.map_map, Function.comp_def] using hc
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp hc'
    have h := lift_sum g e n.primeFactorsList (fun q hq => by
      rw [he]
      simp [unit, nz (Nat.pos_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs)])
    rw [Nat.prod_primeFactorsList hn.ne', ha, mul_comm, zpow_mul] at h
    exact ⟨nz hn hs, ((g ^ a : (ZMod p)ˣ) : ZMod p), by simpa using h⟩
  obtain ⟨n, hi, hn, hn'⟩ := search (fun q => (e q : ZMod 6))
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  have hr : 1 ≤ n ∧ ∀ i < 2, IsPowerResidue 6 p (n + i) := by
    refine ⟨hl, ?_⟩
    intro i hi
    interval_cases i
    · simpa using sixth (by omega) (by omega) hn
    · exact sixth (by omega) (by omega) hn'
  exact (iInf₂_le n hr).trans (by exact_mod_cast hu)
end OMA.R_Erdos436_erdos_436_variants_six_two_R1
end
-- STEP Erdos436.erdos_436.variants.six_two.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_six_two_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_six_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.six_two.R1.H1
-- STEP Erdos436.erdos_436.variants.six_two.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_six_two_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_six_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.six_two.R1.H2
-- END Erdos436.erdos_436.variants.six_two.R1

-- BEGIN Erdos436.erdos_436.variants.six_two.R1.H2.R1
section

/-!
Equation (13) in D. H. Lehmer, Emma Lehmer and W. H. Mills,
Pairs of consecutive power residues (1963), https://doi.org/10.4153/CJM-1963-020-4,
gives the prime labels for the lower bound. The finite check excludes earlier
pairs with two zero scores. W. H. Mills, Characters with preassigned values,
Theorem 3, https://doi.org/10.4153/CJM-1963-019-3, realizes the labels at
arbitrarily large primes. This applies without restrictions for sextic
characters because 6 is twice a prime congruent to 3 modulo 4.
-/

namespace OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1

/-- The labels in equation (13) give no consecutive zero scores before 202124. -/
def H1 : Prop :=
  let f (q : ℕ) : ZMod 6 := if q ∈ ([3, 43, 61] : List ℕ) then 0 else
    if q ∈ ([71, 101, 331, 733, 1423, 4877, 5413, 6043] : List ℕ) then 4 else 5
  ∀ n : ℕ, 1 ≤ n → n < 202124 →
    (n.primeFactorsList.map f).sum ≠ 0 ∨ ((n + 1).primeFactorsList.map f).sum ≠ 0

/-- Arbitrarily large primes simultaneously realize the prescribed labels. -/
def H2 : Prop :=
  let f (q : ℕ) : ZMod 6 := if q ∈ ([3, 43, 61] : List ℕ) then 0 else
    if q ∈ ([71, 101, 331, 733, 1423, 4877, 5413, 6043] : List ℕ) then 4 else 5
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 202124 →
    (Erdos436.IsPowerResidue 6 p n ↔ (n.primeFactorsList.map f).sum = 0)
end OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1
end
-- STEP Erdos436.erdos_436.variants.six_two.R1.H2.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.six_two.R1.H2.R1.H1
-- STEP Erdos436.erdos_436.variants.six_two.R1.H2.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_six_two_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.six_two.R1.H2.R1.H2
-- END Erdos436.erdos_436.variants.six_two.R1.H2.R1

-- BEGIN Erdos436.erdos_436.variants.three_two.R1
section

/-! Separate the finite search over cubic characters from the realization of one
extremal character pattern by arbitrarily large primes. H1 only needs the values
at the primes up to 78. H2 prescribes Euler's cubic character on rational primes.
The proof checks the entire lower obstruction through 76 and lifts the upper
search to a primitive root of the finite field. -/
namespace OMA.R_Erdos436_erdos_436_variants_three_two_R1
open Filter Erdos436

/-- Every labeling of the small primes modulo three has two successive zero sums. -/
def H1 : Prop :=
  ∀ w : ℕ → ZMod 3, ∃ n ∈ Finset.Icc 1 77,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0

/-- Realize one explicit cubic character pattern at arbitrarily large primes. -/
def H2 : Prop :=
  let weight := fun q : ℕ =>
    if q ∈ [7,19] then 2 else if q ∈ [2,3,11,13,17,37,41,43,53,59,61,67,71] then 1 else 0
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ 3 ∣ p - 1 ∧
    ∃ u : ZMod p, IsPrimitiveRoot u 3 ∧ ∀ q : ℕ, q.Prime → q ≤ 77 →
      (q : ZMod p)^((p-1)/3) = u^(weight q : ℕ)

lemma lift_sum {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (e : ℕ → ℤ)
    (l : List ℕ) (h : ∀ q ∈ l, ((g ^ e q : (ZMod p)ˣ) : ZMod p) = q) :
    ((g ^ (l.map e).sum : (ZMod p)ˣ) : ZMod p) = l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,zpow_add,Units.val_mul,Nat.cast_mul]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

private lemma upper (search : H1) {p : ℕ} (hp : p.Prime) (hbig : 78 < p) :
    r 3 2 p ≤ 77 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let unit (q : ℕ) : (ZMod p)ˣ := if h : (q : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hexp (q : ℕ) : ∃ t : ℤ, g ^ t = unit q := hg (unit q)
  choose e he using hexp
  have nz {n : ℕ} (hn : 0 < n) (hs : n ≤ 78) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.not_le.mpr (hs.trans_lt hbig)) (Nat.le_of_dvd hn d)
  have cube {n : ℕ} (hn : 0 < n) (hs : n ≤ 78)
      (hc : (n.primeFactorsList.map (fun q => (e q : ZMod 3))).sum = 0) :
      IsPowerResidue 3 p n := by
    have hc' : (((n.primeFactorsList.map e).sum : ℤ) : ZMod 3) = 0 := by
      simpa [List.map_map, Function.comp_def] using hc
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc'
    have h := lift_sum g e n.primeFactorsList (fun q hq => by
      rw [he]
      simp [unit,nz (Nat.pos_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs)])
    rw [Nat.prod_primeFactorsList hn.ne', ha, mul_comm, zpow_mul] at h
    exact ⟨nz hn hs, ((g ^ a : (ZMod p)ˣ) : ZMod p), by simpa using h⟩
  obtain ⟨n,hi,hn,hn'⟩ := search (fun q => (e q : ZMod 3))
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hr : 1 ≤ n ∧ ∀ i < 2, IsPowerResidue 3 p (n+i) := by
    refine ⟨hl,?_⟩
    intro i hi
    interval_cases i
    · simpa using cube (by omega) (by omega) hn
    · exact cube (by omega) (by omega) hn'
  exact (iInf₂_le n hr).trans (by exact_mod_cast hu)

private lemma factor_character {p : ℕ} (u : ZMod p) (w : ℕ → ℕ) (m : ℕ)
    (l : List ℕ) (h : ∀ q ∈ l, (q : ZMod p)^m = u^(w q)) :
    (l.prod : ZMod p)^m = u^(l.map w).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons,Nat.cast_mul,mul_pow,List.map_cons,List.sum_cons,pow_add]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

private lemma lower (primes : H2) (B : ℕ) : ∃ p > B, p.Prime ∧ 77 ≤ r 3 2 p := by
  let w (q : ℕ) : ℕ :=
    if q ∈ [7,19] then 2 else if q ∈ [2,3,11,13,17,37,41,43,53,59,61,67,71] then 1 else 0
  have obstruct : ∀ j : Fin 76,
      ¬ (3 ∣ (((j.val+1).primeFactorsList.map w).sum) ∧
         3 ∣ (((j.val+2).primeFactorsList.map w).sum)) := by decide +kernel
  obtain ⟨p,hpB,hp,hd,u,hu,hpr⟩ := primes B
  let : Fact p.Prime := ⟨hp⟩
  have vanishes {n : ℕ} (hn : 0 < n) (hs : n ≤ 77) (hc : IsPowerResidue 3 p n) :
      3 ∣ (n.primeFactorsList.map w).sum := by
    obtain ⟨hnz,x,hx⟩ := hc
    have hx0 : x ≠ 0 := fun he => hnz (by simpa [he] using hx.symm)
    have hf := factor_character u w ((p-1)/3) n.primeFactorsList (fun q hq =>
      hpr q (Nat.prime_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs))
    rw [Nat.prod_primeFactorsList hn.ne', ← hx, ← pow_mul, Nat.mul_div_cancel' hd,
      ZMod.pow_card_sub_one_eq_one hx0] at hf
    exact (hu.pow_eq_one_iff_dvd _).mp hf.symm
  refine ⟨p,hpB,hp,le_iInf₂ (fun n ⟨hn,hr⟩ => ?_)⟩
  suffices h : 77 ≤ n by exact_mod_cast h
  by_contra! h
  let j : Fin 76 := ⟨n-1,by omega⟩
  have hj : j.val+1 = n := by dsimp [j]; omega
  have hj' : j.val+2 = n+1 := by dsimp [j]; omega
  apply obstruct j
  rw [hj,hj']
  exact ⟨vanishes hn (by omega) (by simpa using hr 0 (by decide)),
    vanishes (by omega) (by omega) (hr 1 (by decide))⟩
end OMA.R_Erdos436_erdos_436_variants_three_two_R1
end
-- STEP Erdos436.erdos_436.variants.three_two.R1.H1
example : OMA.R_Erdos436_erdos_436_variants_three_two_R1.H1 := by
  unfold OMA.R_Erdos436_erdos_436_variants_three_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.three_two.R1.H1
-- STEP Erdos436.erdos_436.variants.three_two.R1.H2
example : OMA.R_Erdos436_erdos_436_variants_three_two_R1.H2 := by
  unfold OMA.R_Erdos436_erdos_436_variants_three_two_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos436.erdos_436.variants.three_two.R1.H2
-- END Erdos436.erdos_436.variants.three_two.R1
