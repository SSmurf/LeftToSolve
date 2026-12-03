import Mathlib
import FormalConjectures.ErdosProblems.«269»
import FormalConjectures.ErdosProblems.«270»
import FormalConjectures.ErdosProblems.«276»
import FormalConjectures.ErdosProblems.«287»
import FormalConjectures.ErdosProblems.«28»
import FormalConjectures.ErdosProblems.«292»
import FormalConjectures.ErdosProblems.«297»
import FormalConjectures.ErdosProblems.«298»
import FormalConjectures.ErdosProblems.«299»
set_option maxHeartbeats 40000

-- BEGIN Erdos269.erdos_269.variants.irrational.R1
section

-- Reduction Erdos269.erdos_269.variants.irrational.R1 of Erdős Problem 269 — irrational
-- Credit: @timlantin

/-!
# Reduction R1 of Erdős Problem 269, variant `irrational`

Written with Claude Code (AI-assisted).

The statement asks for irrationality of the series for every finite set `P` of primes with
at least two elements.  We split by the size of `P`.

* `H1` is the two-prime case.  It is known on paper: Steve Fan (erdosproblems.com forum
  thread 269, 26 June 2026) proved that the series is even transcendental when `|P| = 2`, via
  the factorisation `S = S1 * S2`, the identity `(p-1) S1 + (q-1) S2 = p + q - 1` and the
  transcendence of Hecke-Mahler series.  An elementary irrationality proof along the same
  factorisation is possible (Dirichlet approximation of `log q / log p`).
* `H2` is the case of at least three primes.  As far as we know this is open: Fan remarks
  that his argument does not generalise since the series no longer factors, and the note of
  W. Cook (same thread, 11 September 2026) describes an obstruction without proving
  irrationality.

The reduction itself is only the case split `|P| = 2` or `|P| ≥ 3`.
-/

namespace OMA.R_Erdos269_erdos_269_variants_irrational_R1

/-- Two primes: the series over the `{p, q}`-smooth numbers is irrational. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  Irrational (Erdos269.series ({p, q} : Set ℕ))

/-- At least three primes. -/
def H2 : Prop := ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 3 ≤ P.card →
  Irrational (Erdos269.series (P : Set ℕ))
end OMA.R_Erdos269_erdos_269_variants_irrational_R1
end
-- STEP Erdos269.erdos_269.variants.irrational.R1.H1
example : OMA.R_Erdos269_erdos_269_variants_irrational_R1.H1 := by
  unfold OMA.R_Erdos269_erdos_269_variants_irrational_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos269.erdos_269.variants.irrational.R1.H1
-- END Erdos269.erdos_269.variants.irrational.R1

-- BEGIN Erdos270.erdos_270.variants.monotone.R2
section

/-! The locations where a monotone order crosses successive integers restrict rational values. -/
namespace OMA.R_Erdos270_erdos_270_variants_monotone_R2
open Filter Erdos270

/-- A rational value forces a quantitative lower growth rate on the order. -/
def H1 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop → ∀ q : ℚ, series f = (q:ℝ) →
  ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ((f n : ℝ)+1) * (Real.log ((n:ℝ)+1))^2 ≤ K * (4:ℝ)^(f n)

/-- The remaining orders grow at least as fast as the rationality obstruction permits. -/
def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
  (∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ((f n : ℝ)+1) * (Real.log ((n:ℝ)+1))^2 ≤ K * (4:ℝ)^(f n)) →
  Irrational (series f)
end OMA.R_Erdos270_erdos_270_variants_monotone_R2
end
-- STEP Erdos270.erdos_270.variants.monotone.R2.H1
example : OMA.R_Erdos270_erdos_270_variants_monotone_R2.H1 := by
  unfold OMA.R_Erdos270_erdos_270_variants_monotone_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos270.erdos_270.variants.monotone.R2.H1
-- END Erdos270.erdos_270.variants.monotone.R2

-- BEGIN Erdos276.erdos_276.R1
section

-- Reduction Erdos276.erdos_276.R1 of Erdős Problem 276
-- Credit: @Oceanswave

/-!
# Two-Parameter Fibonacci Closed-Form & Prime-Set Avoidance Reduction of Erdős Problem 276

Reduces Erdős Problem 276
(`∃ a : ℕ → ℕ, IsLucasSequence a ∧ (∀ k, (a k).Composite) ∧ (∀ n > 1, ∃ k, Nat.gcd n (a k) = 1)`)
into two exact, lossless components:
1. `H1`: **Fibonacci Linear-Combination Recurrence, Explicit Factorization & Coprimality Bridge** —
   constructs the Lucas sequence `a 0 = a₀`, `a (k + 1) = a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)`
   from just two natural numbers `(a₀, a₁)`, proves `IsLucasSequence a` via `Nat.fib_add_two`,
   converts explicit factorizations `u * v = a k` (`2 ≤ u, v`) into `(a k).Composite`, and lifts
   finite prime-set avoidance on `n.primeFactors` into `Nat.gcd n (a k) = 1` for every `n > 1`.
2. `H2`: **Two-Parameter Composite Prime-Avoidance Core** — eliminates the infinite function witness
   `a : ℕ → ℕ`, `IsLucasSequence`, `Nat.Composite`, and `Nat.gcd` completely: there exist `a₀, a₁ : ℕ`
   such that `a₀` and every `a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)` admit nontrivial factorizations
   `u * v` (`2 ≤ u, v`), and every finite set `S` of primes is avoided by `a₀` or by some
   `a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)`.
-/

namespace OMA.R_Erdos276_erdos_276_R1

/-- Fibonacci linear-combination recurrence, explicit factorization, and coprimality bridge:
two initial values `(a₀, a₁)` generating composite prime-avoiding Fibonacci combinations imply
`Erdos276.erdos_276`. -/
def H1 : Prop :=
  (∃ a₀ a₁ : ℕ,
    (∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀) ∧
    (∀ k : ℕ, ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, ¬ (p ∣ a₀)) ∨
      ∃ k : ℕ, ∀ p ∈ S, ¬ (p ∣ a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)))) →
  ∃ (a : ℕ → ℕ),
    Erdos276.IsLucasSequence a ∧ (∀ k, (a k).Composite) ∧ (∀ n > 1, ∃ k, Nat.gcd n (a k) = 1)

/-- Two-parameter composite prime-avoidance core: there exist `a₀, a₁ : ℕ` such that `a₀` and
every `a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)` has a nontrivial factorization `u * v` (`2 ≤ u, v`),
and every finite set `S` of primes is avoided by at least one term of the sequence. -/
def H2 : Prop :=
  ∃ a₀ a₁ : ℕ,
    (∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀) ∧
    (∀ k : ℕ, ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, ¬ (p ∣ a₀)) ∨
      ∃ k : ℕ, ∀ p ∈ S, ¬ (p ∣ a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)))
end OMA.R_Erdos276_erdos_276_R1
end
-- STEP Erdos276.erdos_276.R1.H1
example : OMA.R_Erdos276_erdos_276_R1.H1 := by
  unfold OMA.R_Erdos276_erdos_276_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos276.erdos_276.R1.H1
-- END Erdos276.erdos_276.R1

-- BEGIN Erdos28.erdos_28.R1
section

/-! Finite obstructions for the Erdős–Turán additive basis conjecture.
The finite-problem approach appears in SIAM J. Discrete Math.,
doi:10.1137/0401016. Finite modifications also appear in the treatment
by Borwein, Choi and Chu. The counts here are ordered. Credit: @TheWaler. -/

open Filter Set AdditiveCombinatorics
open scoped Pointwise

namespace OMA.R_Erdos28_erdos_28_R1

-- For each budget there is a finite interval on which every exact
-- two-sum cover already exceeds that budget at some covered index.
def H1 : Prop :=
  ∀ g : ℕ, ∃ L : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Iic L →
    (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    ∃ n ≤ L, g < sumRep (S : Set ℕ) n

-- A single inserted element can create at most two ordered pairs per sum.
def H2 : Prop :=
  ∀ (A : Set ℕ) (a n : ℕ), sumRep (insert a A) n ≤ sumRep A n + 2

lemma finite_edit (h : H2) (A : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    sumRep ((F : Set ℕ) ∪ A) n ≤ sumRep A n + 2 * F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.coe_insert, Set.insert_union, Finset.card_insert_of_notMem ha]
    have := h ((F : Set ℕ) ∪ A) a n
    omega

lemma monotone_count {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    sumRep A n ≤ sumRep B n := by
  classical
  simp only [sumRep_def]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2.1, h hp.2.2⟩
end OMA.R_Erdos28_erdos_28_R1
end
-- STEP Erdos28.erdos_28.R1.H2
example : OMA.R_Erdos28_erdos_28_R1.H2 := by
  unfold OMA.R_Erdos28_erdos_28_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos28.erdos_28.R1.H2
-- END Erdos28.erdos_28.R1

-- BEGIN Erdos28.erdos_28.R1.H1.R2
section

/-!
# A density criterion for the remaining Erdős 28 finite obstruction

TheWaler's reduction in PR 4711 splits the Erdős–Turán conjecture into
a finite obstruction and a finite-edit bound. Claude proved the latter
for @anmolspace in PR 5250. Here the finite obstruction is approached
through a density constraint on hypothetical counterexamples.

The analytic step quantifies how frequently a bounded asymptotic basis
must have six or more ordered representations. The companion proof uses
a finite Fourier estimate; relevant antecedents include Konstantoulas
(Acta Arith. 159, 2013), Sándor (Integers 8, 2008) and Li–Zhang
(Acta Arith. 225, 2026). The remaining finite question only considers
covers maintaining the lower density at every tested scale.

Unrelated finite covers at arbitrarily large cutoffs yield one bounded
infinite basis by compactness. The fixed-prefix argument is in the
tradition of Nathanson, Generalized additive bases, König's lemma, and
the Erdős–Turán conjecture. Formalization for @anmolspace with OpenAI Codex.
-/

namespace OMA.Erdos28DensityTransfer

open Finset Filter AdditiveCombinatorics
open scoped Topology

theorem count_prefix (A B : Set ℕ) (n : ℕ)
    (agree : ∀ x ≤ n, x ∈ A ↔ x ∈ B) : sumRep A n = sumRep B n := by
  classical
  rw [sumRep_def, sumRep_def]
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp,ha,hb⟩
    have hsum : p.1+p.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact ⟨hp, (agree _ (by omega)).mp ha, (agree _ (by omega)).mp hb⟩
  · rintro ⟨hp,ha,hb⟩
    have hsum : p.1+p.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact ⟨hp, (agree _ (by omega)).mpr ha, (agree _ (by omega)).mpr hb⟩

/-- Arbitrarily long feasible prefixes at one fixed cap yield one exact
infinite basis at the same cap. The finite prefixes need not be nested. -/
theorem infinite_counterexample (g : ℕ)
    (bad : ¬ ∃ L : ℕ, ∀ S : Finset ℕ, S ⊆ Iic L →
      (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a+b=n) → ∃ n ≤ L, g < sumRep (S : Set ℕ) n) :
    ∃ A : Set ℕ, (∀ n, ∃ a∈A, ∃ b∈A, a+b=n) ∧ ∀ n, sumRep A n ≤ g := by
  classical
  push Not at bad
  choose S sub cov cap using bad
  let bits (L j : ℕ) : Bool := decide (j ∈ S L)
  obtain ⟨v,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq bits
  let A : Set ℕ := {j | v j = true}
  have pickRow (n : ℕ) : ∃ L ≥ n, ∀ j ≤ n, j ∈ A ↔ j ∈ S L := by
    have one (j : ℕ) : ∀ᶠ k in atTop, bits (φ k) j = v j := by
      have hh := tendsto_pi_nhds.mp ht j
      rw [nhds_discrete Bool] at hh
      exact tendsto_pure.mp hh
    have window : ∀ᶠ k in atTop, ∀ j ∈ Iic n, bits (φ k) j = v j :=
      (eventually_all_finset _).mpr (fun j _ => one j)
    obtain ⟨k,hkn,hw⟩ := ((eventually_ge_atTop n).and window).exists
    refine ⟨φ k,hkn.trans (hφ.id_le k),?_⟩
    intro j hj
    change v j=true ↔ _
    rw [← hw j (mem_Iic.mpr hj)]
    simp [bits]
  refine ⟨A,?_,?_⟩
  · intro n
    obtain ⟨L,hn,ha⟩ := pickRow n
    obtain ⟨a,aa,b,bb,hs⟩ := cov L n hn
    exact ⟨a,(ha _ (by omega)).mpr aa,b,(ha _ (by omega)).mpr bb,hs⟩
  · intro n
    obtain ⟨L,hn,ha⟩ := pickRow n
    rw [count_prefix A (S L : Set ℕ) n ha]
    exact cap L n hn

end OMA.Erdos28DensityTransfer

namespace OMA.R_Erdos28_erdos_28_R1_H1_R2

open AdditiveCombinatorics Finset
open scoped Pointwise

/-- Any eventually bounded asymptotic basis has a fixed positive lower
density of sums with at least six ordered representations. -/
def H1 : Prop := ∀ (A : Set ℕ), (A+A)ᶜ.Finite → ∀ g : ℕ,
    (∃ K, ∀ n≥K, sumRep A n ≤ g) →
    ∃ N₀, ∀ N≥N₀, N ≤ 1024*(g+3)^4*((range N).filter (fun n => 6 ≤ sumRep A n)).card

/-- Only finite covers that maintain the six-representation lower-density
bound at every tested scale need to be ruled out. -/
def H2 : Prop := ∀ g K : ℕ, ∃ L≥K, ∀ S : Finset ℕ, S ⊆ Iic L →
    (∀ n≤L, ∃ a∈S, ∃ b∈S, a+b=n) →
    (∀ N, K≤N → N≤L → N ≤ 1024*(g+3)^4*
      ((range N).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).card) →
    ∃ n≤L, g<sumRep (S : Set ℕ) n
end OMA.R_Erdos28_erdos_28_R1_H1_R2
end
-- STEP Erdos28.erdos_28.R1.H1.R2.H1
example : OMA.R_Erdos28_erdos_28_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos28_erdos_28_R1_H1_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos28.erdos_28.R1.H1.R2.H1
-- END Erdos28.erdos_28.R1.H1.R2

-- BEGIN Erdos28.erdos_28.R1.H1.R2.H2.R1
section

/-!
Reduce the finite density test to a uniform bound on the number of allowed
remainders in an exact additive basis formed from a quotient and a remainder.
The quotient set and the modulus may vary. The bound depends only on the
ordered representation cap. The first step is the two-carry construction.
The second step is the open factor-size bound.

The compactness and prefix comparison lemmas are from @anmolspace's
Erdős 28 density reduction in PR 6953, building on @TheWaler's PR 4711.
Research handoff by @Medrov with OpenAI Codex.
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1

open Finset AdditiveCombinatorics
open scoped Classical

/-- In base m, restricting both digits to an exact cap-g basis gives
another exact basis. There are at most two carries, each costing g². -/
def H1 : Prop := ∀ (A : Set ℕ) (g m : ℕ), 0 < m →
    (∀ n, ∃ a∈A, ∃ b∈A, a+b=n) → (∀ n, sumRep A n ≤ g) →
    let T : Set ℕ := {x | x%m∈A ∧ x/m∈A}
    (∀ n, ∃ a∈T, ∃ b∈T, a+b=n) ∧ ∀ n, sumRep T n ≤ 2*g^2

/-- For a fixed cap G, bound the number of allowed remainders in an
exact basis whose membership separates into a quotient and a remainder. -/
def H2 : Prop := ∀ G : ℕ, ∃ C : ℕ, ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ),
    0 < m → F ⊆ range m →
    let T : Set ℕ := {x | x%m∈F ∧ x/m∈B}
    (∀ n, ∃ a∈T, ∃ b∈T, a+b=n) → (∀ n, sumRep T n ≤ G) → F.card ≤ C

private theorem prefix_size (A : Set ℕ) (m : ℕ)
    (cover : ∀ n, ∃ a∈A, ∃ b∈A, a+b=n) :
    m ≤ ((range m).filter (·∈A)).card^2 := by
  classical
  let F := (range m).filter (·∈A)
  have inc : range m ⊆ (F ×ˢ F).image (fun p => p.1+p.2) := by
    intro n hn
    have small := mem_range.mp hn
    obtain ⟨a,ha,b,hb,eq⟩ := cover n
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩⟩,eq⟩
  simpa only [card_range,card_product,sq,F] using (card_le_card inc).trans card_image_le
end OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1
end
-- STEP Erdos28.erdos_28.R1.H1.R2.H2.R1.H1
example : OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos28.erdos_28.R1.H1.R2.H2.R1.H1
-- END Erdos28.erdos_28.R1.H1.R2.H2.R1

-- BEGIN Erdos287.erdos_287.R1
section

-- Reduction Erdos287.erdos_287.R1 of Erdős Problem 287: if 1 < n_1 < ... < n_k (k ≥ 2) and
-- 1/n_1 + ... + 1/n_k = 1, is the largest gap n_{i+1} - n_i at least 3?
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This is a classical slice, not progress on the conjecture itself. H1 is Erdős's 1932 theorem
-- that the largest gap is at least 2, that is, 1 is never the sum of the reciprocals of two or
-- more consecutive integers greater than 1 (the catalogue records it as
-- erdos_287.variants.gap_at_least_two). A short run sums to less than 1, and a long run
-- n, ..., m has m ≥ 2n, so a power of two lies in it and the 2-adic valuations of the harmonic
-- numbers H(m) and H(n - 1) + 1 disagree. H2, that no representation of 1 has largest gap exactly
-- 2, carries the whole open difficulty.

namespace OMA.R_Erdos287_erdos_287_R1

open Erdos287

/-- Erdős (1932): the largest gap of an Egyptian-fraction representation of 1 is at least 2. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    2 ≤ max_gap k s

/-- No Egyptian-fraction representation of 1 has largest gap exactly 2 (open). -/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    max_gap k s ≠ 2
end OMA.R_Erdos287_erdos_287_R1
end
-- STEP Erdos287.erdos_287.R1.H1
example : OMA.R_Erdos287_erdos_287_R1.H1 := by
  unfold OMA.R_Erdos287_erdos_287_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos287.erdos_287.R1.H1
-- END Erdos287.erdos_287.R1

-- BEGIN Erdos292.erdos_292.variants.martin.R1
section

/-! Martin's theorem (Denser Egyptian fractions, Acta Arith. 95 (2000)) says that the
complement B of A satisfies |B ∩ [1, x]| / x ≍ log log x / log x. The two hypotheses are its
two halves. The upper bound is the deep one: all integers except small multiples of prime
powers are the largest denominator of some Egyptian fraction for 1. The lower bound is the
other half of the paper: a multiple m p of a prime p > m * m! is never in A, by looking at the
terms divisible by p, and there are at least c x log log x / log x such integers up to x by
Chebyshev's lower bound for the number of primes. -/

namespace OMA.R_Erdos292_erdos_292_variants_martin_R1

open Filter Asymptotics

/-- Martin's upper bound: the complement of `A` has `O(x log log x / log x)` elements up to
`x`. -/
def H1 : Prop :=
  (fun x : ℕ ↦ ((Erdos292.Aᶜ ∩ Set.Icc 1 x).ncard : ℝ) / x) =O[atTop]
    (fun x : ℕ ↦ Real.log (Real.log x) / Real.log x)

/-- Martin's lower bound: the complement of `A` has at least `c x log log x / log x`
elements up to `x`. -/
def H2 : Prop :=
  (fun x : ℕ ↦ Real.log (Real.log x) / Real.log x) =O[atTop]
    (fun x : ℕ ↦ ((Erdos292.Aᶜ ∩ Set.Icc 1 x).ncard : ℝ) / x)
end OMA.R_Erdos292_erdos_292_variants_martin_R1
end
-- STEP Erdos292.erdos_292.variants.martin.R1.H1
example : OMA.R_Erdos292_erdos_292_variants_martin_R1.H1 := by
  unfold OMA.R_Erdos292_erdos_292_variants_martin_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos292.erdos_292.variants.martin.R1.H1
-- STEP Erdos292.erdos_292.variants.martin.R1.H2
example : OMA.R_Erdos292_erdos_292_variants_martin_R1.H2 := by
  unfold OMA.R_Erdos292_erdos_292_variants_martin_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos292.erdos_292.variants.martin.R1.H2
-- END Erdos292.erdos_292.variants.martin.R1

-- BEGIN Erdos297.erdos_297.variants.general.R1
section

/-! Tilt the independent subset choices by their reciprocal mass. On the fiber of rational
sum x the tilt is constant, so the combinatorial loss is exactly its probability. -/
namespace OMA.R_Erdos297_erdos_297_variants_general_R1
open Filter Real Finset Erdos297
open scoped Topology

/-- Calibration of the reciprocal mass fixes the critical parameter. -/
def H1 : Prop := ∀ x : ℚ, 0 < x → ∃! l : ℝ, massIntegral l = x

/-- Riemann-sum limit of the tilted partition function, with entropy in bits. -/
def H2 : Prop := ∀ (x : ℚ) (l : ℝ), 0 < x → massIntegral l = x →
    Tendsto (fun N : ℕ => l * x + log (∏ n ∈ Icc 1 N, (1 + exp (-l * (N : ℝ) / n))) / N) atTop
      (𝓝 (exponentOf x * log 2))

/-- Under the calibrated independent choices the exact rational fiber has subexponential cost. -/
def H3 : Prop := ∀ (x : ℚ) (l : ℝ), 0 < x → massIntegral l = x →
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, exp (-η * N) ≤ ((∑ A ∈ ((Icc 1 N).powerset.filter fun (A : Finset ℕ) => (∑ n ∈ A, (1 : ℚ) / n) = x), ∏ n ∈ A, exp (-l * N / n)) / (∏ n ∈ Icc 1 N, (1 + exp (-l * (N : ℝ) / n))))
end OMA.R_Erdos297_erdos_297_variants_general_R1
end
-- STEP Erdos297.erdos_297.variants.general.R1.H1
example : OMA.R_Erdos297_erdos_297_variants_general_R1.H1 := by
  unfold OMA.R_Erdos297_erdos_297_variants_general_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos297.erdos_297.variants.general.R1.H1
-- STEP Erdos297.erdos_297.variants.general.R1.H2
example : OMA.R_Erdos297_erdos_297_variants_general_R1.H2 := by
  unfold OMA.R_Erdos297_erdos_297_variants_general_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos297.erdos_297.variants.general.R1.H2
-- STEP Erdos297.erdos_297.variants.general.R1.H3
example : OMA.R_Erdos297_erdos_297_variants_general_R1.H3 := by
  unfold OMA.R_Erdos297_erdos_297_variants_general_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos297.erdos_297.variants.general.R1.H3
-- END Erdos297.erdos_297.variants.general.R1

-- BEGIN Erdos297.erdos_297.variants.general.R1.H3.R1
section

/-! # Passing from a sublevel count to an exact Egyptian fraction

The sublevel entropy estimate only counts sums below a fixed threshold. The
arithmetic input reserves a small complement in which each partial sum can
be completed. Restricting a subset to the dense part loses at most one bit
per deleted denominator, since the deleted trace and any completion recover
the original set. The calibrated weight is constant on every exact fiber.
This follows the entropy and absorption split in Conlon et al., arXiv:2404.16016,
Sections 2 and 4. -/

namespace OMA.R_Erdos297_erdos_297_variants_general_R1_H3_R1

open Finset Real Filter Topology Erdos297
open scoped Classical

-- A strictly smaller sublevel has almost all the exponential entropy
-- required at the calibrated tilt. A sublevel uses an inequality only.
def H1 : Prop := ∀ (x : ℚ) (l : ℝ), 0 < x → massIntegral l = x → ∀ ε > (0:ℝ),
    ∃ d : ℚ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
      exp (-ε*N) * (∏ n ∈ Icc 1 N, (1+exp (-l*(N:ℝ)/n))) ≤
      (((Icc 1 N).powerset.filter (fun A : Finset ℕ => (∑ n ∈ A, (1:ℚ)/n) ≤ x-d)).card:ℝ) *
        exp (-l*N*(x:ℝ))

-- A small set of reserved denominators can complete every eligible partial
-- sum. Taking the intersection with U recovers the partial choice exactly.
def H2 : Prop := ∀ (x d : ℚ), 0 < x → 0 < d → ∀ δ > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ U ⊆ Icc 1 N, (((Icc 1 N) \ U).card:ℝ) ≤ δ*N ∧
      ∀ A ⊆ U, (∑ n ∈ A, (1:ℚ)/n) ≤ x-d → ∃ B ⊆ Icc 1 N,
        B ∩ U = A ∧ (∑ n ∈ B, (1:ℚ)/n) = x

lemma trace_count {α : Type*} [DecidableEq α] (P U : Finset α) (F G : Finset (Finset α))
    (contained : ∀ A ∈ F, A ⊆ P) (complete : ∀ A ∈ F, ∃ B ∈ G, B ∩ U = A ∩ U) :
    F.card ≤ G.card * 2^(P \ U).card := by
  classical
  choose C good trace using complete
  let f (A : F) : G × (P \ U).powerset :=
    (⟨C A.val A.property,good A.val A.property⟩,⟨A.val \ U,mem_powerset.mpr
      (fun a h => mem_sdiff.mpr ⟨contained _ A.property (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)⟩)
  have inj : Function.Injective f := by
    intro A B eq
    have e₁ := congrArg (fun w : G × (P \ U).powerset => (w.1:Finset α)) eq
    have e₂ := congrArg (fun w : G × (P \ U).powerset => (w.2:Finset α)) eq
    change C A.val A.property = C B.val B.property at e₁
    change A.val \ U = B.val \ U at e₂
    have e₃ : A.val ∩ U = B.val ∩ U := by rw [←trace _ A.property,←trace _ B.property,e₁]
    apply Subtype.ext
    ext a
    by_cases mem : a ∈ U
    · simpa [mem] using Finset.ext_iff.mp e₃ a
    · simpa [mem] using Finset.ext_iff.mp e₂ a
  simpa using Fintype.card_le_of_injective f inj

lemma exact_weight {N : ℕ} {x : ℚ} (l : ℝ) (A : Finset ℕ) (h : ∑ n ∈ A,(1:ℚ)/n=x) :
    ∏ n ∈ A, exp (-l*(N:ℝ)/n) = exp (-l*N*(x:ℝ)) := by
  have hs : ∑ n ∈ A,(1:ℝ)/n=(x:ℝ) := by
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using congrArg (fun r : ℚ => (r:ℝ)) h
  rw [←Real.exp_sum,←hs,mul_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  ring
end OMA.R_Erdos297_erdos_297_variants_general_R1_H3_R1
end
-- STEP Erdos297.erdos_297.variants.general.R1.H3.R1.H1
example : OMA.R_Erdos297_erdos_297_variants_general_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos297_erdos_297_variants_general_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos297.erdos_297.variants.general.R1.H3.R1.H1
-- STEP Erdos297.erdos_297.variants.general.R1.H3.R1.H2
example : OMA.R_Erdos297_erdos_297_variants_general_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos297_erdos_297_variants_general_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos297.erdos_297.variants.general.R1.H3.R1.H2
-- END Erdos297.erdos_297.variants.general.R1.H3.R1

-- BEGIN Erdos298.erdos_298.variants.natural_density.R1
section

/-!
# Reduction of the natural-density variant of Erdős Problem 298

The literal natural-density reading of Erdős Problem 298 splits into Bloom's two
analytic steps (bounded-denominator extraction and repetition, cf. the merged reduction of
the upper-density variant in `Erdos299`) plus the elementary fact that positive natural
density implies positive upper density.
-/

namespace OMA.R_Erdos298_erdos_298_variants_natural_density_R1

open Filter

/-- Bounded-denominator extraction step of Bloom's unit fraction argument (arXiv:2112.03726),
in rational form. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → 0 < A.upperDensity →
    ∃ D : Finset ℕ, (∀ d ∈ D, 0 < d) ∧ ∀ N : ℕ, ∃ d ∈ D, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ A ∩ Set.Ici N ∧ ∑ n ∈ S, (1 / n : ℚ) = 1 / d

/-- A finite rational sum obtainable arbitrarily far out can be repeated any finite
number of times. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (w : ℕ → ℚ) (r : ℚ),
    (∃ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ A ∩ Set.Ici N ∧ ∑ n ∈ S, w n = r) →
    ∀ k : ℕ, ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ A ∧ ∑ n ∈ T, w n = k * r

/-- A set of positive natural density has positive upper density. -/
def H3 : Prop := ∀ (A : Set ℕ), A.HasPosDensity → 0 < A.upperDensity
end OMA.R_Erdos298_erdos_298_variants_natural_density_R1
end
-- STEP Erdos298.erdos_298.variants.natural_density.R1.H1
example : OMA.R_Erdos298_erdos_298_variants_natural_density_R1.H1 := by
  unfold OMA.R_Erdos298_erdos_298_variants_natural_density_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos298.erdos_298.variants.natural_density.R1.H1
-- STEP Erdos298.erdos_298.variants.natural_density.R1.H2
example : OMA.R_Erdos298_erdos_298_variants_natural_density_R1.H2 := by
  unfold OMA.R_Erdos298_erdos_298_variants_natural_density_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos298.erdos_298.variants.natural_density.R1.H2
-- STEP Erdos298.erdos_298.variants.natural_density.R1.H3
example : OMA.R_Erdos298_erdos_298_variants_natural_density_R1.H3 := by
  unfold OMA.R_Erdos298_erdos_298_variants_natural_density_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos298.erdos_298.variants.natural_density.R1.H3
-- END Erdos298.erdos_298.variants.natural_density.R1

-- BEGIN Erdos299.erdos_299.variants.density.R1
section

/-! Reduction of the positive upper density variant. Credit: @marcusbuffett -/
namespace OMA.R_Erdos299_erdos_299_variants_density_R1

open Filter

/-- The bounded-denominator extraction step of Bloom's unit fraction argument. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → 0 < A.upperDensity →
    ∃ D : Finset ℕ, (∀ d ∈ D, 0 < d) ∧ ∀ N : ℕ, ∃ d ∈ D, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ A ∩ Set.Ici N ∧ ∑ n ∈ S, (1 : ℝ) / n = 1 / d

/-- A finite sum obtainable arbitrarily far out can be repeated any finite number of times. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (w : ℕ → ℝ) (r : ℝ),
    (∃ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      (↑S : Set ℕ) ⊆ A ∩ Set.Ici N ∧ ∑ n ∈ S, w n = r) →
    ∀ k : ℕ, ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ A ∧ ∑ n ∈ T, w n = k * r
end OMA.R_Erdos299_erdos_299_variants_density_R1
end
-- STEP Erdos299.erdos_299.variants.density.R1.H1
example : OMA.R_Erdos299_erdos_299_variants_density_R1.H1 := by
  unfold OMA.R_Erdos299_erdos_299_variants_density_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos299.erdos_299.variants.density.R1.H1
-- STEP Erdos299.erdos_299.variants.density.R1.H2
example : OMA.R_Erdos299_erdos_299_variants_density_R1.H2 := by
  unfold OMA.R_Erdos299_erdos_299_variants_density_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos299.erdos_299.variants.density.R1.H2
-- END Erdos299.erdos_299.variants.density.R1
