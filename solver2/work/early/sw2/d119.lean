import Mathlib
import FormalConjectures.ErdosProblems.«696»
import FormalConjectures.ErdosProblems.«700»
import FormalConjectures.ErdosProblems.«704»
import FormalConjectures.ErdosProblems.«710»
import FormalConjectures.ErdosProblems.«719»
import FormalConjectures.ErdosProblems.«722»
import FormalConjectures.ErdosProblems.«723»
import FormalConjectures.ErdosProblems.«724»
import FormalConjectures.ErdosProblems.«7»
set_option maxHeartbeats 40000

-- BEGIN Erdos696.erdos_696.R2
section

/-! Erdős 696. The two inputs isolate the upper divisor-chain bound and the
lower prime-chain bound in sections 3 and 5 of David Turturean's
Normal orders of the Erdős chain functions h(n) and H(n).
For the latter, a positive proportion along a subsequence suffices. -/

namespace OMA.R_Erdos696_erdos_696_R2

open Erdos696 Filter Set

-- The finite-count union bound follows the proof in @marcusbuffett's Erdős 470 reduction.
private lemma cover_density {S A B : Set ℕ} (cover : S ⊆ A ∪ B) (x : ℕ) :
    S.partialDensity univ x ≤ A.partialDensity univ x + B.partialDensity univ x := by
  simp only [partialDensity, inter_univ, univ_inter, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : S ∩ Iio x ⊆ (A ∩ Iio x) ∪ (B ∩ Iio x) := by
    intro n hn
    obtain hA | hB := cover hn.1
    · exact Or.inl ⟨hA, hn.2⟩
    · exact Or.inr ⟨hB, hn.2⟩
  have hfin : ((A ∩ Iio x) ∪ (B ∩ Iio x)).Finite :=
    ((finite_Iio x).subset inter_subset_right).union ((finite_Iio x).subset inter_subset_right)
  exact_mod_cast (ncard_le_ncard hsub hfin).trans (ncard_union_le _ _)

def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    {n : ℕ | 2 * Real.iteratedLog n < H n}.partialDensity univ x ≤ 1 / 8

def H2 : Prop :=
  ∃ᶠ x : ℕ in atTop,
    {n : ℕ | 4 * h n < Real.iteratedLog n}.partialDensity univ x ≤ 3 / 4
end OMA.R_Erdos696_erdos_696_R2
end
-- STEP Erdos696.erdos_696.R2.H1
example : OMA.R_Erdos696_erdos_696_R2.H1 := by
  unfold OMA.R_Erdos696_erdos_696_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos696.erdos_696.R2.H1
-- STEP Erdos696.erdos_696.R2.H2
example : OMA.R_Erdos696_erdos_696_R2.H2 := by
  unfold OMA.R_Erdos696_erdos_696_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos696.erdos_696.R2.H2
-- END Erdos696.erdos_696.R2

-- BEGIN Erdos7.erdos_7.R1
section

/-!
# Repairing the holes of an incomplete odd covering system

Choose an odd period and one residue for each of its nontrivial divisors. The first
hypothesis asks for such a choice with a nonempty, sufficiently small uncovered set.
The second supplies congruence classes to cover that set. Divisibility by the fresh
prime keeps the moduli used in the two parts disjoint.
-/

namespace OMA.R_Erdos7_erdos_7_R1

open scoped Pointwise

/-- An incomplete cover with at most `h` exceptional residue classes modulo `M`. -/
def H1 : Prop :=
  ∃ (M p h : ℕ) (u : Fin h → ℕ) (r : ℕ → ℤ),
    p.Prime ∧ 3 ≤ p ∧ Odd M ∧ p.Coprime M ∧
    (p - 2) * h < (M.divisors.erase 1).card ∧
    (∃ z : ℤ, ∀ d ∈ M.divisors.erase 1, ¬ (d : ℤ) ∣ z - r d) ∧
    ∀ z : ℤ, (∃ d ∈ M.divisors.erase 1, (d : ℤ) ∣ z - r d) ∨
      ∃ i, (M : ℤ) ∣ z - (u i : ℤ)

/-- Any list of holes within the divisor budget can be covered by distinct odd
moduli divisible by the fresh prime. -/
def H2 : Prop :=
  ∀ (M p h : ℕ) (u : Fin h → ℕ), p.Prime → 3 ≤ p → Odd M → p.Coprime M →
    (p - 2) * h < (M.divisors.erase 1).card →
    ∃ S : Finset ℕ, ∃ a : ℕ → ℤ,
      (∀ d ∈ S, 1 < d ∧ Odd d ∧ p ∣ d) ∧
      ∀ z : ℤ, (∃ i, (M : ℤ) ∣ z - (u i : ℤ)) →
        ∃ d ∈ S, (d : ℤ) ∣ z - a d

/-- Congruence classes with distinct positive moduli define a strict ideal
covering system. Oddness of a modulus is exactly the required parity condition. -/
lemma integer_cover (S : Finset ℕ) (r : ℕ → ℤ)
    (valid : ∀ d ∈ S, 1 < d ∧ Odd d)
    (cover : ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - r d) :
    ∃ C : StrictCoveringSystem ℤ, ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := by
  classical
  let I : S → Ideal ℤ := fun i => Ideal.span {(i.val : ℤ)}
  have gen (i : S) : (i.val : ℤ) ∈ I i := Ideal.subset_span (Set.mem_singleton _)
  have proper (i : S) : I i ≠ ⊤ := by
    intro heq
    have hmem : (1 : ℤ) ∈ I i := by rw [heq]; trivial
    have hInt : (i.val : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hmem
    have hNat : i.val ∣ 1 := by exact_mod_cast hInt
    exact (ne_of_gt (valid i i.property).1) (Nat.dvd_one.mp hNat)
  refine ⟨{
    ι := S
    residue := fun i => r i
    moduli := I
    unionCovers := ?_
    ne_bot := ?_
    ne_top := proper
    injective_moduli := ?_
  }, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨d, hd, hdiv⟩ := cover z
    refine Set.mem_iUnion.mpr ⟨⟨d, hd⟩, ?_⟩
    refine ⟨r d, rfl, z - r d, Ideal.mem_span_singleton.mpr hdiv, ?_⟩
    change r d + (z - r d) = z
    omega
  · intro i heq
    have hmem := gen i
    rw [heq] at hmem
    have hz : (i.val : ℤ) = 0 := hmem
    have hn : i.val = 0 := by exact_mod_cast hz
    have := (valid i i.property).1
    omega
  · intro i j heq
    apply Subtype.ext
    have hi : (i.val : ℤ) ∈ I j := heq ▸ gen i
    have hj : (j.val : ℤ) ∈ I i := heq.symm ▸ gen j
    have hij : (i.val : ℤ) ∣ (j.val : ℤ) := Ideal.mem_span_singleton.mp hj
    have hji : (j.val : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp hi
    exact Nat.dvd_antisymm (by exact_mod_cast hij) (by exact_mod_cast hji)
  · intro i
    refine ⟨?_, proper i⟩
    intro hle
    have hInt : (2 : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp (hle (gen i))
    have hNat : 2 ∣ i.val := by exact_mod_cast hInt
    obtain ⟨k, hk⟩ := (valid i i.property).2
    obtain ⟨l, hl⟩ := hNat
    omega
end OMA.R_Erdos7_erdos_7_R1
end
-- STEP Erdos7.erdos_7.R1.H2
example : OMA.R_Erdos7_erdos_7_R1.H2 := by
  unfold OMA.R_Erdos7_erdos_7_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos7.erdos_7.R1.H2
-- END Erdos7.erdos_7.R1

-- BEGIN Erdos7.erdos_7.R2
section

/-!
# Two-prime disjoint hole repair for odd covering systems

Split the uncovered residue classes of an incomplete odd divisor cover into two
families modulo an odd base `M`. Using two distinct odd primes `p` and `q`
coprime to `M`, the primary holes are repaired by odd multiples of `p` not
divisible by `q`, and the secondary holes are repaired by odd multiples of `q`.
Divisibility by `p` and `q` keeps all three modulus sets pairwise disjoint.
-/

-- Credit: @LiJiaHua1024

namespace OMA.R_Erdos7_erdos_7_R2

open scoped Pointwise

/-- An incomplete odd divisor cover modulo `M` whose uncovered integers split
into two finite families of residue classes modulo `M` within divisor budgets,
together with two distinct odd primes `p` and `q` coprime to `M`. -/
def H1 : Prop :=
  ∃ (M p q h₁ h₂ : ℕ) (u : Fin h₁ → ℤ) (v : Fin h₂ → ℤ) (r : ℕ → ℤ),
    p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧
    Odd M ∧ p.Coprime M ∧ q.Coprime M ∧
    (p - 2) * h₁ < (M.divisors.erase 1).card ∧
    (q - 2) * h₂ < (M.divisors.erase 1).card ∧
    (∃ z : ℤ, ∀ d ∈ M.divisors.erase 1, ¬ (d : ℤ) ∣ z - r d) ∧
    ∀ z : ℤ,
      (∃ d ∈ M.divisors.erase 1, (d : ℤ) ∣ z - r d) ∨
      (∃ i : Fin h₁, (M : ℤ) ∣ z - u i) ∨
      (∃ j : Fin h₂, (M : ℤ) ∣ z - v j)

/-- Primary holes modulo `M` within the `p`-budget can be covered by distinct
odd moduli greater than `1` divisible by `p` and not divisible by `q`. -/
def H2 : Prop :=
  ∀ (M p q h₁ : ℕ) (u : Fin h₁ → ℤ),
    p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
    Odd M → p.Coprime M → q.Coprime M →
    (p - 2) * h₁ < (M.divisors.erase 1).card →
    ∃ S₁ : Finset ℕ, ∃ a₁ : ℕ → ℤ,
      (∀ d ∈ S₁, 1 < d ∧ Odd d ∧ p ∣ d ∧ ¬ q ∣ d) ∧
      ∀ z : ℤ, (∃ i : Fin h₁, (M : ℤ) ∣ z - u i) →
        ∃ d ∈ S₁, (d : ℤ) ∣ z - a₁ d

/-- Secondary holes modulo `M` within the `q`-budget can be covered by distinct
odd moduli greater than `1` divisible by `q`. -/
def H3 : Prop :=
  ∀ (M p q h₂ : ℕ) (v : Fin h₂ → ℤ),
    p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
    Odd M → p.Coprime M → q.Coprime M →
    (q - 2) * h₂ < (M.divisors.erase 1).card →
    ∃ S₂ : Finset ℕ, ∃ a₂ : ℕ → ℤ,
      (∀ d ∈ S₂, 1 < d ∧ Odd d ∧ q ∣ d) ∧
      ∀ z : ℤ, (∃ j : Fin h₂, (M : ℤ) ∣ z - v j) →
        ∃ d ∈ S₂, (d : ℤ) ∣ z - a₂ d

/-- Congruence classes with distinct odd positive moduli define a strict ideal
covering system avoiding `Ideal.span {2}`. -/
lemma integer_cover (S : Finset ℕ) (r : ℕ → ℤ)
    (valid : ∀ d ∈ S, 1 < d ∧ Odd d)
    (cover : ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - r d) :
    ∃ C : StrictCoveringSystem ℤ, ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := by
  classical
  let I : S → Ideal ℤ := fun i => Ideal.span {(i.val : ℤ)}
  have gen (i : S) : (i.val : ℤ) ∈ I i := Ideal.subset_span (Set.mem_singleton _)
  have proper (i : S) : I i ≠ ⊤ := by
    intro heq
    have hmem : (1 : ℤ) ∈ I i := by rw [heq]; trivial
    have hInt : (i.val : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hmem
    have hNat : i.val ∣ 1 := by exact_mod_cast hInt
    exact (ne_of_gt (valid i i.property).1) (Nat.dvd_one.mp hNat)
  refine ⟨{
    ι := S
    residue := fun i => r i
    moduli := I
    unionCovers := ?_
    ne_bot := ?_
    ne_top := proper
    injective_moduli := ?_
  }, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨d, hd, hdiv⟩ := cover z
    refine Set.mem_iUnion.mpr ⟨⟨d, hd⟩, ?_⟩
    refine ⟨r d, rfl, z - r d, Ideal.mem_span_singleton.mpr hdiv, ?_⟩
    change r d + (z - r d) = z
    omega
  · intro i heq
    have hmem := gen i
    rw [heq] at hmem
    have hz : (i.val : ℤ) = 0 := hmem
    have hn : i.val = 0 := by exact_mod_cast hz
    have := (valid i i.property).1
    omega
  · intro i j heq
    apply Subtype.ext
    have hi : (i.val : ℤ) ∈ I j := heq ▸ gen i
    have hj : (j.val : ℤ) ∈ I i := heq.symm ▸ gen j
    have hij : (i.val : ℤ) ∣ (j.val : ℤ) := Ideal.mem_span_singleton.mp hj
    have hji : (j.val : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp hi
    exact Nat.dvd_antisymm (by exact_mod_cast hij) (by exact_mod_cast hji)
  · intro i
    refine ⟨?_, proper i⟩
    intro hle
    have hInt : (2 : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp (hle (gen i))
    have hNat : 2 ∣ i.val := by exact_mod_cast hInt
    obtain ⟨k, hk⟩ := (valid i i.property).2
    obtain ⟨l, hl⟩ := hNat
    omega
end OMA.R_Erdos7_erdos_7_R2
end
-- STEP Erdos7.erdos_7.R2.H2
example : OMA.R_Erdos7_erdos_7_R2.H2 := by
  unfold OMA.R_Erdos7_erdos_7_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos7.erdos_7.R2.H2
-- STEP Erdos7.erdos_7.R2.H3
example : OMA.R_Erdos7_erdos_7_R2.H3 := by
  unfold OMA.R_Erdos7_erdos_7_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos7.erdos_7.R2.H3
-- END Erdos7.erdos_7.R2

-- BEGIN Erdos700.erdos_700.parts.ii.R1
section

-- Reduction Erdos700.erdos_700.parts.ii.R1 of Erdős Problem 700 — ii
-- Credit: @implicitall
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Strategy (A. Tresmontant's elementary argument, verified at erdosproblemaday.com/day/700):
-- H1 is the Lucas-digit lemma for close prime triples with increasing gaps,
-- H2 is the existence of infinitely many such triples (Chebyshev plus pigeonhole).

namespace OMA.R_Erdos700_erdos_700_parts_ii_R1

/-- For primes `p < q < r` with increasing gaps `q - p < r - q` and `2 (r - p)^2 < p`,
the product `n = p q r` satisfies `f n > sqrt n`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r → q - p < r - q →
    2 * (r - p) ^ 2 < p → Erdos700.f (p * q * r) ^ 2 > p * q * r

/-- There are arbitrarily large prime triples `p < q < r` with increasing gaps and
`2 (r - p)^2 < p`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p q r : ℕ, N < p ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
    q - p < r - q ∧ 2 * (r - p) ^ 2 < p
end OMA.R_Erdos700_erdos_700_parts_ii_R1
end
-- STEP Erdos700.erdos_700.parts.ii.R1.H1
example : OMA.R_Erdos700_erdos_700_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos700_erdos_700_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos700.erdos_700.parts.ii.R1.H1
-- STEP Erdos700.erdos_700.parts.ii.R1.H2
example : OMA.R_Erdos700_erdos_700_parts_ii_R1.H2 := by
  unfold OMA.R_Erdos700_erdos_700_parts_ii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos700.erdos_700.parts.ii.R1.H2
-- END Erdos700.erdos_700.parts.ii.R1

-- BEGIN Erdos704.erdos_704.parts.ii.R1
section

-- Reduction Erdos704.erdos_704.parts.ii.R1 of Erdős Problem 704 (Part ii)
-- Credit: @Oceanswave

/-!
# Finite Cube-Coloring & Logarithmic Growth-Rate Reduction of Erdős Problem 704 (Part ii)

Reduces Erdős Problem 704(ii) (`∃ L, Tendsto (fun n => χ(G_n)^(1/n)) atTop (𝓝 L)`, where `G_n` is
the unit-distance graph on `ℝ^n`) into two exact, lossless components:
1. `H1`: **Explicit Cube-Coloring Finiteness, `χ(G_n) ≥ 2` & Exponential-Continuity Bridge** —
   constructs an explicit proper coloring of `unitDistanceGraph n` with `(2 * n + 3) ^ n` colors
   via scaled `Int.floor` mod `2 * n + 3` (proving `chromaticNumber ≠ ⊤`), exhibits a unit edge
   for `n ≥ 1` (proving `2 ≤ χ(G_n).toNat`), and transfers convergence of the logarithmic growth
   rate `log χ(G_n) / n → α` to `χ(G_n)^(1/n) → exp α`.
2. `H2`: **Logarithmic Growth-Rate Convergence Core** — existence of `α : ℝ` such that
   `Real.log ((unitDistanceGraph n).chromaticNumber.toNat : ℝ) / n → α` as `n → ∞`.
-/

namespace OMA.R_Erdos704_erdos_704_parts_ii_R1

open Filter
open scoped Topology Classical

/-- Explicit cube-coloring finiteness, `χ(G_n) ≥ 2`, and exponential-continuity bridge: convergence
of the logarithmic growth rate `Real.log (χ(G_n).toNat) / n` implies `Erdos704.erdos_704.parts.ii`. -/
def H1 : Prop :=
  (∃ α : ℝ, Tendsto
    (fun n : ℕ => Real.log ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) / (n : ℝ))
    atTop (𝓝 α)) →
  ∃ L : ℝ, Tendsto
    (fun n : ℕ => ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) ^ (1 / (n : ℝ)))
    atTop (𝓝 L)

/-- Logarithmic growth-rate convergence core: there exists `α : ℝ` such that
`Real.log ((unitDistanceGraph n).chromaticNumber.toNat) / n → α` as `n → ∞`. -/
def H2 : Prop :=
  ∃ α : ℝ, Tendsto
    (fun n : ℕ => Real.log ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) / (n : ℝ))
    atTop (𝓝 α)
end OMA.R_Erdos704_erdos_704_parts_ii_R1
end
-- STEP Erdos704.erdos_704.parts.ii.R1.H1
example : OMA.R_Erdos704_erdos_704_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos704_erdos_704_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos704.erdos_704.parts.ii.R1.H1
-- END Erdos704.erdos_704.parts.ii.R1

-- BEGIN Erdos704.erdos_704.variants.larman_rogers.R1
section

/-! Separate the geometric construction of a large independent set on a finite
periodic grid from the covering estimate for translates in a finite group.
The strategy follows Prosanov, https://arxiv.org/abs/1610.02846. -/

-- Reduction Erdos704.erdos_704.variants.larman_rogers.R1 of Erdős Problem 704 — larman rogers
-- Credit: @dk8827
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos704_erdos_704_variants_larman_rogers_R1

open Filter Erdos704 SimpleGraph
open scoped Topology

/-- A discretization in which every translate of the same large set lifts to a
unit-distance-free set. The logarithm bounds the size of the discretization. -/
def H1 : Prop :=
  ∀ D > (3 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A)
      (project : EuclideanSpace ℝ (Fin n) → A) (S : Finset A),
      S.Nonempty ∧
      Real.log (Fintype.card A : ℝ) ≤ (n : ℝ) ^ 3 ∧
      (Fintype.card A : ℝ) / S.card ≤ D ^ n ∧
      ∀ (t : A) (x y : EuclideanSpace ℝ (Fin n)),
        project x - t ∈ S → project y - t ∈ S → dist x y ≠ 1

/-- A finite-group covering bound with the usual logarithmic loss. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (S : Finset A), S.Nonempty →
    ∃ T : Finset A,
      (T.card : ℝ) ≤
        1 + (1 + Real.log (Fintype.card A : ℝ)) * ((Fintype.card A : ℝ) / S.card) ∧
      ∀ x : A, ∃ t ∈ T, x - t ∈ S

lemma polynomial_le_exponential {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, 2 + (n : ℝ) ^ 3 ≤ b ^ n := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hb
  have h3 := tendsto_pow_const_div_const_pow_of_one_lt 3 hb
  have hconst := h0.const_mul (2 : ℝ)
  have hlim : Tendsto (fun n : ℕ => (2 + (n : ℝ) ^ 3) / b ^ n) atTop (𝓝 0) := by
    simpa only [pow_zero, ← mul_div_assoc, mul_one, mul_zero, ← add_div, add_zero] using
      hconst.add h3
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  have h := (div_lt_iff₀ (pow_pos (by linarith : 0 < b) n)).mp hn
  simpa only [one_mul] using h.le
end OMA.R_Erdos704_erdos_704_variants_larman_rogers_R1
end
-- STEP Erdos704.erdos_704.variants.larman_rogers.R1.H1
example : OMA.R_Erdos704_erdos_704_variants_larman_rogers_R1.H1 := by
  unfold OMA.R_Erdos704_erdos_704_variants_larman_rogers_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos704.erdos_704.variants.larman_rogers.R1.H1
-- STEP Erdos704.erdos_704.variants.larman_rogers.R1.H2
example : OMA.R_Erdos704_erdos_704_variants_larman_rogers_R1.H2 := by
  unfold OMA.R_Erdos704_erdos_704_variants_larman_rogers_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos704.erdos_704.variants.larman_rogers.R1.H2
-- END Erdos704.erdos_704.variants.larman_rogers.R1

-- BEGIN Erdos710.erdos_710.variants.lower_bound.R1
section

/-! Erdős and Pomerance, Matching the natural numbers up to n with distinct
multiples in another interval (1980), Section 2. A shortage of smooth
multiples near a sparse sequence of endpoints obstructs a matching.
Restricting a matching to indices divisible by k transfers this obstruction
to every large n. The endpoint B below counts from zero, whereas f measures
an interval length. -/
namespace OMA.R_Erdos710_erdos_710_variants_lower_bound_R1

open Finset Filter Real Erdos710
open scoped Topology

/-- Sparse smooth-number windows from the de Bruijn estimate and the concave
majorant argument of Lemma 2. The witness size m is small compared with n. -/
def H1 : Prop := ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n : ℕ in atTop,
  ∃ m y B : ℕ, 0 < m ∧ (m:ℝ) ≤ η*n ∧
    (1-η)*(2/√(exp 1))*m*√(log n / log (log n)) ≤ B ∧
    ((Ioc m B).filter (· ∈ Nat.smoothNumbers y)).card <
    ((Icc 1 m).filter (fun d => d ∈ Nat.smoothNumbers y ∧ B < d*y)).card

/-- A matching below B would inject the smooth sources into the smooth
targets: each complementary factor is less than y. -/
def H2 : Prop := ∀ m y B : ℕ, ((Ioc m B).filter (· ∈ Nat.smoothNumbers y)).card <
    ((Icc 1 m).filter (fun d => d ∈ Nat.smoothNumbers y ∧ B < d*y)).card → B ≤ m + f m

/-- Restriction to the indices k, 2k, ..., mk, followed by division by k.
The allowance 2n accounts for the two endpoints and rounding. -/
def H3 : Prop := ∀ n m k : ℕ, 0 < m → 0 < k → k*m ≤ n → k*f m ≤ f n + 2*n

private lemma scale_top : Tendsto (fun n : ℕ => √(log n/log (log n))) atTop atTop := by
  have h : Tendsto (fun x : ℝ => log x/x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (log_pos hx) (by linarith)
  have ht := Real.tendsto_sqrt_atTop.comp (h.inv_tendsto_nhdsGT_zero.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  simpa [Function.comp_def,inv_div] using ht
end OMA.R_Erdos710_erdos_710_variants_lower_bound_R1
end
-- STEP Erdos710.erdos_710.variants.lower_bound.R1.H2
example : OMA.R_Erdos710_erdos_710_variants_lower_bound_R1.H2 := by
  unfold OMA.R_Erdos710_erdos_710_variants_lower_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos710.erdos_710.variants.lower_bound.R1.H2
-- STEP Erdos710.erdos_710.variants.lower_bound.R1.H3
example : OMA.R_Erdos710_erdos_710_variants_lower_bound_R1.H3 := by
  unfold OMA.R_Erdos710_erdos_710_variants_lower_bound_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos710.erdos_710.variants.lower_bound.R1.H3
-- END Erdos710.erdos_710.variants.lower_bound.R1

-- BEGIN Erdos719.erdos_719.R1
section

-- Reduction Erdos719.erdos_719.R1 of Erdős Problem 719
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch: split the statement by the uniformity r.
-- * H1 (r = 2, graphs): every graph on n vertices is an edge-disjoint union of at most
--   ex(n; K_3) = floor(n^2/4) edges and triangles. This is the theorem of Erdős, Goodman
--   and Pósa (Canad. J. Math. 1966, The representation of a graph by set intersections),
--   which is not yet in Mathlib.
-- * H2 (r ≥ 3): the open hypergraph case.
-- The statements for different r are independent (no case implies another), and main is a
-- case split r = 2 or r ≥ 3. No computer search was used.

namespace OMA.R_Erdos719_erdos_719_R1

/-- The graph case `r = 2` (Erdős–Goodman–Pósa). -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 2 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 2 (2 + 1)

/-- The hypergraph case `r ≥ 3`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)
end OMA.R_Erdos719_erdos_719_R1
end
-- STEP Erdos719.erdos_719.R1.H1
example : OMA.R_Erdos719_erdos_719_R1.H1 := by
  unfold OMA.R_Erdos719_erdos_719_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos719.erdos_719.R1.H1
-- END Erdos719.erdos_719.R1

-- BEGIN Erdos722.erdos_722.R1
section

/-!
# Erdős 722: separate absorption components from the final design assembly

Keevash's existence proof has a clean high-level interface.  The deep construction
produces, for every large admissible order, an integral omni-absorber together with a
covering decomposition whose leave lies in the reserve.  The remaining endgame is
deterministic: integral divisibility of the complete host plus those components yields
the Steiner system.  Rank one is the elementary equipartition case.
-/

open Filter Finset

namespace OMA.R_Erdos722_erdos_722_R1

/-- Deep construction input: for every rank at least two, all sufficiently large
admissible orders have integral absorption components. -/
def H1 : Prop :=
  ∀ k r : ℕ, 1 < r → r < k →
    ∃ n₀ : ℕ, k + r ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
      (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
        let U : ℕ → Finset (Finset (Fin n)) := fun t ↦
          (Finset.univ : Finset (Fin n)).powersetCard t
        let ID : Finset (Finset (Fin n)) → Prop := fun host ↦
          ∃ φ : Finset (Fin n) → ℤ, ∀ A ∈ U r,
            (∑ B ∈ U k, if A ⊆ B then φ B else 0) =
              if A ∈ host then 1 else 0
        let BD : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop :=
          fun host blocks ↦ (∀ B ∈ blocks, B.card = k) ∧
            (∀ B ∈ blocks, B.powersetCard r ⊆ host) ∧
            ∀ A ∈ host,
              (blocks.filter fun B ↦ A ∈ B.powersetCard r).card = 1
        ∃ a R c u : Finset (Finset (Fin n)),
          a ⊆ U r ∧ R ⊆ U r ∧ Disjoint a R ∧ ID a ∧
          (∀ L : Finset (Finset (Fin n)), L ⊆ R → ID L →
            ∃ b : Finset (Finset (Fin n)), BD (a ∪ L) b) ∧
          BD c u ∧ c ⊆ U r \ a ∧ (U r \ a) \ c ⊆ R

/-- Deterministic absorption endgame: integral divisibility of the complete host
plus absorption components yields the desired block design. -/
def H2 : Prop :=
  ∀ n k r : ℕ, r ≤ k →
    let U : ℕ → Finset (Finset (Fin n)) := fun t ↦
      (Finset.univ : Finset (Fin n)).powersetCard t
    let ID : Finset (Finset (Fin n)) → Prop := fun host ↦
      ∃ φ : Finset (Fin n) → ℤ, ∀ A ∈ U r,
        (∑ B ∈ U k, if A ⊆ B then φ B else 0) =
          if A ∈ host then 1 else 0
    let BD : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop :=
      fun host blocks ↦ (∀ B ∈ blocks, B.card = k) ∧
        (∀ B ∈ blocks, B.powersetCard r ⊆ host) ∧
        ∀ A ∈ host,
          (blocks.filter fun B ↦ A ∈ B.powersetCard r).card = 1
    ID (U r) →
    (∃ a R c u : Finset (Finset (Fin n)),
      a ⊆ U r ∧ R ⊆ U r ∧ Disjoint a R ∧ ID a ∧
      (∀ L : Finset (Finset (Fin n)), L ⊆ R → ID L →
        ∃ b : Finset (Finset (Fin n)), BD (a ∪ L) b) ∧
      BD c u ∧ c ⊆ U r \ a ∧ (U r \ a) \ c ⊆ R) →
    ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign r k

/-- Integral lattice input: the standard divisibility conditions imply integral
decomposability of the complete uniform host once there is enough room. -/
def H3 : Prop :=
  ∀ n k r : ℕ, r ≤ k → k + r ≤ n →
    (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
    let U : ℕ → Finset (Finset (Fin n)) := fun t ↦
      (Finset.univ : Finset (Fin n)).powersetCard t
    ∃ φ : Finset (Fin n) → ℤ, ∀ A ∈ U r,
      (∑ B ∈ U k, if A ⊆ B then φ B else 0) =
        if A ∈ U r then 1 else 0

/-- Elementary rank-one input: admissible rank-one orders have an equipartition
into blocks of size `k`. -/
def H4 : Prop :=
  ∀ n k : ℕ, 0 < k → k ≤ n →
    (∀ i < 1, (k - i).choose (1 - i) ∣ (n - i).choose (1 - i)) →
    ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign 1 k
end OMA.R_Erdos722_erdos_722_R1
end
-- STEP Erdos722.erdos_722.R1.H2
example : OMA.R_Erdos722_erdos_722_R1.H2 := by
  unfold OMA.R_Erdos722_erdos_722_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos722.erdos_722.R1.H2
-- STEP Erdos722.erdos_722.R1.H3
example : OMA.R_Erdos722_erdos_722_R1.H3 := by
  unfold OMA.R_Erdos722_erdos_722_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos722.erdos_722.R1.H3
-- STEP Erdos722.erdos_722.R1.H4
example : OMA.R_Erdos722_erdos_722_R1.H4 := by
  unfold OMA.R_Erdos722_erdos_722_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos722.erdos_722.R1.H4
-- END Erdos722.erdos_722.R1

-- BEGIN Erdos723.erdos_723.variants.eq_12.R1
section

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R1

open Configuration

-- Find an intersecting partial plane, fourteen lines short of a full plane.
def H1 : Prop :=
  ∃ S : Finset (Finset (Fin 157)), S.card = 143 ∧ (∀ b ∈ S, b.card = 13) ∧
    ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

-- One-line extension, a consequence of Metsch's embedding bound n² − n/6.
def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), 143 ≤ S.card → S.card < 157 →
    (∀ b ∈ S, b.card = 13) → (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = S.card + 1 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

lemma third_point (s : Finset (Fin 157)) (hs : s.card = 13) (a b : Fin 157) :
    ∃ x ∈ s, x ≠ a ∧ x ≠ b := by
  classical
  by_contra hn
  have sub : s ⊆ {a, b} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    exact hn ⟨x, hx, h⟩
  have hle := Finset.card_le_card sub
  have hpair : ({a, b} : Finset (Fin 157)).card ≤ 2 := by
    by_cases h : a = b <;> simp [h]
  omega

lemma plane_of_blocks (B : Fin 157 → Finset (Fin 157)) (size : ∀ i, (B i).card = 13)
    (meet : ∀ i j, i ≠ j → ∃! x, x ∈ B i ∧ x ∈ B j) :
    type_of% @Erdos723.erdos_723.variants.eq_12 := by
  classical
  letI : Membership (Fin 157) (Fin 157) := ⟨fun l p => p ∈ B l⟩
  have outside (i j : Fin 157) : ∃ p, p ∉ B i ∧ p ∉ B j := by
    by_contra hn
    have sub : Finset.univ ⊆ B i ∪ B j := by
      intro p _
      simp only [Finset.mem_union]
      by_contra! hh
      exact hn ⟨p, hh⟩
    have hle := Finset.card_le_card sub
    have hu := Finset.card_union_le (B i) (B j)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    rw [size, size] at hu
    omega
  have misses (p : Fin 157) : ∃ i, p ∉ B i := by
    by_contra! hall
    choose f hf using fun i => third_point (B i) (size i) p p
    have inj : Function.Injective f := by
      intro i j h
      by_contra hij
      exact (hf i).2.1 ((meet i j hij).unique ⟨(hf i).1, h ▸ (hf j).1⟩ ⟨hall i, hall j⟩)
    obtain ⟨i, hi⟩ := (Finite.surjective_of_injective inj) p
    exact (hf i).2.1 hi
  letI : HasPoints (Fin 157) (Fin 157) := {
    exists_point := fun l => (outside l l).imp fun _ h => h.1
    exists_line := misses
    eq_or_eq := by
      intro p q l m hpl hql hpm hqm
      by_cases h : l = m
      · exact Or.inr h
      · exact Or.inl ((meet l m h).unique ⟨hpl, hpm⟩ ⟨hql, hqm⟩)
    mkPoint := fun {l m} h => (meet l m h).choose
    mkPoint_ax := fun {l m} h => (meet l m h).choose_spec.1 }
  letI := HasPoints.hasLines (P := Fin 157) (L := Fin 157) rfl
  obtain ⟨p, hp, _⟩ := meet 0 1 (by decide)
  obtain ⟨l, hl⟩ := misses p
  have hl0 : l ≠ 0 := by rintro rfl; exact hl hp.1
  obtain ⟨z, hz, _⟩ := meet l 0 hl0
  obtain ⟨q, hq, hqz, hqp⟩ := third_point (B 0) (size 0) z p
  obtain ⟨u, hu⟩ := outside 0 1
  letI pp : ProjectivePlane (Fin 157) (Fin 157) :=
    { (inferInstance : HasPoints (Fin 157) (Fin 157)),
      (inferInstance : HasLines (Fin 157) (Fin 157)) with
      exists_config := ⟨u, p, q, l, 0, 1, hu.1, hu.2, hl, hp.1, hp.2,
        fun h => hqz ((meet l 0 hl0).unique ⟨h, hq⟩ hz), hq,
        fun h => hqp ((meet 0 1 (by decide)).unique ⟨hq, h⟩ hp)⟩ }
  refine ⟨Fin 157, Fin 157, inferInstance, inferInstance, inferInstance, pp, ?_⟩
  have hc := ProjectivePlane.pointCount_eq (Fin 157) (0 : Fin 157)
  have hk : pointCount (Fin 157) (0 : Fin 157) = 13 := by
    change Nat.card {p : Fin 157 // p ∈ B 0} = 13
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using size 0
  change ProjectivePlane.order (Fin 157) (Fin 157) = 12
  omega
end OMA.R_Erdos723_erdos_723_variants_eq_12_R1
end
-- STEP Erdos723.erdos_723.variants.eq_12.R1.H2
example : OMA.R_Erdos723_erdos_723_variants_eq_12_R1.H2 := by
  unfold OMA.R_Erdos723_erdos_723_variants_eq_12_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos723.erdos_723.variants.eq_12.R1.H2
-- END Erdos723.erdos_723.variants.eq_12.R1

-- BEGIN Erdos724.erdos_724.variants.bose_parker_shrikhande.R1
section

-- Reduction Erdos724.erdos_724.variants.bose_parker_shrikhande.R1 of Erdős Problem 724 — bose parker shrikhande
-- Credit: @luciusacarr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Two orthogonal Latin squares of every order `n ≥ 7`, split by `n mod 4`

* `H1`: odd orders. The squares `i + j` and `i + 2j` (mod `n`) are orthogonal when `n` is odd.
* `H2`: orders divisible by `4` (MacNeish-type products of finite-field constructions).
* `H3`: orders `n ≡ 2 (mod 4)`, `n ≥ 10`: the theorem of Bose, Parker and Shrikhande proper.
-/

namespace OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1

open Erdos724 Finset

/-- Odd orders `n ≥ 3` have a pair of orthogonal Latin squares. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → ∃ L M : LatinSquare n, L ≠ M ∧ IsOrthogonal L M

/-- Orders divisible by `4` have a pair of orthogonal Latin squares. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ∣ n → 4 ≤ n → ∃ L M : LatinSquare n, L ≠ M ∧ IsOrthogonal L M

/-- Orders `n ≡ 2 (mod 4)` with `n ≥ 10` have a pair of orthogonal Latin squares. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 4 = 2 → 10 ≤ n → ∃ L M : LatinSquare n, L ≠ M ∧ IsOrthogonal L M

lemma two_le_maxMOLS {n : ℕ} (h : ∃ L M : LatinSquare n, L ≠ M ∧ IsOrthogonal L M) :
    2 ≤ maxMOLS n := by
  classical
  obtain ⟨L, M, hne, hLM⟩ := h
  refine le_csSup ⟨Fintype.card (LatinSquare n), ?_⟩ ⟨{L, M}, card_pair hne, ?_⟩
  · rintro k ⟨S, rfl, -⟩
    exact card_le_univ S
  · rw [coe_pair, Set.pairwise_pair]
    exact fun _ ↦ ⟨hLM, fun p q hpq ↦ hLM (congrArg Prod.swap hpq)⟩
end OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1
end
-- STEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H1
example : OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1.H1 := by
  unfold OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H1
-- STEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H2
example : OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1.H2 := by
  unfold OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H2
-- STEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3
example : OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1.H3 := by
  unfold OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3
-- END Erdos724.erdos_724.variants.bose_parker_shrikhande.R1

-- BEGIN Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1
section

/-! Factor the odd part to reduce to doubled primes and order eighteen. -/

-- Credit: @marcusbuffett
namespace OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1

open Erdos724

/-- Doubled primes other than two and three. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
  ∃ L M : LatinSquare (2*p), L ≠ M ∧ IsOrthogonal L M

/-- The base order when the odd part is a power of three. -/
def H2 : Prop := ∃ L M : LatinSquare 18, L ≠ M ∧ IsOrthogonal L M

/-- The direct product with a pair of orthogonal squares of odd order. -/
def H3 : Prop := ∀ a b : ℕ, Odd b → 3 ≤ b →
  (∃ L M : LatinSquare a, L ≠ M ∧ IsOrthogonal L M) →
  ∃ L M : LatinSquare (a*b), L ≠ M ∧ IsOrthogonal L M
end OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1
end
-- STEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1.H1
example : OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1.H1
-- STEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1.H2
example : OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1.H2
-- STEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1.H3
example : OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1_H3_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1.H3
-- END Erdos724.erdos_724.variants.bose_parker_shrikhande.R1.H3.R1
