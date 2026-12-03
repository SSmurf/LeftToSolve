import Mathlib
import FormalConjectures.ErdosProblems.«186»
import FormalConjectures.ErdosProblems.«18»
import FormalConjectures.ErdosProblems.«197»
import FormalConjectures.ErdosProblems.«207»
import FormalConjectures.ErdosProblems.«208»
import FormalConjectures.ErdosProblems.«210»
import FormalConjectures.ErdosProblems.«213»
import FormalConjectures.ErdosProblems.«218»
import FormalConjectures.ErdosProblems.«21»
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option maxHeartbeats 40000

-- BEGIN Erdos18.erdos_18a.R1
section

/-!
# A dyadic-representation reduction for Erdős 18(a)

Credit: @saientropy. The mathematical method is due to Howe, Huffman,
Kohlmeyer and Kruer and their credited predecessors. The three separate
tasks are dense residue support, exact integer lifting, and factorial radix.
The reduction and its glue lemmas are independently written.
-/

namespace OMA.R_Erdos18_erdos_18a_R1

open Filter

/-- A dense set of dyadic residues has short, low representatives. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ B : Finset (ZMod (2 ^ k)),
    2 ^ k < 2 * B.card ∧ ∀ y ∈ B, ∃ S : List ℕ,
      (∀ d ∈ S, d ∣ (36 * k).factorial) ∧ S.length ≤ (Nat.log 2 k + 1) ^ 5 ∧
      S.sum ≤ 2 ^ (3 * k) ∧ (S.sum : ZMod (2 ^ k)) = y

/-- Short representatives of every dyadic residue give exact representations
for bounded integers by distinct divisors of a single factorial. -/
def H2 : Prop :=
  (∀ᶠ k : ℕ in atTop, ∀ x : ZMod (2 ^ k), ∃ S : List ℕ,
    (∀ d ∈ S, d ∣ (36 * k).factorial) ∧ S.length ≤ 2 * (Nat.log 2 k + 1) ^ 5 ∧
    S.sum ≤ 2 * 2 ^ (3 * k) ∧ (S.sum : ZMod (2 ^ k)) = x) →
  ∃ C : ℕ, ∀ᶠ T : ℕ in atTop, ∀ R : ℕ, R < 2 ^ T → ∃ D : Finset ℕ,
    D ⊆ (4 * T).factorial.divisors ∧ D.sum id = R ∧ D.card ≤ C * (Nat.log 2 T + 1) ^ 6

/-- A factorial radix extends the short representations for ordinary bit
length to a uniform bound for every target up to a factorial. -/
def H3 : Prop :=
  (∃ C : ℕ, ∀ᶠ T : ℕ in atTop, ∀ R : ℕ, R < 2 ^ T → ∃ D : Finset ℕ,
    D ⊆ (4 * T).factorial.divisors ∧ D.sum id = R ∧ D.card ≤ C * (Nat.log 2 T + 1) ^ 6) →
  ∀ᶠ n : ℕ in atTop, ∃ K : ℕ,
    (K : ℝ) < (Real.log (Real.log (n.factorial : ℝ))) ^ (9 : ℝ) ∧
    ∀ R : ℕ, 1 ≤ R → R ≤ n.factorial → ∃ D : Finset ℕ,
      D ⊆ n.factorial.divisors ∧ D.sum id = R ∧ D.card ≤ K

lemma sum_of_dense {α : Type*} [AddCommGroup α] [Fintype α] (B : Finset α)
    (h : Fintype.card α < 2 * B.card) (x : α) :
    ∃ y ∈ B, ∃ z ∈ B, y + z = x := by
  classical
  let f : α → α := fun z => x - z
  have inj : Function.Injective f := by
    intro z z' he
    simpa [f] using he
  have hs : (Finset.univ : Finset α).card < B.card + (B.image f).card := by
    rw [Finset.card_univ, Finset.card_image_of_injective _ inj, ← two_mul]
    exact h
  obtain ⟨y,hy⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ B) (Finset.subset_univ (B.image f)) hs
  obtain ⟨hyB,hyF⟩ := Finset.mem_inter.mp hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hyF
  exact ⟨f z,hyB,z,hz,sub_add_cancel x z⟩

lemma uniform_bound {m K : ℕ}
    (h : ∀ R : ℕ, 1 ≤ R → R ≤ m → ∃ D : Finset ℕ,
      D ⊆ m.divisors ∧ D.sum id = R ∧ D.card ≤ K) :
    Erdos18.practicalH m ≤ K := by
  unfold Erdos18.practicalH
  apply Finset.sup_le
  intro R hR
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hR
  obtain ⟨D,hsub,hd,hcard⟩ := h R lo hi
  apply le_trans (Nat.sInf_le (m := D.card) ?_) hcard
  refine ⟨D,hsub,rfl,D,?_,?_⟩
  · exact Set.Subset.rfl
  · exact hd.symm
end OMA.R_Erdos18_erdos_18a_R1
end
-- STEP Erdos18.erdos_18a.R1.H1
example : OMA.R_Erdos18_erdos_18a_R1.H1 := by
  unfold OMA.R_Erdos18_erdos_18a_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos18.erdos_18a.R1.H1
-- STEP Erdos18.erdos_18a.R1.H2
example : OMA.R_Erdos18_erdos_18a_R1.H2 := by
  unfold OMA.R_Erdos18_erdos_18a_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos18.erdos_18a.R1.H2
-- STEP Erdos18.erdos_18a.R1.H3
example : OMA.R_Erdos18_erdos_18a_R1.H3 := by
  unfold OMA.R_Erdos18_erdos_18a_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos18.erdos_18a.R1.H3
-- END Erdos18.erdos_18a.R1

-- BEGIN Erdos18.erdos_18b.R1
section

-- Reduction Erdos18.erdos_18b.R1 of Erdős Problem 18b
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ divisor-sum cardinality reduction of Erdős Problem 18b

By `Finset.exists_mem_eq_sup` on the nonempty interval `[1, n!]` and direct unpacking of `subsetSums`,
`practicalH (n!) ^ k < n` holds whenever every `m ∈ [1, n!]` is the sum of a finite set `B` of
divisors of `n!` satisfying `B.card ^ k < n`. Quantifying over integer exponents `k ≥ 1`
(corresponding to `ε = 1 / k`) eliminates `practicalH`, `Finset.sup`, `sInf`, `subsetSums`,
`Real.rpow`, `ℝ`, and `Filter.atTop` losslessly.
-/

namespace OMA.R_Erdos18_erdos_18b_R1

/-- Bridge: `Finset.sup`/`sInf`/`subsetSums` elimination and `ε = 1 / k` power comparison reduce
`practicalH (n!) < n ^ ε` to pure-`ℕ` divisor-subset sums of cardinality `B.card ^ k < n`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ^ k < n) →
  ∀ ε : ℝ, 0 < ε → Filter.Eventually (fun n : ℕ => (Erdos18.practicalH n.factorial : ℝ) < (n : ℝ) ^ ε) Filter.atTop

/-- Open core: for every `k ≥ 1`, for all sufficiently large `n`, every integer `1 ≤ m ≤ n!` is a
sum of distinct divisors `B` of `n!` with `B.card ^ k < n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ^ k < n
end OMA.R_Erdos18_erdos_18b_R1
end
-- STEP Erdos18.erdos_18b.R1.H1
example : OMA.R_Erdos18_erdos_18b_R1.H1 := by
  unfold OMA.R_Erdos18_erdos_18b_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos18.erdos_18b.R1.H1
-- END Erdos18.erdos_18b.R1

-- BEGIN Erdos18.erdos_18c.R1
section

-- Reduction Erdos18.erdos_18c.R1 of Erdős Problem 18c
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ binary-logarithm divisor-sum reduction of Erdős Problem 18c

Using `2 ^ (Nat.log 2 n) ≤ n` and `Real.log 2 > 1 / 2`, we have `Nat.log 2 n ≤ 2 * Real.log n`, so
a polynomial bound `B.card ≤ (Nat.log 2 n) ^ k` yields `practicalH (n!) < (Real.log n) ^ (k + 1)`
for all sufficiently large `n` (and conversely via `Real.log n ≤ Nat.log 2 n + 1`). Together with
direct `Finset.sup`/`sInf`/`subsetSums` elimination, this reduces Erdős Problem 18c losslessly to
a pure-`ℕ` statement with no `ℝ`, `Real.log`, `Real.rpow`, `practicalH`, or `Filter`.
-/

namespace OMA.R_Erdos18_erdos_18c_R1

/-- Bridge: `practicalH` unpacking and `Nat.log 2 n ≤ 2 * Real.log n` comparison reduce
`∃ C > 0, ∀ᶠ n, practicalH (n!) < (log n) ^ C` to pure-`ℕ` divisor-subset sums of cardinality
`B.card ≤ (Nat.log 2 n) ^ k`. -/
def H1 : Prop :=
  (∃ k N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ≤ (Nat.log 2 n) ^ k) →
  ∃ C : ℝ, 0 < C ∧ Filter.Eventually
    (fun n : ℕ => (Erdos18.practicalH n.factorial : ℝ) < (Real.log n) ^ C) Filter.atTop

/-- Open core: there exist `k, N : ℕ` such that for all `n ≥ N`, every `1 ≤ m ≤ n!` is a sum of
distinct divisors `B` of `n!` with `B.card ≤ (Nat.log 2 n) ^ k`. -/
def H2 : Prop :=
  ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ≤ (Nat.log 2 n) ^ k
end OMA.R_Erdos18_erdos_18c_R1
end
-- STEP Erdos18.erdos_18c.R1.H1
example : OMA.R_Erdos18_erdos_18c_R1.H1 := by
  unfold OMA.R_Erdos18_erdos_18c_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos18.erdos_18c.R1.H1
-- END Erdos18.erdos_18c.R1

-- BEGIN Erdos186.erdos_186.variants.pham_zakharov.R1
section

/-!
# Reduction of the Pham--Zakharov bound

Pham and Zakharov [PhZa24, Theorem 1] prove that every non-averaging subset of
`{1, ..., N}` has at most `N^(1/4 + o(1))` elements. The reduction below splits
that theorem into its extremal and analytic halves.

* `H1` is the theorem in exponent form: a single error function `f` with
  `f N -> 0` such that every non-averaging `A` inside `{1, ..., N}` satisfies
  `|A| <= N^(1/4 + f N)`. This is the surviving additive-combinatorial
  content (the inverse-sumset and zero-sum-in-subset-sums machinery of
  [PhZa24]) and does not by itself give the uniform epsilon statement.
* `H2` records that the maximum defining `F` is attained by an actual finite
  set, so the pointwise bound on sets can be read back on `F N`.

`main` performs only the uniformisation: the error function falls below any
positive `ε` eventually, and `x ^ (1/4 + f N) <= x ^ (1/4 + ε)` because the
base `N` is at least two.
-/

open Filter

namespace OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1

/-- Exponent form of [PhZa24, Theorem 1]: one error function tending to zero
controls every non-averaging set in every initial interval. -/
def H1 : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (nhds (0 : ℝ)) ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      Erdos186.NonAveraging A → (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + f N)

/-- The extremal cardinality `F N` is attained inside the initial interval. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ Erdos186.NonAveraging A ∧ A.card = Erdos186.F N
end OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1
end
-- STEP Erdos186.erdos_186.variants.pham_zakharov.R1.H1
example : OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1.H1 := by
  unfold OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos186.erdos_186.variants.pham_zakharov.R1.H1
-- STEP Erdos186.erdos_186.variants.pham_zakharov.R1.H2
example : OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1.H2 := by
  unfold OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos186.erdos_186.variants.pham_zakharov.R1.H2
-- END Erdos186.erdos_186.variants.pham_zakharov.R1

-- BEGIN Erdos197.erdos_197.R1
section

-- Reduction Erdos197.erdos_197.R1 of Erdős Problem 197
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Complementary Injective-Sequence Reduction of Erdős Problem 197

Reduces Erdős Problem 197
(`∃ A B : Set ℕ, IsCompl A B ∧ (∃ f : ℕ ≃ A, ¬HasMonotoneAP (Subtype.val ∘ f) 3) ∧ (∃ g : ℕ ≃ B, ¬HasMonotoneAP (Subtype.val ∘ g) 3)`)
into two exact, lossless components:
1. `H1`: **Range-Complement `Equiv` Construction & `HasMonotoneAP` 3-Term Elimination Bridge** —
   constructs complementary sets `A = Set.range u`, `B = Set.range v` satisfying `IsCompl A B`
   and bijections `ℕ ≃ A`, `ℕ ≃ B` from complementary injective sequences `u, v : ℕ → ℕ`, and proves
   that `∀ i < j < k, u i + u k ≠ 2 * u j` eliminates both increasing and decreasing 3-term
   arithmetic progressions (`¬ HasMonotoneAP u 3`).
2. `H2`: **Pure-`ℕ` Complementary 3-AP-Free Sequence Core** — eliminates `Set ℕ`, `IsCompl`, `Equiv`,
   `HasMonotoneAP`, and `List` completely: there exist injective sequences `u, v : ℕ → ℕ` whose
   ranges partition `ℕ` (`∀ x, (∃ i, u i = x) ↔ ¬ ∃ j, v j = x`) such that neither `u` nor `v`
   satisfies `seq i + seq k = 2 * seq j` for any `i < j < k`.
-/

namespace OMA.R_Erdos197_erdos_197_R1

open Set

/-- Range-complement `Equiv` construction and `HasMonotoneAP` 3-term elimination bridge: two
complementary injective sequences avoiding `i < j < k, seq i + seq k = 2 * seq j` imply
`Erdos197.erdos_197`. -/
def H1 : Prop :=
  (∃ u v : ℕ → ℕ,
    Function.Injective u ∧ Function.Injective v ∧
    (∀ x : ℕ, (∃ i : ℕ, u i = x) ↔ ¬ ∃ j : ℕ, v j = x) ∧
    (∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j) ∧
    (∀ i j k : ℕ, i < j → j < k → v i + v k ≠ 2 * v j)) →
  ∃ A B : Set ℕ, IsCompl A B ∧
    (∃ f : ℕ ≃ A, ¬HasMonotoneAP (Subtype.val ∘ f) 3) ∧
    (∃ g : ℕ ≃ B, ¬HasMonotoneAP (Subtype.val ∘ g) 3)

/-- Pure-`ℕ` complementary 3-AP-free sequence core: there exist injective sequences `u, v : ℕ → ℕ`
whose ranges partition `ℕ` such that neither contains indices `i < j < k` with
`seq i + seq k = 2 * seq j`. -/
def H2 : Prop :=
  ∃ u v : ℕ → ℕ,
    Function.Injective u ∧ Function.Injective v ∧
    (∀ x : ℕ, (∃ i : ℕ, u i = x) ↔ ¬ ∃ j : ℕ, v j = x) ∧
    (∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j) ∧
    (∀ i j k : ℕ, i < j → j < k → v i + v k ≠ 2 * v j)
end OMA.R_Erdos197_erdos_197_R1
end
-- STEP Erdos197.erdos_197.R1.H1
example : OMA.R_Erdos197_erdos_197_R1.H1 := by
  unfold OMA.R_Erdos197_erdos_197_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos197.erdos_197.R1.H1
-- END Erdos197.erdos_197.R1

-- BEGIN Erdos207.erdos_207.R1
section

-- Reduction Erdos207.erdos_207.R1 of Erdős Problem 207
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- For `n` large with `n % 6 = 1` or `3` the target asks for a Steiner triple system on `n`
-- vertices whose small edge sets already span enough vertices. The two halves are independent:
-- existence of the design, and the vertex-spreading property of every such design.

namespace OMA.R_Erdos207_erdos_207_R1

/-- Existence: for every `g >= 2` and every large `n` with `n % 6` in `{1, 3}` there is a
3-uniform block design on `Fin n` with `2`-subsets as blocks. -/
def H1 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ᶠ n : ℕ in Filter.atTop, n % 6 = 1 ∨ n % 6 = 3 →
    ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3

/-- Spreading: for every `g >= 2` and every large `n` with `n % 6` in `{1, 3}`, any block design
on `Fin n` has the property that `j <= g` edges span at least `j + 3` vertices. -/
def H2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ᶠ n : ℕ in Filter.atTop, n % 6 = 1 ∨ n % 6 = 3 →
    ∀ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 → ∀ E ⊆ H,
      2 ≤ E.card → E.card ≤ g → E.card + 3 ≤ (E.biUnion id).card
end OMA.R_Erdos207_erdos_207_R1
end
-- STEP Erdos207.erdos_207.R1.H1
example : OMA.R_Erdos207_erdos_207_R1.H1 := by
  unfold OMA.R_Erdos207_erdos_207_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos207.erdos_207.R1.H1
-- END Erdos207.erdos_207.R1

-- BEGIN Erdos208.erdos_208.parts.ii.R1
section

-- Reduction Erdos208.erdos_208.parts.ii.R1 of Erdős Problem 208 (part ii)
-- Credit: @Oceanswave

/-!
# `o(1)`-Synthesis & `Nat.nth`-Free Short-Interval Reduction of Erdős Problem 208 (part ii)

Reduces Erdős Problem 208 part (ii)
(`∃ c =o[atTop] 1, ∀ᶠ n, s(n+1) - s(n) ≤ (1 + c n) * (π^2/6) * log(s n) / log(log(s n))`)
into two exact, lossless components:
1. `H1`: **`Nat.nth Squarefree` Least-Successor Property & Explicit `o(1)`-Error Synthesis Bridge** —
   proves infinitude of squarefree integers and strict monotonicity/least-successor minimality of
   `s = Nat.nth Squarefree`, synthesizes the explicit nonnegative excess error sequence
   `c n = max 0 (((s (n + 1) - s n) * log (log (s n))) / ((π ^ 2 / 6) * log (s n)) - 1)`, and
   proves `c =o[atTop] 1` from rational-precision short-interval existence of squarefree numbers.
2. `H2`: **`Nat.nth`-Free & `o(1)`-Free Squarefree Short-Interval Core** — eliminates `∃ c : ℕ → ℝ`,
   `=o[atTop]`, and `Nat.nth Squarefree` completely: for every `k ≥ 1`, eventually every `x : ℕ`
   admits a squarefree `y > x` with `y - x ≤ (1 + 1/k) * (π^2 / 6) * log x / log (log x)`.
-/

namespace OMA.R_Erdos208_erdos_208_parts_ii_R1

open Filter Real Erdos208.erdos208

/-- `Nat.nth Squarefree` least-successor property and explicit `o(1)`-error synthesis bridge:
short-interval existence of squarefree integers implies `Erdos208.erdos_208.parts.ii`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧
      ((y - x : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * log (x : ℝ) / log (log (x : ℝ))) →
  ∃ (c : ℕ → ℝ), (c =o[atTop] (1 : ℕ → ℝ)) ∧ ∀ᶠ n in atTop,
    s (n + 1) - s n ≤ (1 + (c n)) * (π ^ 2 / 6) * log (s n) / log (log (s n))

/-- `Nat.nth`-free and `o(1)`-free squarefree short-interval core: for every `k ≥ 1`, for all
sufficiently large `x`, there exists a squarefree `y > x` with
`y - x ≤ (1 + 1 / k) * (π ^ 2 / 6) * log x / log (log x)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧
      ((y - x : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * log (x : ℝ) / log (log (x : ℝ))
end OMA.R_Erdos208_erdos_208_parts_ii_R1
end
-- STEP Erdos208.erdos_208.parts.ii.R1.H1
example : OMA.R_Erdos208_erdos_208_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos208_erdos_208_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos208.erdos_208.parts.ii.R1.H1
-- END Erdos208.erdos_208.parts.ii.R1

-- BEGIN Erdos208.erdos_208.variants.log_bound.R1
section

/-!
An interval of length 8L has at most 7L positions covered by squares of
integers from 2 through L. A bound for coverage by larger prime squares
therefore suffices to find a squarefree integer in a logarithmic interval.
-/

open Asymptotics Filter Finset Real
open Erdos208.erdos208

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R1

def H1 : Prop :=
  ∀ x L : ℕ,
    #{y ∈ Finset.Ioc x (x + 8 * L) | ∃ d ∈ Finset.Icc 2 L, d * d ∣ y} ≤ 7 * L

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    (let L := Nat.ceil (c * Real.log x)
     ((Finset.Ioc x (x + 8 * L)).filter (fun y =>
       ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card < L)

section Proof

private theorem interval_has_squarefree (x L : ℕ)
    (hSmall : #{y ∈ Finset.Ioc x (x + 8 * L) | ∃ d ∈ Finset.Icc 2 L, d * d ∣ y} ≤ 7 * L)
    (hLarge : #{y ∈ Finset.Ioc x (x + 8 * L) |
      ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y} < L) :
    ∃ y ∈ Finset.Ioc x (x + 8 * L), Squarefree y := by
  let I := Finset.Ioc x (x + 8 * L)
  let A := I.filter (fun y => ∃ d ∈ Finset.Icc 2 L, d * d ∣ y)
  let B := I.filter (fun y => ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)
  by_contra! hno
  have hcover : I ⊆ A ∪ B := by
    intro y hy
    have hbad := (Nat.squarefree_iff_prime_squarefree.not).mp (hno y hy)
    push Not at hbad
    obtain ⟨p, hprime, hdiv⟩ := hbad
    have hy' := Finset.mem_Ioc.mp hy
    by_cases hsmall : p ≤ L
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr
        ⟨hy, p, Finset.mem_Icc.mpr ⟨hprime.two_le, hsmall⟩, hdiv⟩)
    · have hle := (Nat.le_of_dvd (by omega : 0 < y) hdiv).trans hy'.2
      exact Finset.mem_union_right A (Finset.mem_filter.mpr
        ⟨hy, p, Finset.mem_Ioc.mpr ⟨by omega, Nat.le_sqrt.mpr hle⟩, hprime, hdiv⟩)
  have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le A B)
  have hI : I.card = 8 * L := by simp [I]
  change A.card ≤ 7 * L at hSmall
  change B.card < L at hLarge
  omega

private theorem squarefree_infinite : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Nat.infinite_setOfPred_prime.mono (fun _ hp => (Nat.prime_iff.mp hp).squarefree)
end Proof
end OMA.R_Erdos208_erdos_208_variants_log_bound_R1
end
-- STEP Erdos208.erdos_208.variants.log_bound.R1.H1
example : OMA.R_Erdos208_erdos_208_variants_log_bound_R1.H1 := by
  unfold OMA.R_Erdos208_erdos_208_variants_log_bound_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos208.erdos_208.variants.log_bound.R1.H1
-- END Erdos208.erdos_208.variants.log_bound.R1

-- BEGIN Erdos21.erdos_21.variants.three_n.R1
section

/-!
A two-sided eventual linear bound is split into its two one-sided halves.
Each half supplies its own constant; the larger of the two works for both.
-/

namespace OMA.R_Erdos21_erdos_21_variants_three_n_R1

/-- The upper half of the eventual two-sided estimate. -/
def H1 : Prop := ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, Erdos21.f n ≤ 3 * n + C

/-- The lower half of the eventual two-sided estimate. -/
def H2 : Prop := ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, 3 * n ≤ Erdos21.f n + C
end OMA.R_Erdos21_erdos_21_variants_three_n_R1
end
-- STEP Erdos21.erdos_21.variants.three_n.R1.H2
example : OMA.R_Erdos21_erdos_21_variants_three_n_R1.H2 := by
  unfold OMA.R_Erdos21_erdos_21_variants_three_n_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos21.erdos_21.variants.three_n.R1.H2
-- END Erdos21.erdos_21.variants.three_n.R1

-- BEGIN Erdos210.erdos_210.variants.csima_sawyer.R1
section

/-!
# The Csima–Sawyer bound via attachments

Use a homogeneous normal `(x, y, 1)` for the projective dual of each point.
An attachment corresponds to a triangular cell: after choosing signs for
the three boundary normals, every other normal lies in their positive cone
or its negative. H1 is the local Kelly–Moser attachment bound (including
the two-pencil case). H2 is the four-attachment bound. H3 excludes adjacent
type (2, 0) lines for arrangements of at least eight lines.
See Jonathan Lenchner, IBM Research Report RC24181, Lemmas 1, 4, 5 and 10.
-/

-- Credit: @dk8827

open EuclideanGeometry Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1

private theorem incidence_sum {P Q : Type} (s : Finset P) (t : Finset Q) (I : P → Q → Prop) :
    (∑ p ∈ s, (t.filter (I p)).card) = ∑ q ∈ t, (s.filter (fun p => I p q)).card := by
  classical
  simp only [Finset.card_filter]
  exact Finset.sum_comm

def H1 : Prop :=
  ∀ (s : Finset ℝ²), 8 ≤ s.card → ¬ Collinear ℝ (s : Set ℝ²) →
  let O := ordinaryLines s
  let d := fun p : ℝ² => (O.filter (fun L => p ∈ L)).card
  let v := fun p : ℝ² => (![p 0, p 1, 1] : Fin 3 → ℝ)
  let attached := fun (w : ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ w ∉ L ∧
      ∃ ε δ : ℝ, ε ^ 2 = 1 ∧ δ ^ 2 = 1 ∧
        ∀ z ∈ s, ∃ a b c : ℝ,
          v z = a • v p + b • (ε • v q) + c • (δ • v w) ∧
          ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0))
  let A := fun p => (O.filter (attached p)).card
  s.card ≤ 2 * O.card ∨
    ∀ p ∈ s, 3 ≤ d p + A p ∨ (d p = 2 ∧ A p = 0)

def H2 : Prop :=
  ∀ (s : Finset ℝ²), 8 ≤ s.card → ¬ Collinear ℝ (s : Set ℝ²) →
  let O := ordinaryLines s
  let v := fun p : ℝ² => (![p 0, p 1, 1] : Fin 3 → ℝ)
  let attached := fun (w : ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ w ∉ L ∧
      ∃ ε δ : ℝ, ε ^ 2 = 1 ∧ δ ^ 2 = 1 ∧
        ∀ z ∈ s, ∃ a b c : ℝ,
          v z = a • v p + b • (ε • v q) + c • (δ • v w) ∧
          ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0))
  ∀ L ∈ O, (s.filter (fun p => attached p L)).card ≤ 4

def H3 : Prop :=
  ∀ (s : Finset ℝ²), 8 ≤ s.card → ¬ Collinear ℝ (s : Set ℝ²) →
  let O := ordinaryLines s
  let d := fun p : ℝ² => (O.filter (fun L => p ∈ L)).card
  let v := fun p : ℝ² => (![p 0, p 1, 1] : Fin 3 → ℝ)
  let attached := fun (w : ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ w ∉ L ∧
      ∃ ε δ : ℝ, ε ^ 2 = 1 ∧ δ ^ 2 = 1 ∧
        ∀ z ∈ s, ∃ a b c : ℝ,
          v z = a • v p + b • (ε • v q) + c • (δ • v w) ∧
          ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0))
  let A := fun p => (O.filter (attached p)).card
  ∀ L ∈ O, ∀ p ∈ s, ∀ q ∈ s, p ∈ L → q ∈ L →
    d p = 2 → A p = 0 → d q = 2 → A q = 0 → p = q
end OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1
end
-- STEP Erdos210.erdos_210.variants.csima_sawyer.R1.H1
example : OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1.H1 := by
  unfold OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos210.erdos_210.variants.csima_sawyer.R1.H1
-- STEP Erdos210.erdos_210.variants.csima_sawyer.R1.H2
example : OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1.H2 := by
  unfold OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos210.erdos_210.variants.csima_sawyer.R1.H2
-- STEP Erdos210.erdos_210.variants.csima_sawyer.R1.H3
example : OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1.H3 := by
  unfold OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos210.erdos_210.variants.csima_sawyer.R1.H3
-- END Erdos210.erdos_210.variants.csima_sawyer.R1

-- BEGIN Erdos213.erdos_213.R1
section

-- Reduction Erdos213.erdos_213.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos213_erdos_213_R1

def H1 : Prop := Erdos213.Erdos213For 7

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 7 → Erdos213.Erdos213For n
end OMA.R_Erdos213_erdos_213_R1
end
-- STEP Erdos213.erdos_213.R1.H1
example : OMA.R_Erdos213_erdos_213_R1.H1 := by
  unfold OMA.R_Erdos213_erdos_213_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos213.erdos_213.R1.H1
-- END Erdos213.erdos_213.R1

-- BEGIN Erdos218.erdos_218.variants.ge.R1
section

-- Reduction of the 'greater or equal' half of Erdős Problem 218 to the 'less or equal'
-- half plus the classical fact that equal consecutive prime gaps have density zero.
-- Source: https://www.erdosproblems.com/218
-- Credit: @LordMike

/-!
Write d_n = p_{n+1} - p_n.  The target says that the set G of n with d_{n+1} ≤ d_n has
natural density 1/2.

* `H1` is the sibling catalogue statement `Erdos218.erdos_218.variants.le`, word for word:
  the set L of n with d_n ≤ d_{n+1} has density 1/2.  It is open, and it is NOT smaller
  than the target: given `H2` it is equivalent to it.  So this reduction is a link between
  the two halves of the problem, not progress on either.
* `H2` says that the set E of n with d_n = d_{n+1} has density 0.  This is a known
  consequence of an upper bound sieve: the number of primes p ≤ x such that p + d and
  p + 2d are also prime is at most C S(d) x / (log x)^3 uniformly in d (Brun, Selberg),
  the singular series S(d) is bounded on average, and by Chebyshev at most N / C of the
  first N gaps exceed C^2 log N.  It is also implied by the target together with `H1`.

`main` is the counting identity |G ∩ [0,b)| + |L ∩ [0,b)| = b + |E ∩ [0,b)|, which holds
because G ∪ L is everything and G ∩ L = E.
-/

namespace OMA.R_Erdos218_erdos_218_variants_ge_R1

open Filter

-- The sibling statement erdos_218.variants.le: gaps followed by a gap at least as large
-- have density 1/2.  Open.
def H1 : Prop :=
  {n | primeGap n ≤ primeGap (n + 1)}.HasDensity (1 / 2)

-- Equal consecutive prime gaps have density zero.  Known (upper bound sieve for prime
-- triples p, p + d, p + 2d, uniform in d).
def H2 : Prop :=
  {n | primeGap n = primeGap (n + 1)}.HasDensity 0

lemma ncard_eq_card_filter (P : ℕ → Prop) [DecidablePred P] (b : ℕ) :
    (({n | P n} ∩ Set.univ) ∩ Set.Iio b).ncard = ((Finset.range b).filter P).card := by
  have h : ({n | P n} ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter P) := by
    ext x
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]

lemma count_identity (b : ℕ) :
    ((Finset.range b).filter (fun n => primeGap (n + 1) ≤ primeGap n)).card +
      ((Finset.range b).filter (fun n => primeGap n ≤ primeGap (n + 1))).card =
    b + ((Finset.range b).filter (fun n => primeGap n = primeGap (n + 1))).card := by
  rw [← Finset.card_union_add_card_inter, ← Finset.filter_or, ← Finset.filter_and]
  have h1 : (Finset.range b).filter
      (fun n => primeGap (n + 1) ≤ primeGap n ∨ primeGap n ≤ primeGap (n + 1)) =
      Finset.range b :=
    Finset.filter_true_of_mem fun n _ => le_total _ _
  have h2 : (Finset.range b).filter
      (fun n => primeGap (n + 1) ≤ primeGap n ∧ primeGap n ≤ primeGap (n + 1)) =
      (Finset.range b).filter (fun n => primeGap n = primeGap (n + 1)) :=
    Finset.filter_congr fun n _ => by
      constructor
      · rintro ⟨h, h'⟩
        exact le_antisymm h' h
      · intro h
        exact ⟨h.ge, h.le⟩
  rw [h1, h2, Finset.card_range]
end OMA.R_Erdos218_erdos_218_variants_ge_R1
end
-- STEP Erdos218.erdos_218.variants.ge.R1.H2
example : OMA.R_Erdos218_erdos_218_variants_ge_R1.H2 := by
  unfold OMA.R_Erdos218_erdos_218_variants_ge_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos218.erdos_218.variants.ge.R1.H2
-- END Erdos218.erdos_218.variants.ge.R1
