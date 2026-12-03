import Mathlib
import FormalConjectures.Paper.RiemannZetaZeros
import FormalConjectures.Paper.ZagierMZV
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Path
set_option maxHeartbeats 40000

-- BEGIN ZagierMZV.zagier_upper_bound.R1
section

-- Reduction ZagierMZV.zagier_upper_bound.R1 of Upper bound
-- Credit: @kmcooke22
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The classical proof (Terasoma, Deligne–Goncharov) has two ingredients:
-- (1) the double-shuffle relations imply that every MZV of weight n lies in
--     the Q-span of the Hoffman values, i.e. the multiZeta values at indices
--     whose entries are all 2 or 3 — this is H1, the hard core, since the
--     module has neither the stuffle nor the shuffle product formula;
-- (2) the Hoffman indices of weight n are counted by Zagier's recurrence
--     d_n = d_{n-2} + d_{n-3} — this is H2.
-- The assembly (main) is proved here.

namespace OMA.R_ZagierMZV_zagier_upper_bound_R1

/-- **H1 (double-shuffle spanning).** In every weight `n`, the whole MZV
space is spanned by the Hoffman values: every multiple zeta value of
weight `n` lies in the `ℚ`-span of the values `multiZeta s` with `s` an
admissible index of weight `n` all of whose entries are `2` or `3`. This
is the spanning consequence of the double-shuffle relations. -/
def H1 : Prop :=
  ∀ n : ℕ, ZagierMZV.mzvSpanOfWeight n ≤
    Submodule.span ℚ (ZagierMZV.multiZeta ''
      {s | ZagierMZV.AdmissibleIndex s ∧ ZagierMZV.weight s = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3})

/-- **H2 (Hoffman count).** For every `n`, the admissible indices of
weight `n` all of whose entries are `2` or `3` form a finset of
cardinality `zagierDim n`. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ T : Finset (List ℕ),
    {s | ZagierMZV.AdmissibleIndex s ∧ ZagierMZV.weight s = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3} = ↑T ∧
    T.card = ZagierMZV.zagierDim n
end OMA.R_ZagierMZV_zagier_upper_bound_R1
end
-- STEP ZagierMZV.zagier_upper_bound.R1.H2
example : OMA.R_ZagierMZV_zagier_upper_bound_R1.H2 := by
  unfold OMA.R_ZagierMZV_zagier_upper_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ZagierMZV.zagier_upper_bound.R1.H2
-- END ZagierMZV.zagier_upper_bound.R1

-- BEGIN riemannZeta.distinct_prop_lt.R2
section

/-!
# Distinct zeros of ζ beyond the Montgomery–Taylor proportion: zero-counting, Gram asymptotics, zero side

The target follows from two analytic inputs about the zeros of `ζ` and one implication.

* `H1` is the Riemann–von Mangoldt input: the main term of `N(T, 2T)` and the unit-window count.
* `H2` is the Gram asymptotics of Alpöge–Furman type for the Montgomery–Taylor window `cos(√2 s)` at every
  bandwidth `λ ∈ (0, 1)`: for the test functions `V(u) e^{-i τ_k u}` on the grid `τ_k = T + 2πk/L`, `L = λ log(T/2π)`,
  the Gram matrix `G` of Weil's form over the zeros has trace `∼ M` and squared Frobenius norm `∼ R_λ M` in units of
  `L ∫ V²`, where `M = (T/2π)(log(T/2π) + 2 log 2 − 1)` and `R_λ = (∫ψ² + λ²∬|u−v|ψψ)/(λ(∫ψ)²)`.
  It is proved in Lean, in another form and for another pin, in Zeta23 (Anthropic,
  https://github.com/anthropics/zeta-23-lean, Theorem D) and in O. D'Souza's simple-zeros
  (https://github.com/Oliverds321/simple-zeros, `ZetaS.GramV.gram_asymptotics_V`).
* `H3` is the zero side: the stability rank–trace inequality on the zero frame, the energy of disjoint triples of
  simple zeros on the line retained by pinching, and the finite packing of the Montgomery–Taylor kernel
  (D'Souza, *On the proportions of simple and of distinct zeros of the Riemann zeta function*, §§2–4;
  ainta, https://github.com/ainta/zeta-simple-zeros).
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R2

open Filter Asymptotics Real

/-- Riemann–von Mangoldt on dyadic windows, and the unit-window count. -/
def H1 : Prop :=
  (∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(ZetaZeros.N riemannZeta T (2 * T) : ℝ) - T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
  ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (ZetaZeros.N riemannZeta t (t + 1) : ℝ) ≤ A * log (|t| + 3)

/-- Trace and Frobenius asymptotics of the Gram matrix of the Montgomery–Taylor window family over the zeros. -/
def H2 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    let L : ℝ → ℝ := fun T => lam * log (T / (2 * π))
    let V : ℝ → ℝ → ℝ := fun T u => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
    let F : ℝ → ℂ → ℂ := fun T z => ∫ u : ℝ, (V T u : ℂ) * Complex.exp (Complex.I * z * u)
    let G : ℝ → ℕ → ℕ → ℂ := fun T k l => ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
      (analyticOrderNatAt riemannZeta ρ : ℂ)
        * F T ((ρ - 1 / 2) / Complex.I - ((T + k * (2 * π / L T) : ℝ) : ℂ))
        * F T ((ρ - 1 / 2) / Complex.I - ((T + l * (2 * π / L T) : ℝ) : ℂ))
    let d : ℝ → ℕ := fun T => ⌊L T * T / (2 * π)⌋₊
    let c : ℝ → ℝ := fun T => L T * ∫ u : ℝ, V T u ^ 2
    let M : ℝ → ℝ := fun T => T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)
    let ψ : ℝ → ℝ := fun s => cos (√2 * s)
    let R : ℝ := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2)
        + lam ^ 2 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v)
      / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)
    (fun T => (∑ k ∈ Finset.range (d T), G T k k).re / c T - M T) =o[atTop] M ∧
    (fun T => (∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), ‖G T k l‖ ^ 2) / c T ^ 2 - R * M T)
      =o[atTop] M

/-- The zero side: the two inputs give a proportion of distinct zeros strictly above `(3 − c_MT⁻¹)/2`. -/
def H3 : Prop :=
  ((∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(ZetaZeros.N riemannZeta T (2 * T) : ℝ) - T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (ZetaZeros.N riemannZeta t (t + 1) : ℝ) ≤ A * log (|t| + 3)) →
  (∀ lam : ℝ, 0 < lam → lam < 1 →
      let L : ℝ → ℝ := fun T => lam * log (T / (2 * π))
      let V : ℝ → ℝ → ℝ := fun T u => √(max 0 (cos (√2 * (u / L T)))) * smoothTransition (L T / 2 - |u|)
      let F : ℝ → ℂ → ℂ := fun T z => ∫ u : ℝ, (V T u : ℂ) * Complex.exp (Complex.I * z * u)
      let G : ℝ → ℕ → ℕ → ℂ := fun T k l => ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta ρ : ℂ)
          * F T ((ρ - 1 / 2) / Complex.I - ((T + k * (2 * π / L T) : ℝ) : ℂ))
          * F T ((ρ - 1 / 2) / Complex.I - ((T + l * (2 * π / L T) : ℝ) : ℂ))
      let d : ℝ → ℕ := fun T => ⌊L T * T / (2 * π)⌋₊
      let c : ℝ → ℝ := fun T => L T * ∫ u : ℝ, V T u ^ 2
      let M : ℝ → ℝ := fun T => T / (2 * π) * (log (T / (2 * π)) + 2 * log 2 - 1)
      let ψ : ℝ → ℝ := fun s => cos (√2 * s)
      let R : ℝ := ((∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u ^ 2)
          + lam ^ 2 * ∫ u in (-(1 / 2 : ℝ))..(1 / 2), ∫ v in (-(1 / 2 : ℝ))..(1 / 2), |u - v| * ψ u * ψ v)
        / (lam * (∫ u in (-(1 / 2 : ℝ))..(1 / 2), ψ u) ^ 2)
      (fun T => (∑ k ∈ Finset.range (d T), G T k k).re / c T - M T) =o[atTop] M ∧
      (fun T => (∑ k ∈ Finset.range (d T), ∑ l ∈ Finset.range (d T), ‖G T k l‖ ^ 2) / c T ^ 2 - R * M T)
        =o[atTop] M) →
  ∃ c > (3 - ZetaZeros.montgomeryTaylorConst⁻¹) / 2, ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (c - o T) * ZetaZeros.N riemannZeta T (2 * T) ≤ ZetaZeros.Nd riemannZeta T (2 * T)
end OMA.R_riemannZeta_distinct_prop_lt_R2
end
-- STEP riemannZeta.distinct_prop_lt.R2.H1
example : OMA.R_riemannZeta_distinct_prop_lt_R2.H1 := by
  unfold OMA.R_riemannZeta_distinct_prop_lt_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP riemannZeta.distinct_prop_lt.R2.H1
-- STEP riemannZeta.distinct_prop_lt.R2.H3
example : OMA.R_riemannZeta_distinct_prop_lt_R2.H3 := by
  unfold OMA.R_riemannZeta_distinct_prop_lt_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP riemannZeta.distinct_prop_lt.R2.H3
-- END riemannZeta.distinct_prop_lt.R2

-- BEGIN riemannZeta.simple_prop_lt.R1
section

/-!
The strict proportion follows from two independent ingredients. `H1` is the
unconditional three-point estimate in the exact dyadic window and with the
exact zero counts used by Formal Conjectures. `H2` is the elementary
identification and lower bound for the Montgomery–Taylor constant.
-/

namespace OMA.R_riemannZeta_simple_prop_lt_R1

open Filter ZetaZeros

def H1 : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (((149000000 *
      (3 / 2 - (Real.sqrt 2)⁻¹ *
        (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)) - 99200) /
      148800133 - ε) * (N riemannZeta T (2 * T) : ℝ)
        ≤ Ns riemannZeta T (2 * T))

def H2 : Prop :=
  let H : ℝ :=
    3 / 2 - (Real.sqrt 2)⁻¹ *
      (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)
  H = 2 - montgomeryTaylorConst⁻¹ ∧ (1 / 2 : ℝ) < H
end OMA.R_riemannZeta_simple_prop_lt_R1
end
-- STEP riemannZeta.simple_prop_lt.R1.H2
example : OMA.R_riemannZeta_simple_prop_lt_R1.H2 := by
  unfold OMA.R_riemannZeta_simple_prop_lt_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP riemannZeta.simple_prop_lt.R1.H2
-- END riemannZeta.simple_prop_lt.R1

-- ANC S aist-latin-square-imbalance-1-mod-3
section

/-!
# Minimum imbalance of Latin squares of order n ≡ 1 (mod 3)

Source: https://arxiv.org/abs/2603.08322
(H. Xia, C. P. Gomes, B. Selman, S. Szeider, *Agentic Neurosymbolic Collaboration for
Mathematical Discovery: A Case Study in Combinatorial Design*, 2026), Section 2 and Section 4.
Credit: @eltociear

Conventions, following Section 2 of the source:
* rows, columns and symbols are `ℤ_n = {0, …, n-1}`, here `Fin n`; a square is
  `L : Fin n → Fin n → Fin n`, `L r c` being the symbol in row `r`, column `c`;
* `pos(r, s)` is the column containing symbol `s` in row `r`;
* the distance between rows `r₁, r₂` is `d(r₁, r₂) = ∑_s |pos(r₁, s) - pos(r₂, s)|`;
* the imbalance is `I(L) = (1/3) ∑_{0 ≤ r₁ < r₂ ≤ n-1} |3·d(r₁, r₂) - n(n+1)|`,
  i.e. `∑_{r₁<r₂} |d(r₁, r₂) - n(n+1)/3|`, computed in `ℚ`.

To avoid inverting the rows, `d(r₁, r₂)` is written as the sum of `|c₁ - c₂|` over all pairs of
columns with `L r₁ c₁ = L r₂ c₂`. In a Latin square each symbol `s` gives exactly one such pair,
namely `(pos(r₁, s), pos(r₂, s))`, so this is the source's `d`.

The catalogue entry phrases the distance between two *symbols* (summing over rows), while the
source (Section 2, eq. (1)) measures the distance between two *rows* (summing over symbols).
The source's definition is used here. The two minima coincide: the conjugate square obtained
by swapping the roles of rows and symbols is again Latin and exchanges the two quantities.

Theorem 3 of the source proves `I(L) ≥ 4n(n-1)/9` for every Latin square of order
`n ≡ 1 (mod 3)`, and Theorem 6 gives squares attaining it for `4 ≤ n ≤ 52`. The open question
is whether the minimum equals `4n(n-1)/9` for every `n ≡ 1 (mod 3)`; this file states the
positive answer. (For `n = 1` both sides are `0`.)
-/

namespace OMA.S_aist_latin_square_imbalance_1_mod_3

/-- A Latin square of order `n`: each symbol occurs exactly once in every row and in every
column. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r, Function.Bijective (L r)) ∧ ∀ c, Function.Bijective (fun r => L r c)

/-- The distance `d(r₁, r₂) = ∑_s |pos(r₁, s) - pos(r₂, s)|` between rows `r₁` and `r₂`,
written as a sum over the pairs of columns `(c₁, c₂)` carrying the same symbol. -/
def rowDist {n : ℕ} (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) : ℤ :=
  ∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0

/-- The imbalance `I(L) = (1/3) ∑_{r₁ < r₂} |3·d(r₁, r₂) - n(n+1)|` (eq. (1) of the source). -/
def imbalance {n : ℕ} (L : Fin n → Fin n → Fin n) : ℚ :=
  (1 / 3 : ℚ) * ∑ r₁ : Fin n, ∑ r₂ : Fin n,
    if r₁ < r₂ then (|3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| : ℚ) else 0

/-- For every `n ≡ 1 (mod 3)`, the minimum imbalance of a Latin square of order `n` is
`4n(n-1)/9`. -/
theorem main :
    ∀ n : ℕ, n % 3 = 1 →
      IsLeast {I : ℚ | ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = I}
        (4 * n * (n - 1) / 9 : ℚ) := by
  sorry

end OMA.S_aist_latin_square_imbalance_1_mod_3


end

-- BEGIN aist-latin-square-imbalance-1-mod-3.R1
section

-- Credit: @carterleffen

/-!
# Reduction R1 for `aist-latin-square-imbalance-1-mod-3`

Splits `OMA.S_aist_latin_square_imbalance_1_mod_3.main` (which asserts that for every
`n ≡ 1 (mod 3)` the minimum imbalance of an order-`n` Latin square is `4n(n-1)/9`) into its two
exact `IsLeast` components:

* `H1`: Universal lower bound (Theorem 3 of Xia, Gomes, Selman, Szeider, arXiv:2603.08322):
  every Latin square of order `n ≡ 1 (mod 3)` has imbalance at least `4n(n-1)/9`.
* `H2`: Existence / attainment (open conjecture): for every `n ≡ 1 (mod 3)` there exists a Latin
  square of order `n` with imbalance equal to `4n(n-1)/9`.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1

open OMA.S_aist_latin_square_imbalance_1_mod_3

/-- Lower bound (Theorem 3 of arXiv:2603.08322): every Latin square of order `n ≡ 1 (mod 3)`
has imbalance at least `4n(n-1)/9`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → ∀ L : Fin n → Fin n → Fin n,
    IsLatin L → (4 * n * (n - 1) / 9 : ℚ) ≤ imbalance L

/-- Existence (open conjecture): for every `n ≡ 1 (mod 3)` there exists a Latin square of order
`n` attaining imbalance `4n(n-1)/9`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → ∃ L : Fin n → Fin n → Fin n,
    IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)
end OMA.R_aist_latin_square_imbalance_1_mod_3_R1
end
-- STEP aist-latin-square-imbalance-1-mod-3.R1.H1
example : OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H1 := by
  unfold OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP aist-latin-square-imbalance-1-mod-3.R1.H1
-- END aist-latin-square-imbalance-1-mod-3.R1

-- ANC S arxiv-1804.09594
section

/-!
# Even terms of the additive sequence V(2, n)

Source: https://arxiv.org/abs/1804.09594, Theorem 3.1 and Conjecture 3.1 (Borys Kuca)
Credit: @pyaf

V(a, b) starts with a < b; each further term is the smallest integer larger
than the previous term that is the sum of two (not necessarily distinct)
earlier terms in exactly one way. Since the terms increase, an integer x > b
is a term exactly when it has one such representation by terms below x.
The conjecture: for odd n ≥ 5 with n − 1 a power of 2, the even terms of
V(2, n) are precisely 2, 2n and 2n² + 2.
-/

namespace OMA.S_arxiv_1804_09594

/-- The number of ways to write x as u + v with u ≤ v both in L. -/
def reps (L : List ℕ) (x : ℕ) : ℕ :=
  ((L ×ˢ L).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = x)).length

/-- Extends the list L of terms below x by x when x is a term of V(a, b). -/
def step (a b : ℕ) (L : List ℕ) (x : ℕ) : List ℕ :=
  if x = a ∨ x = b ∨ (b < x ∧ reps L x = 1) then L ++ [x] else L

/-- The terms of V(a, b) that are at most N, in increasing order. -/
def terms (a b N : ℕ) : List ℕ := (List.range (N + 1)).foldl (step a b) []

def InV (a b x : ℕ) : Prop := x ∈ terms a b x

theorem main : ∀ n : ℕ, Odd n → 5 ≤ n → (∃ k : ℕ, n - 1 = 2 ^ k) →
    {x : ℕ | InV 2 n x ∧ Even x} = {2, 2 * n, 2 * n ^ 2 + 2} := by
  sorry

end OMA.S_arxiv_1804_09594


end

-- BEGIN arxiv-1804.09594.R1
section

namespace OMA.R_arxiv_1804_09594_R1

open OMA.S_arxiv_1804_09594

/-- For every odd seed n ≥ 5 the first two even terms are 2 and 2n. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 5 ≤ n → ∀ x : ℕ, x ≤ 2*n → Even x →
    (InV 2 n x ↔ x = 2 ∨ x = 2*n)

def H2 : Prop := ∀ n : ℕ, Odd n → 5 ≤ n → (∃ k : ℕ, n-1 = 2^k) →
    ∀ x : ℕ, 2*n < x → Even x → (InV 2 n x ↔ x = 2*n^2+2)
end OMA.R_arxiv_1804_09594_R1
end
-- STEP arxiv-1804.09594.R1.H1
example : OMA.R_arxiv_1804_09594_R1.H1 := by
  unfold OMA.R_arxiv_1804_09594_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1804.09594.R1.H1
-- STEP arxiv-1804.09594.R1.H2
example : OMA.R_arxiv_1804_09594_R1.H2 := by
  unfold OMA.R_arxiv_1804_09594_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1804.09594.R1.H2
-- END arxiv-1804.09594.R1

-- ANC S arxiv-1902.03207
section

/-!
# Critical nearest-neighbour bond percolation

Duminil-Copin, Kozma and Tassion, arXiv:1902.03207v2, Conjecture 1 and §2.
Credit: @my-other-github-account
The pair (x,i) labels the undirected bond from x to x+e_i, once only.
The infinite-cluster event below is rooted at the origin as in Conjecture 1.
Model adapted from OpenAI, openai/math, CriticalPercolation/Model.lean
(3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0).
-/

namespace OMA.S_arxiv_1902_03207

abbrev Vertex (d : ℕ) := Fin d → ℤ
abbrev Bond (d : ℕ) := Vertex d × Fin d

def ends {d : ℕ} (b : Bond d) : Sym2 (Vertex d) :=
  s(b.1, b.1 + Pi.single b.2 1)

def atInfinity (d : ℕ) : Set (Set (Bond d)) :=
  {ω | {x | (SimpleGraph.fromEdgeSet (ends '' ω)).Reachable (0 : Vertex d) x}.Infinite}

noncomputable def theta (d : ℕ) (p : unitInterval) : ENNReal :=
  ProbabilityTheory.setBernoulli Set.univ p (atInfinity d)

noncomputable def critical (d : ℕ) : unitInterval := sInf {p | 0 < theta d p}

theorem main : ∀ d : ℕ, 2 ≤ d → theta d (critical d) = 0 := by
  sorry

end OMA.S_arxiv_1902_03207


end

-- BEGIN arxiv-1902.03207.R1
section
-- Credit: @my-other-github-account
-- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_1902_03207
open scoped Classical
namespace OMA.R_arxiv_1902_03207_R1

-- Finite-size obstruction to approximate transverse moves.
def H1 : Prop := ∀ V E : Type, ∀ ends : E → Sym2 V,
  let graph := fun ω : Set E => SimpleGraph.fromEdgeSet (ends '' ω)
  let full := graph Set.univ
  let pc := sInf {p : unitInterval | 0 < (setBernoulli (Set.univ : Set E) p)
    {ω | ∃ v : V, {w | (graph ω).Reachable v w}.Infinite}}
  let ball := fun y : V => Nat.rec (motive := fun _ => Set V) ({y} : Set V) (fun _ B => B ∪ ⋃ v ∈ B, full.neighborSet v)
  full.Connected → (∀ v : V, {i : E | v ∈ ends i}.Finite) →
  (∃ S : Set V, S.Finite ∧ ∀ v, ∃ u ∈ S, ∃ f : V ≃ V, ∃ g : E ≃ E,
    (∀ i, ends (g i) = Sym2.map f (ends i)) ∧ f u = v) →
  0 < (pc : ℝ) → (pc : ℝ) < 1 →
  (∀ e η : ℝ, 0 < e → e < 1/10 → 0 < η → η < 1/10 →
    ∃ m : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ t z : V → ℝ, ∃ p : unitInterval,
    (pc : ℝ)/2 ≤ p ∧ p < pc ∧
    (∀ ⦃u v⦄, full.Adj u v → |t u - t v| ≤ ρ) ∧
    (∀ ⦃u v⦄, full.Adj u v → |z u - z v| ≤ ρ) ∧
    ∀ y s, |s| = 1 → 1-η ≤ (setBernoulli (Set.univ : Set E) p).real
      {ω | ∃ a ∈ ball y m, ∃ b, ∃ w : (graph ω).Walk a b,
        (∀ x ∈ w.support, |t x - t y| ≤ 100 ∧ |z x - z y| ≤ 100) ∧
        |t b - (t y+1)| ≤ e/4 ∧ |z b - (z y+s)| ≤ e/4}) → False

-- Peierls upper bound on the critical threshold.
def H2 : Prop := ∀ d : ℕ, 2 ≤ d → OMA.S_arxiv_1902_03207.critical d < 1

-- Geometric extraction of a graph supporting transverse moves.
def H3 : Prop := ∀ d : ℕ, 2 ≤ d → critical d < 1 → 0 < theta d (critical d) →
  ∃ (V E : Type) (ends : E → Sym2 V),
  let graph := fun ω : Set E => SimpleGraph.fromEdgeSet (ends '' ω)
  let full := graph Set.univ
  let pc := sInf {p : unitInterval | 0 < (setBernoulli (Set.univ : Set E) p)
    {ω | ∃ v : V, {w | (graph ω).Reachable v w}.Infinite}}
  let ball := fun y : V => Nat.rec (motive := fun _ => Set V) ({y} : Set V) (fun _ B => B ∪ ⋃ v ∈ B, full.neighborSet v)
  full.Connected ∧ (∀ v : V, {i : E | v ∈ ends i}.Finite) ∧
  (∃ S : Set V, S.Finite ∧ ∀ v, ∃ u ∈ S, ∃ f : V ≃ V, ∃ g : E ≃ E,
    (∀ i, ends (g i) = Sym2.map f (ends i)) ∧ f u = v) ∧
  0 < (pc : ℝ) ∧ (pc : ℝ) < 1 ∧
  (∀ e η : ℝ, 0 < e → e < 1/10 → 0 < η → η < 1/10 →
    ∃ m : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ t z : V → ℝ, ∃ p : unitInterval,
    (pc : ℝ)/2 ≤ p ∧ p < pc ∧
    (∀ ⦃u v⦄, full.Adj u v → |t u - t v| ≤ ρ) ∧
    (∀ ⦃u v⦄, full.Adj u v → |z u - z v| ≤ ρ) ∧
    ∀ y s, |s| = 1 → 1-η ≤ (setBernoulli (Set.univ : Set E) p).real
      {ω | ∃ a ∈ ball y m, ∃ b, ∃ w : (graph ω).Walk a b,
        (∀ x ∈ w.support, |t x - t y| ≤ 100 ∧ |z x - z y| ≤ 100) ∧
        |t b - (t y+1)| ≤ e/4 ∧ |z b - (z y+s)| ≤ e/4})
end OMA.R_arxiv_1902_03207_R1
end
-- STEP arxiv-1902.03207.R1.H1
example : OMA.R_arxiv_1902_03207_R1.H1 := by
  unfold OMA.R_arxiv_1902_03207_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1902.03207.R1.H1
-- STEP arxiv-1902.03207.R1.H2
example : OMA.R_arxiv_1902_03207_R1.H2 := by
  unfold OMA.R_arxiv_1902_03207_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1902.03207.R1.H2
-- STEP arxiv-1902.03207.R1.H3
example : OMA.R_arxiv_1902_03207_R1.H3 := by
  unfold OMA.R_arxiv_1902_03207_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1902.03207.R1.H3
-- END arxiv-1902.03207.R1

-- ANC S arxiv-1906.08518
section

/-!
# The uniform plane Nagata conjecture in Nivoche's introduction

Source: https://arxiv.org/abs/1906.08518v1, §1.1, p. 2.
Credit: @my-other-github-account (statement only).

For each fixed positive multiplicity, “general” means on a nonempty Zariski open
set of ordered configurations, not merely outside a countable union. Work on the
dense chart Z ≠ 0 and shrink the open to a principal open in the distinct locus.
Every affine equation homogenizes to its total degree; removing line-at-infinity
components in the converse direction only lowers degree and preserves the local
multiplicities. Membership in the l-th power of the point ideal expresses order
at least l. Bounding every such curve is equivalent to bounding the least degree.
This is not a statement about the paper's pluripotential-theoretic conjectures.
Affine point-ideal encoding as in the companion Nagata catalog formalization;
related very-general theorem: openai/math@3344da59991ed94f9ba711217b29c1d760badfa6,
OAI.Nagata.nagata_conjecture. No proof is imported here.
-/
namespace OMA.S_arxiv_1906_08518

abbrev PlanePoly := MvPolynomial (Fin 2) ℂ

noncomputable def pointIdeal (p : Fin 2 → ℂ) : Ideal PlanePoly :=
  Ideal.span (Set.range (fun j : Fin 2 => (MvPolynomial.X j : PlanePoly) - MvPolynomial.C (p j)))

def inOpen {r : ℕ} (G : MvPolynomial (Fin r × Fin 2) ℂ)
    (p : Fin r → Fin 2 → ℂ) : Prop :=
  Function.Injective p ∧ MvPolynomial.eval (fun ij => p ij.1 ij.2) G ≠ 0

theorem main : ∀ r : ℕ, 10 ≤ r → ∀ l : ℕ, 0 < l →
    ∃ G : MvPolynomial (Fin r × Fin 2) ℂ, (∃ p, inOpen G p) ∧
      ∀ p, inOpen G p → ∀ F : PlanePoly, F ≠ 0 → 0 < F.totalDegree →
        (∀ i, F ∈ pointIdeal (p i) ^ l) →
          Real.sqrt (r : ℝ) * (l : ℝ) < (F.totalDegree : ℝ) := by
  sorry

end OMA.S_arxiv_1906_08518


end

-- BEGIN arxiv-1906.08518.R1
section

-- Fixed-degree incidence interfaces adapted from the shared Nagata port of
-- openai/math@3344da59991ed94f9ba711217b29c1d760badfa6.
namespace OMA.R_arxiv_1906_08518_R1
open MvPolynomial OMA.S_arxiv_1906_08518
-- Countable avoidance, square incidence, and nonsquare incidence.
def H1 : Prop := ∀ {r : ℕ} (G : MvPolynomial (Fin r × Fin 2) ℂ), G ≠ 0 → ∃ p, inOpen G p

def H2 : Prop := ∀ (r : ℕ), 10 ≤ r → IsSquare r → ∀ (d : ℕ) (m : Fin r → ℕ), 0 < d → (d : ℝ) * Real.sqrt r ≤ ∑ i, (m i : ℝ) →
      ∃ q : MvPolynomial (Fin r × Fin 2) ℂ, q ≠ 0 ∧
        ∀ p : Fin r → Fin 2 → ℂ, Function.Injective p → ∀ F : PlanePoly, F ≠ 0 →
        F.totalDegree = d → (∀ i, F ∈ pointIdeal (p i) ^ m i) →
        MvPolynomial.eval (fun ij => p ij.1 ij.2) q = 0

def H3 : Prop := ∀ (r : ℕ), 10 ≤ r → ¬ IsSquare r → ∀ (d : ℕ) (m : Fin r → ℕ), 0 < d → (d : ℝ) * Real.sqrt r ≤ ∑ i, (m i : ℝ) →
      ∃ q : MvPolynomial (Fin r × Fin 2) ℂ, q ≠ 0 ∧
        ∀ p : Fin r → Fin 2 → ℂ, Function.Injective p → ∀ F : PlanePoly, F ≠ 0 →
        F.totalDegree = d → (∀ i, F ∈ pointIdeal (p i) ^ m i) →
        MvPolynomial.eval (fun ij => p ij.1 ij.2) q = 0
end OMA.R_arxiv_1906_08518_R1
end
-- STEP arxiv-1906.08518.R1.H1
example : OMA.R_arxiv_1906_08518_R1.H1 := by
  unfold OMA.R_arxiv_1906_08518_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1906.08518.R1.H1
-- STEP arxiv-1906.08518.R1.H2
example : OMA.R_arxiv_1906_08518_R1.H2 := by
  unfold OMA.R_arxiv_1906_08518_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1906.08518.R1.H2
-- END arxiv-1906.08518.R1

-- BEGIN arxiv-1906.08518.R1.H3.R1
section
-- Elliptic marked-section construction and obstruction adapted from OpenAI openai/math
-- 3344da59991ed94f9ba711217b29c1d760badfa6. Test written inline: reduction format allows only H definitions.
namespace OMA.R_arxiv_1906_08518_R1_H3_R1
open Filter Topology OMA.S_arxiv_1906_08518
def H1 : Prop := ∀ (r : ℕ), 10 ≤ r → ¬ IsSquare r → ∀ (d : ℕ) (m : Fin r → ℕ), 0 < d → (d : ℝ)*Real.sqrt r ≤ ∑ i, (m i : ℝ) →
  ¬ (∃ q : MvPolynomial (Fin r × Fin 2) ℂ, q ≠ 0 ∧ ∀ p : Fin r → Fin 2 → ℂ, Function.Injective p → ∀ F : PlanePoly, F ≠ 0 → F.totalDegree = d → (∀ i, F ∈ pointIdeal (p i)^m i) → MvPolynomial.eval (fun ij => p ij.1 ij.2) q = 0) →
  ∃ D M : ℕ, 0 < M ∧ 3 < (D : ℝ)/M ∧ (D : ℝ)/M < Real.sqrt r ∧ ∀ (n : ℕ) (x : Fin 9 → ℝ), Function.Injective x → (∀ i, 0 < x i ∧ x i < 1/2) →
    ∀ᶠ t : ℝ in 𝓝[>] 0, let T := (t : ℂ); let e := fun s : ℝ => ((t ^ s : ℝ) : ℂ);
    let d := ((n*D : ℕ) : ℤ); let m := ((n*M : ℕ) : ℤ); let s := ∑ i, x i;
    let L := e ((s+3*(Real.sqrt r-3))/3); let A := fun (b : ℤ) (c : ℂ) (f : ℂ → ℂ) => f 0 = 0 ∧ (∀ z ≠ 0, DifferentiableAt ℂ f z) ∧ ∀ z ≠ 0, f (T*z) = c*z^(-b)*f z;
    let θ := fun z : ℂ => ∏' k : ℕ, (1-T^k*z);
    let P := fun z : ℂ => if z = 0 then 0 else ∏ i, (θ (z/e (x i))*θ (T*(z/e (x i))⁻¹));
    0 < t ∧ t < 1 ∧ ∃ U : Set ℂ, IsOpen U ∧ 0 ∈ U ∧ ∀ p : Fin (r-9) → ℂ,
      Function.Injective p → (∀ i, p i ∈ U) → ∃ F : Polynomial (ℂ → ℂ), F ≠ 0 ∧
      (∀ j > (d/3).toNat, F.coeff j = 0) ∧ (∀ j : ℕ, if (j : ℤ) ≤ m then
        A (3*(d-3*m)) (L^(d-3*m)*(L^3/(-e s))^(m-j)) (F.coeff j) else
        ∃ f, A (3*(d-3*j)) (L^(d-3*j)) f ∧ (fun z => P z ^ ((j : ℤ)-m).toNat * f z) = F.coeff j) ∧
      ∀ i, ∃ S : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ,
        HasFPowerSeriesAt (fun z => F.sum fun j f => f (e (1/2)*Complex.exp z.1)*(Complex.exp z.2)^j) S (p i,0) ∧ ∀ k < n*M, S k = 0

def H2 : Prop := ∀ (r : ℕ), 10 ≤ r → ¬ IsSquare r → ∀ D M : ℕ, 0 < M → 3 < (D : ℝ)/M → (D : ℝ)/M < Real.sqrt r → ¬ (∀ (n : ℕ) (x : Fin 9 → ℝ), Function.Injective x → (∀ i, 0 < x i ∧ x i < 1/2) →
    ∀ᶠ t : ℝ in 𝓝[>] 0, let T := (t : ℂ); let e := fun s : ℝ => ((t ^ s : ℝ) : ℂ);
    let d := ((n*D : ℕ) : ℤ); let m := ((n*M : ℕ) : ℤ); let s := ∑ i, x i;
    let L := e ((s+3*(Real.sqrt r-3))/3); let A := fun (b : ℤ) (c : ℂ) (f : ℂ → ℂ) => f 0 = 0 ∧ (∀ z ≠ 0, DifferentiableAt ℂ f z) ∧ ∀ z ≠ 0, f (T*z) = c*z^(-b)*f z;
    let θ := fun z : ℂ => ∏' k : ℕ, (1-T^k*z);
    let P := fun z : ℂ => if z = 0 then 0 else ∏ i, (θ (z/e (x i))*θ (T*(z/e (x i))⁻¹));
    0 < t ∧ t < 1 ∧ ∃ U : Set ℂ, IsOpen U ∧ 0 ∈ U ∧ ∀ p : Fin (r-9) → ℂ,
      Function.Injective p → (∀ i, p i ∈ U) → ∃ F : Polynomial (ℂ → ℂ), F ≠ 0 ∧
      (∀ j > (d/3).toNat, F.coeff j = 0) ∧ (∀ j : ℕ, if (j : ℤ) ≤ m then
        A (3*(d-3*m)) (L^(d-3*m)*(L^3/(-e s))^(m-j)) (F.coeff j) else
        ∃ f, A (3*(d-3*j)) (L^(d-3*j)) f ∧ (fun z => P z ^ ((j : ℤ)-m).toNat * f z) = F.coeff j) ∧
      ∀ i, ∃ S : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ,
        HasFPowerSeriesAt (fun z => F.sum fun j f => f (e (1/2)*Complex.exp z.1)*(Complex.exp z.2)^j) S (p i,0) ∧ ∀ k < n*M, S k = 0)
end OMA.R_arxiv_1906_08518_R1_H3_R1
end
-- STEP arxiv-1906.08518.R1.H3.R1.H1
example : OMA.R_arxiv_1906_08518_R1_H3_R1.H1 := by
  unfold OMA.R_arxiv_1906_08518_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1906.08518.R1.H3.R1.H1
-- STEP arxiv-1906.08518.R1.H3.R1.H2
example : OMA.R_arxiv_1906_08518_R1_H3_R1.H2 := by
  unfold OMA.R_arxiv_1906_08518_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-1906.08518.R1.H3.R1.H2
-- END arxiv-1906.08518.R1.H3.R1

-- ANC S arxiv-2009.03418
section

/-! On a conjecture by Anthony Hill (Bojan Mohar, https://arxiv.org/abs/2009.03418).
Credit: @my-other-github-account. Drawing definitions adapted from OpenAI, openai/math
3344da59991ed94f9ba711217b29c1d760badfa6, lean/ComparatorChallenges/CompleteCrossing.lean,
Apache-2.0. Here the crossing formula is stated for all natural orders. -/
namespace OMA.S_arxiv_2009_03418
noncomputable section

abbrev Plane := ℝ × ℝ

structure Graph (Vertex Edge : Type) where
  src : Edge → Vertex
  dst : Edge → Vertex
  loopless : ∀ edge, src edge ≠ dst edge
  simple : ∀ edge other, ((src edge = src other ∧ dst edge = dst other) ∨
    (src edge = dst other ∧ dst edge = src other)) → edge = other

abbrev CompleteEdge (order : ℕ) := {pair : Fin order × Fin order // pair.1 < pair.2}

def completeGraph (order : ℕ) : Graph (Fin order) (CompleteEdge order) where
  src edge := edge.val.1
  dst edge := edge.val.2
  loopless edge := ne_of_lt edge.property
  simple edge other same := by
    rcases same with same | reversed
    · exact Subtype.ext (Prod.ext same.1 same.2)
    · have increasing := edge.property
      have other_increasing := other.property
      rw [reversed.1, reversed.2] at increasing
      exact (lt_asymm increasing other_increasing).elim

variable {Vertex Edge : Type}

structure ContinuousDrawing (graph : Graph Vertex Edge) where
  vertex : Vertex → Plane
  vertex_injective : Function.Injective vertex
  edge : ∀ edge : Edge, Path (vertex (graph.src edge)) (vertex (graph.dst edge))
  edge_injective : ∀ selected, Function.Injective (edge selected)
  interior_avoids_vertices : ∀ selected time, time ∈ Set.Ioo (0 : unitInterval) 1 →
    ∀ other, edge selected time ≠ vertex other

variable {graph : Graph Vertex Edge}

def edgeInterior (drawing : ContinuousDrawing graph) (edge : Edge) : Set Plane :=
  drawing.edge edge '' Set.Ioo (0 : unitInterval) 1

structure ProperCrossing (first second : Set Plane) (point : Plane) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
    point ∈ chart.source ∧ chart point = (0, 0) ∧
    chart '' (chart.source ∩ first) = chart.target ∩ {image | image.2 = 0} ∧
    chart '' (chart.source ∩ second) = chart.target ∩ {image | image.1 = 0}

def crossingPoints (drawing : ContinuousDrawing graph) : Set Plane :=
  {point | ∃ edge other : Edge, edge ≠ other ∧
    point ∈ edgeInterior drawing edge ∧ point ∈ edgeInterior drawing other}

structure AdmissibleDrawing (graph : Graph Vertex Edge) extends ContinuousDrawing graph where
  crossings_finite : (crossingPoints toContinuousDrawing).Finite
  crossings_proper : ∀ edge other, edge ≠ other → ∀ point,
    point ∈ edgeInterior toContinuousDrawing edge →
    point ∈ edgeInterior toContinuousDrawing other →
    ProperCrossing (edgeInterior toContinuousDrawing edge)
      (edgeInterior toContinuousDrawing other) point
  no_triples : ∀ first second third, first ≠ second → first ≠ third → second ≠ third →
    edgeInterior toContinuousDrawing first ∩ edgeInterior toContinuousDrawing second ∩
      edgeInterior toContinuousDrawing third = ∅

def crossingCount (drawing : AdmissibleDrawing graph) : ℕ :=
  drawing.crossings_finite.toFinset.card

def ordinaryCrossingNumber (graph : Graph Vertex Edge) : ℕ :=
  sInf (Set.range (@crossingCount Vertex Edge graph))

def hill (order : ℕ) : ℕ :=
  (order / 2 * ((order - 1) / 2) * ((order - 2) / 2) * ((order - 3) / 2)) / 4

theorem main : ∀ n : ℕ, ordinaryCrossingNumber (completeGraph n) = hill n := by
  sorry

end
end OMA.S_arxiv_2009_03418


end

-- BEGIN arxiv-2009.03418.R1
section

/-! Hill crossing formula: split attainment from the universal lower bound.
Interfaces adapted from OpenAI, openai/math, lean/OAI/Combinatorics/CompleteCrossing/Main.lean,
revision 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
namespace OMA.R_arxiv_2009_03418_R1
open OMA.S_arxiv_2009_03418

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ D : AdmissibleDrawing (completeGraph n), crossingCount D = hill n

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ D : AdmissibleDrawing (completeGraph n), hill n ≤ crossingCount D

lemma small_graph (n : ℕ) (hn : n < 3) : ordinaryCrossingNumber (completeGraph n) = hill n := by
  have he : Subsingleton (CompleteEdge n) := by
    constructor
    intro a b
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> have ha := a.property <;> have hb := b.property <;> have ha1 := a.val.1.isLt <;> have ha2 := a.val.2.isLt <;> have hb1 := b.val.1.isLt <;> have hb2 := b.val.2.isLt <;> change a.val.1.val < a.val.2.val at ha <;> change b.val.1.val < b.val.2.val at hb <;> omega
  have hc (D : AdmissibleDrawing (completeGraph n)) : crossingCount D = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨e,f,h,_,_⟩ := D.crossings_finite.mem_toFinset.mp hp
    exact h (he.elim e f)
  have hhill : hill n = 0 := by simp [hill, show n - 3 = 0 by omega]
  rw [hhill, ordinaryCrossingNumber]
  by_cases h : Nonempty (AdmissibleDrawing (completeGraph n))
  · exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨h.some, hc h.some⟩)
  · have hr : Set.range (@crossingCount _ _ (completeGraph n)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨d, _⟩
      exact h ⟨d⟩
    simp [hr]
end OMA.R_arxiv_2009_03418_R1
end
-- STEP arxiv-2009.03418.R1.H1
example : OMA.R_arxiv_2009_03418_R1.H1 := by
  unfold OMA.R_arxiv_2009_03418_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-2009.03418.R1.H1
-- END arxiv-2009.03418.R1

-- BEGIN arxiv-2009.03418.R1.H2.R2
section

/-! Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6,
CompleteCrossing/{Drawing,Deletion,Hill,Main}. Apache-2.0. -/
namespace OMA.R_arxiv_2009_03418_R1_H2_R2
open OMA.S_arxiv_2009_03418 Set
open scoped BigOperators Classical
noncomputable section
theorem hill_numerator_dvd (n : ℕ) :
    4 ∣ n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) := by
  have h₂ : (n - 2) / 2 = n / 2 - 1 := by omega
  have h₃ : (n - 3) / 2 = (n - 1) / 2 - 1 := by omega
  rw [h₂, h₃]
  convert Nat.mul_dvd_mul (Nat.two_dvd_mul_sub_one (n / 2))
    (Nat.two_dvd_mul_sub_one ((n - 1) / 2)) using 1
  ring

theorem hill_odd (s : ℕ) : hill (2 * s + 1) = (s.choose 2) ^ 2 := by
  have h₀ : (2 * s + 1) / 2 = s := by omega
  have h₁ : (2 * s + 1 - 1) / 2 = s := by omega
  have h₂ : (2 * s + 1 - 2) / 2 = s - 1 := by omega
  have h₃ : (2 * s + 1 - 3) / 2 = s - 1 := by omega
  have hdiv := Nat.two_dvd_mul_sub_one s
  obtain ⟨a, ha⟩ := hdiv
  rw [hill, h₀, h₁, h₂, h₃, Nat.choose_two_right]
  have hp : s * s * (s - 1) * (s - 1) = 4 * a ^ 2 := by nlinarith [ha]
  rw [hp, ha]
  simp

lemma four_mul_hill (n : ℕ) :
    4 * hill n = n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) := by
  exact Nat.mul_div_cancel' (hill_numerator_dvd n)

lemma four_mul_hill_even (s : ℕ) :
    4 * hill (2 * s) = s * (s - 1) ^ 2 * (s - 2) := by
  rw [four_mul_hill]
  have h0 : 2 * s / 2 = s := by omega
  have h1 : (2 * s - 1) / 2 = s - 1 := by omega
  have h2 : (2 * s - 2) / 2 = s - 1 := by omega
  have h3 : (2 * s - 3) / 2 = s - 2 := by omega
  rw [h0, h1, h2, h3]
  ring

lemma four_mul_hill_preceding (s : ℕ) :
    4 * hill (2 * s - 1) = (s - 1) ^ 2 * (s - 2) ^ 2 := by
  rw [four_mul_hill]
  have h0 : (2 * s - 1) / 2 = s - 1 := by omega
  have h1 : (2 * s - 1 - 1) / 2 = s - 1 := by omega
  have h2 : (2 * s - 1 - 2) / 2 = s - 2 := by omega
  have h3 : (2 * s - 1 - 3) / 2 = s - 2 := by omega
  rw [h0, h1, h2, h3]
  ring

lemma hill_deletion_relation (s : ℕ) :
    (2 * s - 4) * hill (2 * s) = 2 * s * hill (2 * s - 1) := by
  have hs : 2 * s - 4 = 2 * (s - 2) := by omega
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  calc
    4 * ((2 * s - 4) * hill (2 * s)) =
        (2 * s - 4) * (4 * hill (2 * s)) := by ring
    _ = (2 * s - 4) * (s * (s - 1) ^ 2 * (s - 2)) := by rw [four_mul_hill_even]
    _ = 2 * s * ((s - 1) ^ 2 * (s - 2) ^ 2) := by rw [hs]; ring
    _ = 4 * (2 * s * hill (2 * s - 1)) := by rw [← four_mul_hill_preceding]; ring

lemma even_lower_bound_of_deletion (s c : ℕ) (hs : 3 ≤ s)
    (h : 2 * s * hill (2 * s - 1) ≤ (2 * s - 4) * c) : hill (2 * s) ≤ c := by
  rw [← hill_deletion_relation] at h
  have hp : 0 < 2 * s - 4 := by omega
  nlinarith

def H1 : Prop := ∀ s : ℕ, 2 ≤ s → ∀ D : AdmissibleDrawing (completeGraph (2*s+1)), (s.choose 2)^2 ≤ crossingCount D

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ D : AdmissibleDrawing (completeGraph (n+1)),
  ∃ A : Fin (n+1) → AdmissibleDrawing (completeGraph n), (∑ v, crossingCount (A v)) ≤ (n+1-4) * crossingCount D
end OMA.R_arxiv_2009_03418_R1_H2_R2
end
-- STEP arxiv-2009.03418.R1.H2.R2.H2
example : OMA.R_arxiv_2009_03418_R1_H2_R2.H2 := by
  unfold OMA.R_arxiv_2009_03418_R1_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-2009.03418.R1.H2.R2.H2
-- END arxiv-2009.03418.R1.H2.R2

-- BEGIN arxiv-2009.03418.R1.H2.R2.H1.R1
section
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, CompleteCrossing. Apache-2.0. -/
namespace OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1
open OMA.S_arxiv_2009_03418
open scoped Classical BigOperators
noncomputable section
def H1 : Prop := ∀ s : ℕ, 2 ≤ s →
  let n := 2*s+1
  let T := Fin n → Fin n → Fin n → Fin n → ℝ
  let good := fun (J : T) =>
    ∃ orders : ∀ i : Fin n, LinearOrder {j : Fin n // j ≠ i},
      (∀ i k q, J i i k q = 0) ∧ (∀ i p k, J i p k k = 0) ∧
      (∀ i p k q, J p i k q = -J i p k q) ∧ (∀ i p k q, J i p q k = -J i p k q) ∧
      (∀ i p k q, J k q i p = -J i p k q) ∧
      (∀ i (p q : {j : Fin n // j ≠ i}), J i p.val i q.val = (if @LT.lt _ (orders i).toLT p q then 1/2 else if @LT.lt _ (orders i).toLT q p then -(1/2) else 0)) ∧
      (∀ z z' : Fin n → Fin n → ℝ, (∀ v, ((∑ i, z i v) - ∑ p, z v p) = 0) → (∀ v, ((∑ i, z' i v) - ∑ p, z' v p) = 0) → (∑ i, ∑ p, ∑ k, ∑ q, J i p k q * z i p * z' k q) = 0)
  let supp := fun (J : T) => (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun a =>
      a.1.1 < a.1.2 ∧ a.2.1 < a.2.2 ∧
      a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧
      a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2 ∧
      J a.1.1 a.1.2 a.2.1 a.2.2 ≠ 0
  ∀ J : T, good J → 2*(s.choose 2)^2 ≤ (supp J).card

def H2 : Prop := ∀ s : ℕ, 2 ≤ s →
  let n := 2*s+1
  let T := Fin n → Fin n → Fin n → Fin n → ℝ
  let good := fun (J : T) =>
    ∃ orders : ∀ i : Fin n, LinearOrder {j : Fin n // j ≠ i},
      (∀ i k q, J i i k q = 0) ∧ (∀ i p k, J i p k k = 0) ∧
      (∀ i p k q, J p i k q = -J i p k q) ∧ (∀ i p k q, J i p q k = -J i p k q) ∧
      (∀ i p k q, J k q i p = -J i p k q) ∧
      (∀ i (p q : {j : Fin n // j ≠ i}), J i p.val i q.val = (if @LT.lt _ (orders i).toLT p q then 1/2 else if @LT.lt _ (orders i).toLT q p then -(1/2) else 0)) ∧
      (∀ z z' : Fin n → Fin n → ℝ, (∀ v, ((∑ i, z i v) - ∑ p, z v p) = 0) → (∀ v, ((∑ i, z' i v) - ∑ p, z' v p) = 0) → (∑ i, ∑ p, ∑ k, ∑ q, J i p k q * z i p * z' k q) = 0)
  let supp := fun (J : T) => (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun a =>
      a.1.1 < a.1.2 ∧ a.2.1 < a.2.2 ∧
      a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧
      a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2 ∧
      J a.1.1 a.1.2 a.2.1 a.2.2 ≠ 0
  ∀ D : AdmissibleDrawing (completeGraph n), ∃ J : T, good J ∧ (supp J).card ≤ 2*crossingCount D
end OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1
end
-- STEP arxiv-2009.03418.R1.H2.R2.H1.R1.H1
example : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1.H1 := by
  unfold OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-2009.03418.R1.H2.R2.H1.R1.H1
-- END arxiv-2009.03418.R1.H2.R2.H1.R1

-- BEGIN arxiv-2009.03418.R1.H2.R2.H1.R1.H2.R1
section
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, CompleteCrossing. Apache-2.0. -/
namespace OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1
open OMA.S_arxiv_2009_03418
open scoped Classical BigOperators
noncomputable section
def H1 : Prop := ∀ n : ℕ,
  let P := fun (A : AdmissibleDrawing (completeGraph n)) =>
    (∀ e f : CompleteEdge n, e ≠ f → (e.1.1 = f.1.1 ∨ e.1.1 = f.1.2 ∨ e.1.2 = f.1.1 ∨ e.1.2 = f.1.2) → Disjoint (edgeInterior A.toContinuousDrawing e) (edgeInterior A.toContinuousDrawing f)) ∧
    ∀ e, ∃ m : ℕ, 0 < m ∧ ∃ k : Fin (m+1) → unitInterval, StrictMono k ∧ k 0 = 0 ∧ k (Fin.last m) = 1 ∧ (∀ i, A.edge e (k i) ∉ crossingPoints A.toContinuousDrawing) ∧ ∀ i : Fin m, ∀ t : unitInterval, k i.castSucc ≤ t → t ≤ k i.succ → let a := k i.castSucc; let b := k i.succ; let u := ((t:ℝ)-a)/((b:ℝ)-a); A.edge e t = (1-u) • A.edge e a + u • A.edge e b
  ∀ D : AdmissibleDrawing (completeGraph n), ∃ A, P A ∧ crossingCount A ≤ crossingCount D

def H2 : Prop := ∀ s : ℕ, 2 ≤ s →
  let n := 2*s+1
  let P := fun (A : AdmissibleDrawing (completeGraph n)) =>
    (∀ e f : CompleteEdge n, e ≠ f → (e.1.1 = f.1.1 ∨ e.1.1 = f.1.2 ∨ e.1.2 = f.1.1 ∨ e.1.2 = f.1.2) → Disjoint (edgeInterior A.toContinuousDrawing e) (edgeInterior A.toContinuousDrawing f)) ∧
    ∀ e, ∃ m : ℕ, 0 < m ∧ ∃ k : Fin (m+1) → unitInterval, StrictMono k ∧ k 0 = 0 ∧ k (Fin.last m) = 1 ∧ (∀ i, A.edge e (k i) ∉ crossingPoints A.toContinuousDrawing) ∧ ∀ i : Fin m, ∀ t : unitInterval, k i.castSucc ≤ t → t ≤ k i.succ → let a := k i.castSucc; let b := k i.succ; let u := ((t:ℝ)-a)/((b:ℝ)-a); A.edge e t = (1-u) • A.edge e a + u • A.edge e b
  let T := Fin n → Fin n → Fin n → Fin n → ℝ
  let good := fun (J : T) =>
    ∃ orders : ∀ i : Fin n, LinearOrder {j : Fin n // j ≠ i},
      (∀ i k q, J i i k q = 0) ∧ (∀ i p k, J i p k k = 0) ∧
      (∀ i p k q, J p i k q = -J i p k q) ∧ (∀ i p k q, J i p q k = -J i p k q) ∧
      (∀ i p k q, J k q i p = -J i p k q) ∧
      (∀ i (p q : {j : Fin n // j ≠ i}), J i p.val i q.val = (if @LT.lt _ (orders i).toLT p q then 1/2 else if @LT.lt _ (orders i).toLT q p then -(1/2) else 0)) ∧
      (∀ z z' : Fin n → Fin n → ℝ, (∀ v, ((∑ i, z i v) - ∑ p, z v p) = 0) → (∀ v, ((∑ i, z' i v) - ∑ p, z' v p) = 0) → (∑ i, ∑ p, ∑ k, ∑ q, J i p k q * z i p * z' k q) = 0)
  let supp := fun (J : T) => (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun a => let x := a.1; let y := a.2;
      x.1 < x.2 ∧ y.1 < y.2 ∧
      x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧
      x.2 ≠ y.1 ∧ x.2 ≠ y.2 ∧
      J x.1 x.2 y.1 y.2 ≠ 0
  ∀ A : AdmissibleDrawing (completeGraph n), P A → ∃ J : T, good J ∧ (supp J).card ≤ 2*crossingCount A
end OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1
end
-- STEP arxiv-2009.03418.R1.H2.R2.H1.R1.H2.R1.H1
example : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-2009.03418.R1.H2.R2.H1.R1.H2.R1.H1
-- STEP arxiv-2009.03418.R1.H2.R2.H1.R1.H2.R1.H2
example : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H2 := by
  unfold OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP arxiv-2009.03418.R1.H2.R2.H1.R1.H2.R1.H2
-- END arxiv-2009.03418.R1.H2.R2.H1.R1.H2.R1
