import Mathlib
set_option maxHeartbeats 40000

-- ANC S wpc-prouhet-tarry-escott
section

/-!
# Ideal solutions of the Prouhet–Tarry–Escott problem

Source: https://en.wikipedia.org/wiki/Prouhet%E2%80%93Tarry%E2%80%93Escott_problem
Credit: @Andyi955

The Prouhet–Tarry–Escott problem asks for two disjoint multisets `A` and `B` of `n` integers each
whose first `k` power sums agree, that is `∑ a ∈ A, a ^ i = ∑ b ∈ B, b ^ i` for every
`i = 1, …, k`. It is known that `n` must be strictly greater than `k`, and solutions with
`k = n - 1` are called *ideal solutions*.

The source indexes by the size `n = k + 1` of each multiset, and reports that ideal solutions are
known for `3 ≤ n ≤ 10` and for `n = 12`, while no ideal solution is known for `n = 11` or for
`n ≥ 13`. The question posed in the catalogue is whether ideal solutions exist for every degree,
which is `main` below with the same indexing: `k` is the degree and each multiset has `k + 1`
elements.
-/

namespace OMA.S_wpc_prouhet_tarry_escott

/-- `IsIdealSolution k A B` holds when `A` and `B` are disjoint multisets of `k + 1` integers each
whose power sums agree for every exponent `i` with `1 ≤ i ≤ k`. Such a pair is an *ideal solution
of degree `k`*: for multisets of `k + 1` integers the exponent `k` is the largest one for which
agreement can be asked. -/
def IsIdealSolution (k : ℕ) (A B : Multiset ℤ) : Prop :=
  A.card = k + 1 ∧ B.card = k + 1 ∧ Disjoint A B ∧
    ∀ i ∈ Finset.Icc 1 k,
      (A.map (fun a => a ^ i)).sum = (B.map (fun b => b ^ i)).sum

/-- **Prouhet–Tarry–Escott problem**: for every degree `k` there are two disjoint multisets of
`k + 1` integers each whose power sums agree up to exponent `k`.

The source states this by size: ideal solutions are known for `3 ≤ n ≤ 10` and `n = 12`, and none
is known for `n = 11` or `n ≥ 13`, so the case `k = 10` and all `k ≥ 12` are open. -/
theorem main : ∀ k : ℕ, ∃ A B : Multiset ℤ, IsIdealSolution k A B := by
  sorry

end OMA.S_wpc_prouhet_tarry_escott


end

-- BEGIN wpc-prouhet-tarry-escott.R1
section

/-!
Reduction wpc-prouhet-tarry-escott.R1: ideal Prouhet–Tarry–Escott solutions, split by degree.

H1 is the classical range: ideal solutions are known for every degree `k ≤ 9` and for `k = 11`
(sizes `n = k + 1 ≤ 10` and `n = 12`; Prouhet, Tarry, Escott, Letac, Smyth, Kuosa, Meyrignac and
Chen). These are known cases, not progress on the problem.
H2 is the open remainder: degree `10` and every degree `k ≥ 12`.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1

open OMA.S_wpc_prouhet_tarry_escott (IsIdealSolution)

/-- Ideal solutions exist in every degree `k ≤ 9` and in degree `11`. -/
def H1 : Prop :=
  ∀ k : ℕ, (k ≤ 9 ∨ k = 11) → ∃ A B : Multiset ℤ, IsIdealSolution k A B

/-- The open remainder: degree `10` and every degree `k ≥ 12`. -/
def H2 : Prop :=
  ∀ k : ℕ, (k = 10 ∨ 12 ≤ k) → ∃ A B : Multiset ℤ, IsIdealSolution k A B
end OMA.R_wpc_prouhet_tarry_escott_R1
end
-- STEP wpc-prouhet-tarry-escott.R1.H1
example : OMA.R_wpc_prouhet_tarry_escott_R1.H1 := by
  unfold OMA.R_wpc_prouhet_tarry_escott_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-prouhet-tarry-escott.R1.H1
-- END wpc-prouhet-tarry-escott.R1

-- ANC S wpc-vp-vs-vnp
section

/-!
# VP versus VNP (Valiant's conjecture)

Source: https://en.wikipedia.org/wiki/VP_vs._VNP_problem
Credit: @my-other-github-account (statement adaptation, not a claimed proof).

Definitions adapted from OpenAI, math, lean/ComparatorChallenges/VPVNP.lean,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
Copyright OpenAI. License: https://www.apache.org/licenses/LICENSE-2.0
Changes: namespace and conjecture phrasing; arbitrary finite variable types
rather than the source theorem's fixed Fin n × Bool variable types.

We use the nonuniform exact-circuit reading over any fixed field. A family
has polynomially bounded arity and degree; its VNP verifier has polynomially
many Boolean witness variables. The conclusion exhibits a VNP family not
in VP. No permanent-completeness equivalence is asserted, so the restriction
to characteristic different from two needed for that equivalence is absent.
Subtraction and free scalar/variable inputs do not change polynomial-size
circuit classes. Arbitrary finite variable types allow renaming variables
without committing to a particular arity function.
-/

namespace OMA.S_wpc_vp_vs_vnp

open scoped Classical

/-- A table of `s` binary gates computes `p`. Variables and scalars are free, and the
output and later gates may reuse any previously available value. -/
def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

/-- A polynomial bound uniform in all sufficiently large indices. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

/-- At each index a family has its own finite type of indeterminates. -/
abbrev Family (F : Type*) [Field F] (σ : ℕ → Type) := (n : ℕ) → MvPolynomial (σ n) F

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- Arity and total degree grow at most polynomially with the index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- VP consists of polynomial families computed by polynomial-size exact circuits. -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, Computes (s n) (p n)

/-- A VNP family sums a VP verifier over all Boolean assignments to its witness variables. -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n)) (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧ ∀ n,
      p n = ∑ y : W n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0))) (g n)


/-- Valiant's conjecture over every fixed field. -/
theorem main : ∀ (F : Type) [Field F],
    ∃ (σ : ℕ → Type) (inst : ∀ n, Fintype (σ n)) (p : Family F σ),
      @IsVNP F _ σ inst p ∧ ¬ @IsVP F _ σ inst p := by
  sorry

end OMA.S_wpc_vp_vs_vnp


end

-- BEGIN wpc-vp-vs-vnp.R1
section

/-! Directed Hamiltonian cycles, including the one-vertex loop.
Family adapted from OpenAI math, lean/OAI/Computability/VPVNP/Hamiltonian.lean,
3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). The two obligations
separate Boolean verification from an exact arithmetic circuit lower bound. -/
namespace OMA.R_wpc_vp_vs_vnp_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical

def H1 : Prop := ∀ (F : Type) [Field F],
  IsVNP (σ := fun n => Fin n × Fin n) (fun n => (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) F)))

def H2 : Prop := ∀ (F : Type) [Field F] (A d N : ℕ), ∃ n ≥ N, ∀ s ≤ A * n ^ d,
  ¬ Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) F))
end OMA.R_wpc_vp_vs_vnp_R1
end
-- STEP wpc-vp-vs-vnp.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H1
-- END wpc-vp-vs-vnp.R1

-- BEGIN wpc-vp-vs-vnp.R1.H2.R1
section

/-! Section 1 of "VP and VNP differ over every field" (OpenAI math,
3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0): a lower bound for the directed
Hamiltonian-cycle polynomial needs only countable algebraically closed fields, because an
exact circuit over any field can be relabeled, gate for gate, over such a field. -/
namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical

def H1 : Prop := ∀ (F : Type) [Field F], ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ Countable K ∧
  ∀ n s : ℕ, Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) F)) →
    Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) K))

def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K] (A d N : ℕ), ∃ n ≥ N, ∀ s ≤ A * n ^ d,
  ¬ Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin n × Fin n) K))
end OMA.R_wpc_vp_vs_vnp_R1_H2_R1
end
-- STEP wpc-vp-vs-vnp.R1.H2.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1_H2_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H2.R1.H1
-- END wpc-vp-vs-vnp.R1.H2.R1

-- BEGIN wpc-vp-vs-vnp.R1.H2.R1.H2.R1
section
/-! Adapted from OpenAI math@3344da59991ed94f9ba711217b29c1d760badfa6, OAI/Computability/VPVNP/{UniversalMachine,PairedFamily,HamiltonianHardness,Separation}.lean, Apache-2.0. -/
namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical
def H1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K]
    (p : Family K (fun n => Fin n × Bool)), IsVNP p → ∃ e M : ℕ,
    ∀ n ≥ M, ∃ m ≥ n, m ≤ n ^ e ∧ ∀ s, Computes s (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) => 0 < m ∧ π.IsCycleOn Set.univ),
      ∏ i, (MvPolynomial.X (i, π i) : MvPolynomial (Fin m × Fin m) K)) → Computes s (p n)
def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K],
  ∃ p : Family K (fun n => Fin n × Bool), IsVNP p ∧ ∀ A d N : ℕ,
  ∃ n ≥ N, ∀ s ≤ A * n ^ d, ¬ Computes s (p n)
end OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1
end
-- STEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H1
-- END wpc-vp-vs-vnp.R1.H2.R1.H2.R1

-- BEGIN wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1
section
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0, Copyright OpenAI. -/
namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1
open OMA.S_wpc_vp_vs_vnp
open scoped Classical
def H1 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] (X I J : Type) [Fintype X] [Fintype I] [Fintype J]
  (T : X → I → J → Type) [∀ x i j, Fintype (T x i j)] (Y : ℕ) (f : R →ₗ[k] k)
  (l : J → R) (c : X → I → J → ℕ) (g : ∀ x i j, T x i j → R),
  f 1 = 1 →
  (∀ x i j, ∑ z, g x i j z = (c x i j : R)) →
  (∑ x, ∏ i, ∑ j, l j * (c x i j : R)) = (Y : R) →
  (Y : k) = 1 + ∑ x, ∑ h : I → J, ∑ z : (i : I) → T x i (h i), f (∏ i, l (h i) * g x i (h i) (z i)) → False
def H2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K],
  ∃ u : (n : ℕ) → (Fin n → Bool) → ℕ, let p : Family K (fun n => Fin n × Bool) := (fun n => ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i))
  IsVNP p ∧ ∀ C : ℕ, 1 ≤ C → (∀ N, ∃ n ≥ N, ∃ s ≤ n^C, Computes s (p n)) →
  ∃ (k R : Type) (_ : Field k) (_ : CommRing R) (_ : Algebra k R) (X I J : Type) (_ : Fintype X) (_ : Fintype I) (_ : Fintype J)
  (T : X → I → J → Type) (_ : ∀ x i j, Fintype (T x i j)) (Y : ℕ) (f : R →ₗ[k] k)
  (l : J → R) (c : X → I → J → ℕ) (g : ∀ x i j, T x i j → R),
   f 1 = 1 ∧
   (∀ x i j, ∑ z, g x i j z = (c x i j : R)) ∧
   (∑ x, ∏ i, ∑ j, l j * (c x i j : R)) = (Y : R) ∧
   (Y : k) = 1 + ∑ x, ∑ h : I → J, ∑ z : (i : I) → T x i (h i), f (∏ i, l (h i) * g x i (h i) (z i))
end OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1
end
-- STEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1.H1
example : OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1.H1
-- END wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1
