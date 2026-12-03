import Mathlib
import FormalConjectures.GreensOpenProblems.«100»
import FormalConjectures.GreensOpenProblems.«14»
import FormalConjectures.Wikipedia.FortuneConjecture
import FormalConjectures.Wikipedia.Gilbreath
import FormalConjectures.Wikipedia.GoodmanConjecture
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option maxHeartbeats 40000

-- BEGIN FortuneConjecture.fortune_conjecture.R1
section

-- Reduction FortuneConjecture.fortune_conjecture.R1 of Fortune's conjecture
-- Credit: @marcusbuffett

/-!
# Fortune's conjecture: the classical square bound criterion, and the open rest

The `n`-th Fortunate number `q = F n` is the least `m > 1` with `P + m` prime, where `P` is the
primorial of the `(n+1)`-st prime `p = nth Prime n`.

* `H1` (classical, provable): if `F n < (nth Prime (n + 1)) ^ 2` then `F n` is prime. Every prime
  `r ≤ p` divides `P`, so a prime factor `r ≤ p` of `q` would divide the prime `P + q` and equal
  it, which is impossible as `r ≤ q < P + q`. Hence every prime factor of `q` is at least the next
  prime, and a composite `q` is at least its square.
* `H2` (open): `F n < (nth Prime (n + 1)) ^ 2` for every `n`. This is a statement about the gap
  after a primorial; heuristically `F n` is of the order of `p`, but no unconditional bound of
  this kind is known.

This is the standard partial result quoted for the conjecture, not progress on it.
-/

namespace OMA.R_FortuneConjecture_fortune_conjecture_R1

/-- Classical: a Fortunate number below the square of the next prime is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, FortuneConjecture.fortunateNumber n < (Nat.nth Nat.Prime (n + 1)) ^ 2 →
    (FortuneConjecture.fortunateNumber n).Prime

/-- Open: every Fortunate number is below the square of the next prime. -/
def H2 : Prop :=
  ∀ n : ℕ, FortuneConjecture.fortunateNumber n < (Nat.nth Nat.Prime (n + 1)) ^ 2
end OMA.R_FortuneConjecture_fortune_conjecture_R1
end
-- STEP FortuneConjecture.fortune_conjecture.R1.H1
example : OMA.R_FortuneConjecture_fortune_conjecture_R1.H1 := by
  unfold OMA.R_FortuneConjecture_fortune_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP FortuneConjecture.fortune_conjecture.R1.H1
-- END FortuneConjecture.fortune_conjecture.R1

-- BEGIN Gilbreath.gilbreath_conjecture.R1
section

-- Reduction Gilbreath.gilbreath_conjecture.R1 of Gilbreath's conjecture
-- Credit: @marcusbuffett

/-!
# Gilbreath's conjecture: the first 500 rows, and the open rest

Start with the primes and repeatedly take absolute differences of neighbours; the conjecture
says that every row after the first begins with `1`.

* `H1`: rows `1` to `500` begin with `1`. Checked inside the Lean kernel from a verified table of
  the first 501 primes.
* `H2`: every later row begins with `1`. This is the open conjecture (Odlyzko verified it for
  about `3.4 * 10 ^ 11` rows; the range here is only what is cheap in the kernel).
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ k : ℕ+, (k : ℕ) ≤ 500 → Gilbreath.d k 0 = 1

/-- The open part. -/
def H2 : Prop :=
  ∀ k : ℕ+, 500 < (k : ℕ) → Gilbreath.d k 0 = 1
end OMA.R_Gilbreath_gilbreath_conjecture_R1
end
-- STEP Gilbreath.gilbreath_conjecture.R1.H1
example : OMA.R_Gilbreath_gilbreath_conjecture_R1.H1 := by
  unfold OMA.R_Gilbreath_gilbreath_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Gilbreath.gilbreath_conjecture.R1.H1
-- END Gilbreath.gilbreath_conjecture.R1

-- BEGIN GoodmanConjecture.goodman_conjecture.R1
section

/-!
# Goodman's conjecture: the p-valent coefficient bound

The target quantifies over all valencies `p`. The pinned module proves the bridge
`goodmanBound_one`: for `p = 1` the Goodman bound simplifies exactly to `n * ‖coeff f 1‖`.
This reduction separates that proved simplification from the two genuinely open coefficient
bounds: the univalent (`p = 1`) Bieberbach-type case and the remaining `p ≥ 2` case.
-/

open GoodmanConjecture

-- Reduction GoodmanConjecture.goodman_conjecture.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_GoodmanConjecture_goodman_conjecture_R1

/-- Open core, valency one: the classical Bieberbach-type coefficient bound. -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ, ∀ n : ℕ, IsPValent f 1 → IsNormalized f → 1 < n →
    ‖coeff f n‖ ≤ n * ‖coeff f 1‖

/-- Open core, higher valency: the coefficient bound for every `p ≥ 2`. -/
def H2 : Prop :=
  ∀ f : ℂ → ℂ, ∀ p n : ℕ, 2 ≤ p → IsPValent f p → IsNormalized f → p < n →
    ‖coeff f n‖ ≤ goodmanBound f p n
end OMA.R_GoodmanConjecture_goodman_conjecture_R1
end
-- STEP GoodmanConjecture.goodman_conjecture.R1.H1
example : OMA.R_GoodmanConjecture_goodman_conjecture_R1.H1 := by
  unfold OMA.R_GoodmanConjecture_goodman_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP GoodmanConjecture.goodman_conjecture.R1.H1
-- END GoodmanConjecture.goodman_conjecture.R1

-- BEGIN Green100.green_100.parts.i.R1
section

/-!
# Reduction of non-soficity to a cellular-automaton counterexample

The first obligation is supplied mathematically by OpenAI's *A Counterexample to
Kaplansky's Direct-Finiteness Conjecture in Characteristic Two* (2026), whose
Lean artifact is `OAI.OddKaplansky.main_theorem` at openai/math commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. That theorem gives a finite field,
a group, and a linear cellular automaton that is injective but not surjective.
The second obligation is the sofic surjunctivity theorem of Gromov (1999) and
Weiss (2000): a sofic group admits no such automaton over a finite alphabet.

The bridge below uses the cellular-automaton convention in the cited OpenAI
artifact. The two mathematical inputs remain independent obligations, and the
main theorem transports their contradiction to the exact `IsSofic` statement
of Green 100(i).
-/

namespace OMA.R_Green100_green_100_parts_i_R1

open Green100

/-- An explicit witness to failure of surjunctivity over a finite field. The
cellular map is written inline, as in OpenAI's `OAI.OddKaplansky.cellular`. -/
def H1 : Prop :=
  ∃ (K : Type) (fK : Field K) (ftK : Fintype K) (G : Type) (gG : Group G),
    letI := fK
    letI := ftK
    letI := gG
    ∃ b : MonoidAlgebra K G,
      Function.Injective (fun (x : G → K) (g : G) =>
        b.coeff.sum fun u c => c * x (g * u)) ∧
      ¬ Function.Surjective (fun (x : G → K) (g : G) =>
        b.coeff.sum fun u c => c * x (g * u))

/-- Gromov-Weiss surjunctivity, restricted to the linear cellular automata
coming from finite-field group algebras. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (G : Type) [Group G], IsSofic G →
    ∀ b : MonoidAlgebra K G,
      Function.Injective (fun (x : G → K) (g : G) =>
        b.coeff.sum fun u c => c * x (g * u)) →
      Function.Surjective (fun (x : G → K) (g : G) =>
        b.coeff.sum fun u c => c * x (g * u))
end OMA.R_Green100_green_100_parts_i_R1
end
-- STEP Green100.green_100.parts.i.R1.H1
example : OMA.R_Green100_green_100_parts_i_R1.H1 := by
  unfold OMA.R_Green100_green_100_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.parts.i.R1.H1
-- STEP Green100.green_100.parts.i.R1.H2
example : OMA.R_Green100_green_100_parts_i_R1.H2 := by
  unfold OMA.R_Green100_green_100_parts_i_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.parts.i.R1.H2
-- END Green100.green_100.parts.i.R1

-- BEGIN Green100.green_100.parts.i.R1.H2.R1
section

/-! Separate permutation amplification from the finite rank obstruction of Elek and
Szabó. The unrestricted linear cellular map is the algebraic dual of right
multiplication on the group algebra, including when the group is infinite. -/
namespace OMA.R_Green100_green_100_parts_i_R1_H2_R1
open Green100 Finset
open scoped Classical

/-- Simultaneous separation and multiplication on a large set of points in a
finite permutation model. The integer parameter specifies the error tolerance. -/
def H1 : Prop := ∀ (G : Type) [Group G], IsSofic G → ∀ (F : Finset G) (k : ℕ),
  ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)) (U : Finset (Fin n)),
    k*(n-U.card) < n ∧ ∀ i ∈ U, θ 1 i = i ∧ Set.InjOn (fun g => θ g i) F ∧
      ∀ g ∈ F, ∀ h ∈ F, θ (g*h) i = θ g (θ h i)

/-- A failure of direct finiteness forces a positive proportion of bad points.
This is a finite-dimensional rank estimate, without a soficity assumption. -/
def H2 : Prop := ∀ (K G : Type) [Field K] [Fintype K] [Group G] (a b : MonoidAlgebra K G),
  a*b = 1 → b*a ≠ 1 → ∃ (F : Finset G) (k : ℕ),
    ∀ (n : ℕ) (θ : G → Equiv.Perm (Fin n)) (U : Finset (Fin n)),
      (∀ i ∈ U, θ 1 i = i ∧ Set.InjOn (fun g => θ g i) F ∧
        ∀ g ∈ F, ∀ h ∈ F, θ (g*h) i = θ g (θ h i)) → n ≤ k*(n-U.card)
end OMA.R_Green100_green_100_parts_i_R1_H2_R1
end
-- STEP Green100.green_100.parts.i.R1.H2.R1.H1
example : OMA.R_Green100_green_100_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Green100_green_100_parts_i_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.parts.i.R1.H2.R1.H1
-- STEP Green100.green_100.parts.i.R1.H2.R1.H2
example : OMA.R_Green100_green_100_parts_i_R1_H2_R1.H2 := by
  unfold OMA.R_Green100_green_100_parts_i_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.parts.i.R1.H2.R1.H2
-- END Green100.green_100.parts.i.R1.H2.R1

-- BEGIN Green100.green_100.parts.ii.R1
section

/-! A finite-relator reduction of Green 100, part II. -/

-- Problem: Green100.green_100.parts.ii
-- Credit: @sobrien032
-- A finite-presentation criterion using Green's normalized Hilbert–Schmidt distance.
-- Gao–Yu–Zhi, arXiv:2610.10248v2, Proposition 4.2, gives a candidate for the second step.

namespace OMA.R_Green100_green_100_parts_ii_R1

/-- A hyperlinear group admits arbitrarily accurate unitary models of any finite
list of relators, with a chosen nonidentity word still separated from the identity. -/
def H1 : Prop :=
  ∀ (k : ℕ) (R : Finset (List (Fin k × Bool))) (w : List (Fin k × Bool))
    (G : Type) [Group G] (s : Fin k → G), Green100.IsHyperlinear G →
    (∀ r ∈ R, FreeGroup.lift s (FreeGroup.mk r) = 1) →
    FreeGroup.lift s (FreeGroup.mk w) ≠ 1 →
    ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (u : Fin k → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ r ∈ R, Green100.hsDist (FreeGroup.lift u (FreeGroup.mk r)) 1 < δ) ∧
      1 / 8 < Green100.hsDist (FreeGroup.lift u (FreeGroup.mk w)) 1

/-- Finite relators and a word that survives in an exact group model but
collapses in every sufficiently accurate unitary model, uniformly in dimension. -/
def H2 : Prop :=
  ∃ (k : ℕ) (R : Finset (List (Fin k × Bool))) (w : List (Fin k × Bool)),
    (∃ (G : Type) (_ : Group G) (s : Fin k → G),
      (∀ r ∈ R, FreeGroup.lift s (FreeGroup.mk r) = 1) ∧
      FreeGroup.lift s (FreeGroup.mk w) ≠ 1) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (u : Fin k → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ r ∈ R, Green100.hsDist (FreeGroup.lift u (FreeGroup.mk r)) 1 < δ) →
      Green100.hsDist (FreeGroup.lift u (FreeGroup.mk w)) 1 ≤ 1 / 8
end OMA.R_Green100_green_100_parts_ii_R1
end
-- STEP Green100.green_100.parts.ii.R1.H1
example : OMA.R_Green100_green_100_parts_ii_R1.H1 := by
  unfold OMA.R_Green100_green_100_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.parts.ii.R1.H1
-- END Green100.green_100.parts.ii.R1

-- BEGIN Green100.green_100.parts.ii.R1.H2.R1
section

/-! From Gao–Yu–Zhi's group representation criterion to uniform approximate triviality. -/

-- Problem: Green100.green_100.parts.ii.R1.H2
-- Credit: @sobrien032
-- Gao–Yu–Zhi, arXiv:2610.10248v2, Lemma 2.2 and Proposition 4.2.
-- Gao–Yu–Zhi’s raw relators for Λ supply the proposed R. Its zero-based generator 72 is J.

namespace OMA.R_Green100_green_100_parts_ii_R1_H2_R1

open Filter Green100
open scoped Topology

/-- Compactness for a fixed finite presentation. Killing the marked word in every
unitary sequence quotient gives a dimension-independent tolerance for each target error. -/
def H1 : Prop :=
  ∀ (k : ℕ) (R : Finset (List (Fin k × Bool))) (w : FreeGroup (Fin k)),
    let S := FreeGroup.mk '' (↑R : Set (List (Fin k × Bool)))
    (∀ (d : ℕ → ℕ), (∀ i, 0 < d i) →
      let U := (i : ℕ) → Matrix.unitaryGroup (Fin (d i)) ℂ
      let N := Subgroup.normalClosure {x : U |
        Tendsto (fun i => hsDist (x i) 1) (hyperfilter ℕ) (𝓝 0)}
      ∀ ρ : PresentedGroup S →* U ⧸ N, ρ (PresentedGroup.mk S w) = 1) →
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ), 0 < n → ∀ u : Fin k → Matrix.unitaryGroup (Fin n) ℂ,
        (∀ r ∈ R, hsDist (FreeGroup.lift u (FreeGroup.mk r)) 1 ≤ δ) →
        hsDist (FreeGroup.lift u w) 1 < η

/-- Find a 74-generator presentation in which generator 72 survives and every
representation into the indicated unitary sequence quotients kills it. -/
def H2 : Prop :=
  ∃ R : Finset (List (Fin 74 × Bool)),
    let S := FreeGroup.mk '' (↑R : Set (List (Fin 74 × Bool)))
    let J := FreeGroup.of (72 : Fin 74)
    PresentedGroup.mk S J ≠ 1 ∧
    ∀ (d : ℕ → ℕ), (∀ i, 0 < d i) →
      let U := (i : ℕ) → Matrix.unitaryGroup (Fin (d i)) ℂ
      let N := Subgroup.normalClosure {x : U |
        Tendsto (fun i => hsDist (x i) 1) (hyperfilter ℕ) (𝓝 0)}
      ∀ ρ : PresentedGroup S →* U ⧸ N, ρ (PresentedGroup.mk S J) = 1
end OMA.R_Green100_green_100_parts_ii_R1_H2_R1
end
-- STEP Green100.green_100.parts.ii.R1.H2.R1.H1
example : OMA.R_Green100_green_100_parts_ii_R1_H2_R1.H1 := by
  unfold OMA.R_Green100_green_100_parts_ii_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.parts.ii.R1.H2.R1.H1
-- END Green100.green_100.parts.ii.R1.H2.R1

-- BEGIN Green100.green_100.parts.ii.R1.H2.R1.H2.R1
section

/-! A group action detecting the central involution, and the finite presentation to which it applies. -/
-- Problem: Green100.green_100.parts.ii.R1.H2.R1.H2
-- Credit: @sobrien032
-- Source for the group and twisting relation: Gao–Yu–Zhi, arXiv:2610.10248v2, §§4–5.

namespace OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1

open Green100 Filter
open scoped Topology commutatorElement

/-- A point stabilizer and a moved translate give two copies agreeing on the stabilizer
and an involution detected by a representation of the twisting relation. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] (X : Type) [MulAction Q X] (x : X) (h t : Q),
    h • x = x → h • (t • x) ≠ t • x →
    ∃ (G : Type) (_ : Group G) (a b : Q →* G) (j z : G),
      (∀ q, q • x = x → a q = b q) ∧ j ≠ 1 ∧ j ^ 2 = 1 ∧
      (∀ q, Commute j (a q) ∧ Commute j (b q)) ∧ Commute j z ∧
      (let w := ⁅a h, b t * (a t)⁻¹⁆; z * w * z⁻¹ = w * j)

/-- A finite presentation realizing these relations whose marked word vanishes in matrix quotients. -/
def H2 : Prop :=
  ∃ (R : Finset (List (Fin 74 × Bool))) (Q : Type) (_ : Group Q)
    (X : Type) (_ : MulAction Q X) (x : X) (h t : Q),
    let S := FreeGroup.mk '' (↑R : Set (List (Fin 74 × Bool)))
    let J := PresentedGroup.mk S (FreeGroup.of (72 : Fin 74))
    h • x = x ∧ h • (t • x) ≠ t • x ∧
    (∀ (G : Type) [Group G] (a b : Q →* G) (j z : G),
      (∀ q, q • x = x → a q = b q) → j ^ 2 = 1 →
      (∀ q, Commute j (a q) ∧ Commute j (b q)) → Commute j z →
      (let w := ⁅a h, b t * (a t)⁻¹⁆; z * w * z⁻¹ = w * j) →
      ∃ f : PresentedGroup S →* G, f J = j) ∧
    ∀ (d : ℕ → ℕ), (∀ i, 0 < d i) →
      let U := (i : ℕ) → Matrix.unitaryGroup (Fin (d i)) ℂ
      let N := Subgroup.normalClosure {v : U |
        Tendsto (fun i => hsDist (v i) 1) (hyperfilter ℕ) (𝓝 0)}
      ∀ ρ : PresentedGroup S →* U ⧸ N, ρ J = 1
end OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1
end
-- STEP Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H1
example : OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H1
-- END Green100.green_100.parts.ii.R1.H2.R1.H2.R1

-- ANC R Green100.green_100.variants.operator_norm.R1
section
open Filter Finset Green100
open scoped Topology
namespace OMA.R_Green100_green_100_variants_operator_norm_R1

lemma lampGroup (G X : Type) [Group G] [Countable G] [Countable X] [MulAction G X] :
    ∃ W : Type, ∃ wk : Group W, ∃ _ : Countable W, ∃ r : G →* W, ∃ a : X → W,
    (∀ x, a x * a x = 1) ∧ (∀ x y, Commute (a x) (a y)) ∧
      (∀ g x, r g * a x = a (g • x) * r g) ∧
      ∀ x y, x ≠ y → a x * a y ≠ 1 := by
  classical
  let Y := X × Bool
  let lift : G →* Equiv.Perm Y := {
    toFun := fun g => (MulAction.toPerm g).prodCongr (Equiv.refl Bool)
    map_one' := by apply Equiv.ext; rintro ⟨y,b⟩; change ((1:G)•y,b) = (y,b); rw [one_smul]
    map_mul' := by intro g h; apply Equiv.ext; rintro ⟨y,b⟩; change ((g*h)•y,b) = (g•(h•y),b); rw [mul_smul] }
  let flip (x : X) (p : Y) : Y := (p.1,if p.1=x then !p.2 else p.2)
  have invol (x : X) : Function.Involutive (flip x) := by
    rintro ⟨y,b⟩; by_cases h : y=x <;> simp [flip,h]
  let lamp (x : X) : Equiv.Perm Y := (invol x).toPerm _
  let gen : G ⊕ X → Equiv.Perm Y := Sum.elim lift lamp
  let f : FreeGroup (G ⊕ X) →* Equiv.Perm Y := FreeGroup.lift gen
  have rg (g : G) : lift g ∈ f.range := ⟨FreeGroup.of (.inl g),by simp [f,gen]⟩
  have ra (x : X) : lamp x ∈ f.range := ⟨FreeGroup.of (.inr x),by simp [f,gen]⟩
  let W := f.range
  let r : G →* W := lift.codRestrict W rg
  let a (x : X) : W := ⟨lamp x,ra x⟩
  have ct : Countable W := Function.Surjective.countable f.rangeRestrict_surjective
  refine ⟨W, inferInstance, ct, r, a, ?_, ?_, ?_, ?_⟩
  · intro x; apply Subtype.ext; apply Equiv.ext; exact invol x
  · intro x y
    apply Subtype.ext; apply Equiv.ext
    rintro ⟨z,b⟩
    change flip x (flip y (z,b)) = flip y (flip x (z,b))
    dsimp only [flip]; split_ifs <;> simp_all
  · intro g x
    apply Subtype.ext; apply Equiv.ext
    rintro ⟨y,b⟩
    change ((g•y),if y=x then !b else b) = ((g•y),if g•y=g•x then !b else b)
    simp
  · intro x y h ee
    have e := congrArg (fun w : W => ((w.val : Equiv.Perm Y) (x,false)).2) ee
    change (flip x (flip y (x,false))).2 = false at e
    simp [flip,h] at e

lemma sequences (W : Type) [Group W] [Countable W] (H : OperatorNormApprox W) :
    ∃ d : ℕ → ℕ, ∃ φ : ∀ j : ℕ, W → Matrix.unitaryGroup (Fin (d j)) ℂ,
    (∀ j, φ j 1 = 1) ∧
    (∀ a b, Tendsto (fun j => opDist (φ j (a*b)) (φ j a * φ j b)) atTop (𝓝 0)) ∧
    ∀ a ≠ (1:W), ∀ᶠ j : ℕ in atTop, 1 ≤ opDist (φ j a) 1 := by
  classical
  obtain ⟨e,surj⟩ := exists_surjective_nat W
  let F (j : ℕ) := insert 1 ((range j).image e)
  have exhaust (a : W) : ∀ᶠ j : ℕ in atTop, a ∈ F j := by
    obtain ⟨i,rfl⟩ := surj a
    filter_upwards [eventually_gt_atTop i] with j hj using mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr hj,rfl⟩)
  choose d φ one mul sep using fun j => H (F j) (mem_insert_self _ _) (1/((j:ℝ)+1)) (by positivity)
  refine ⟨d,φ,one,?_,fun a ha => (exhaust a).mono fun j hj => sep j a hj ha⟩
  intro a b
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [exhaust a,exhaust b,exhaust (a*b)] with j ha hb hab using (mul j a ha b hb hab).le

/- Eckhardt, Non-MF groups and non-finite full group C*-algebras, 2026,
Examples 3.2 and 4.5. The affine lattice group in dimension three has the
fixed-point property and embeds into an ambient group with contracting conjugation. -/
def H1 : Prop := ∃ G : Type, ∃ _ : Group G, ∃ _ : Countable G, ∃ Γ : Subgroup G,
  Group.FG Γ ∧ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (c : Γ → E), (∀ g h, c (g*h) = c g + ρ g (c h)) →
    ∃ v : E, ∀ g, c g = ρ g v - v) ∧
  ∃ t : G, (∀ g ∈ Γ, t*g*t⁻¹ ∈ Γ) ∧ ∃ g ∈ Γ, t⁻¹*g*t ∉ Γ

/- The weighted Hilbert–Schmidt construction in Theorem 4.3. The resulting
representation is dominated in norm by a sequence of finite matrix models. -/
def H2 : Prop := ∀ (G : Type) [Group G] [Countable G] (Γ : Subgroup G), Group.FG Γ →
  ∀ (X : Type) [Countable X] [MulAction G X] (x : X) (γ : Γ)
    (W : Type) [Group W] [Countable W] (r : G →* W) (a : X → W),
  (∀ y, a y*a y=1) → (∀ y z, Commute (a y) (a z)) →
  (∀ g y, r g*a y=a (g•y)*r g) →
  ∀ (d : ℕ → ℕ) (φ : ∀ j, W → Matrix.unitaryGroup (Fin (d j)) ℂ), (∀ j, φ j 1=1) →
  (∀ g h, Tendsto (fun j => opDist (φ j (g*h)) (φ j g*φ j h)) atTop (𝓝 0)) →
  (∀ᶠ j in atTop, 1 ≤ opDist (φ j (a ((γ:G)•x)*a x)) 1) →
  ∃ E : Type, ∃ _ : NormedAddCommGroup E, ∃ _ : InnerProductSpace ℂ E, ∃ _ : CompleteSpace E,
  ∃ ρ : G →* E ≃ₗᵢ[ℂ] E, ∃ c : Γ → E,
  (∀ g h, c (g*h) = c g + ρ (g:G) (c h)) ∧ (∀ g : Γ, (g:G)•x=x → c g=0) ∧
  (∃ g, c g ≠ 0) ∧ ∃ n : ℕ → ℕ, ∃ U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ,
    (∀ g h, Tendsto (fun j => opDist (U j (g*h)) (U j g*U j h)) atTop (𝓝 0)) ∧
    ∀ (A : Finset G) (z : G → ℂ) (b : ℝ),
      (∀ᶠ j in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (∑ g ∈ A, z g • (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ))‖ ≤ b) →
      ∀ v : E, ‖∑ g ∈ A, z g • ρ g v‖ ≤ b*‖v‖

/- Theorem 3.1 for representations factoring through a matrix sequence
quotient. Equivalent nested Kazhdan projections coincide by finiteness. -/
def H3 : Prop := ∀ (G : Type) [Group G] [Countable G] (Γ : Subgroup G),
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (c : Γ → E), (∀ g h, c (g*h) = c g + ρ g (c h)) →
    ∃ v : E, ∀ g, c g = ρ g v - v) →
  ∀ t : G, (∀ g ∈ Γ, t*g*t⁻¹ ∈ Γ) →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : G →* E ≃ₗᵢ[ℂ] E), (∃ n : ℕ → ℕ, ∃ U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ,
    (∀ g h, Tendsto (fun j => opDist (U j (g*h)) (U j g*U j h)) atTop (𝓝 0)) ∧
    ∀ (A : Finset G) (z : G → ℂ) (b : ℝ),
      (∀ᶠ j in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (∑ g ∈ A, z g • (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ))‖ ≤ b) →
      ∀ v : E, ‖∑ g ∈ A, z g • ρ g v‖ ≤ b*‖v‖) →
    ∀ v : E, (∀ g ∈ Γ, ρ (t*g*t⁻¹) v = v) → ∀ g ∈ Γ, ρ g v = v
end OMA.R_Green100_green_100_variants_operator_norm_R1
end

-- BEGIN Green100.green_100.variants.operator_norm.R1.H3.R1
section

/-! Eckhardt, Non-MF groups and non-finite full group C*-algebras, Theorems
3.1 and 4.3. The matrix model gives a factorization through a directly finite
C*-algebra. The Kazhdan projections for the two subgroups are conjugate and
nested. An algebraic cancellation argument identifies them. -/

namespace OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1
open Filter Finset Green100
open scoped Topology

/-- Factor the dominated representation through the C*-algebra generated by the matrix model modulo null sequences. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : G →* E ≃ₗᵢ[ℂ] E),
    (∃ n : ℕ → ℕ, ∃ U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ,
      (∀ g h, Tendsto (fun j => opDist (U j (g*h)) (U j g*U j h)) atTop (𝓝 0)) ∧
      ∀ (A : Finset G) (z : G → ℂ) (b : ℝ),
        (∀ᶠ j in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (∑ g ∈ A, z g • (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ))‖ ≤ b) →
        ∀ v : E, ‖∑ g ∈ A, z g • ρ g v‖ ≤ b*‖v‖) →
    ∃ A : Type, ∃ _ : CStarAlgebra A, (∀ a b : A, a*b=1 → b*a=1) ∧
      ∃ σ : G →* unitary A, ∃ π : A →⋆ₐ[ℂ] (E →L[ℂ] E),
        ∀ g v, π (σ g : A) v = ρ g v

/-- The images of the two Kazhdan projections in an arbitrary unital C*-algebra. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (Γ : Subgroup G),
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (c : Γ → E),
      (∀ g h, c (g*h) = c g + ρ g (c h)) → ∃ v : E, ∀ g, c g = ρ g v - v) →
    ∀ t : G, (∀ g ∈ Γ, t*g*t⁻¹ ∈ Γ) →
    ∀ (A : Type) [CStarAlgebra A] (σ : G →* unitary A),
    ∃ p q : A, p*p=p ∧ p*q=p ∧ q*p=p ∧ (∃ u : Aˣ, q=(u:A)*p*(↑u⁻¹:A)) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (π : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (v : E),
        (π p v=v ↔ ∀ g ∈ Γ, π (σ g:A) v=v) ∧
        (π q v=v ↔ ∀ g ∈ Γ, π (σ (t*g*t⁻¹):A) v=v)

/-- Comparable conjugate idempotents coincide in a directly finite unital ring. -/
def H3 : Prop :=
  ∀ (A : Type) [Ring A], (∀ a b : A, a*b=1 → b*a=1) →
    ∀ (p q : A) (u : Aˣ), p*p=p → p*q=p → q*p=p → q=(u:A)*p*(↑u⁻¹:A) → p=q
end OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1
end
-- STEP Green100.green_100.variants.operator_norm.R1.H3.R1.H1
example : OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1.H1 := by
  unfold OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.variants.operator_norm.R1.H3.R1.H1
-- STEP Green100.green_100.variants.operator_norm.R1.H3.R1.H2
example : OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1.H2 := by
  unfold OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.variants.operator_norm.R1.H3.R1.H2
-- STEP Green100.green_100.variants.operator_norm.R1.H3.R1.H3
example : OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1.H3 := by
  unfold OMA.R_Green100_green_100_variants_operator_norm_R1_H3_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.variants.operator_norm.R1.H3.R1.H3
-- END Green100.green_100.variants.operator_norm.R1.H3.R1

-- BEGIN Green100.green_100.variants.operator_norm.R2
section

/-! A different obstruction from the ordinary lamp construction: Sauers,
Non-MF groups exist, sections on one-sided compression and Clifford lamps.
The central Clifford sign is a nontrivial involution in a compression defect.
All norm models collapse this defect in normalized Hilbert–Schmidt norm.
Compression to the nontrivial spectral corner of a central involution upgrades
collapse in every such model to collapse in operator norm. -/
open Filter Finset Green100
open scoped Topology
namespace OMA.R_Green100_green_100_variants_operator_norm_R2

/-- The group-theoretic witness: a central involution in the subgroup
generated normally by compressor commutators of a Kazhdan subgroup. -/
def H1 : Prop := ∃ G : Type, ∃ _ : Group G, ∃ _ : Countable G,
  ∃ (L : Subgroup G) (z : G), z ≠ 1 ∧ z*z = 1 ∧ (∀ a : G, Commute z a) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : L →* E ≃ₗᵢ[ℂ] E) (b : L → E), (∀ g h, b (g*h) = b g + ρ g (b h)) →
    ∃ v : E, ∀ g, b g = ρ g v - v) ∧ z ∈ Subgroup.normalClosure {x : G | ∃ u c l : G, l ∈ L ∧
    (∀ a ∈ L, u*a*u⁻¹ ∈ L) ∧ (∀ a ∈ L, Commute c a) ∧
    x = (u*c*u⁻¹)*l*(u*c*u⁻¹)⁻¹*l⁻¹}

/-- One-sided Kazhdan transport collapses the compression defect in normalized
Hilbert–Schmidt norm. No centrality of the defect element is needed. -/
def H2 : Prop := ∀ (G : Type) [Group G] [Countable G] (L : Subgroup G),
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : L →* E ≃ₗᵢ[ℂ] E) (b : L → E), (∀ g h, b (g*h) = b g + ρ g (b h)) →
    ∃ v : E, ∀ g, b g = ρ g v - v) → ∀ z ∈ Subgroup.normalClosure {x : G | ∃ u c l : G, l ∈ L ∧
    (∀ a ∈ L, u*a*u⁻¹ ∈ L) ∧ (∀ a ∈ L, Commute c a) ∧
    x = (u*c*u⁻¹)*l*(u*c*u⁻¹)⁻¹*l⁻¹},
  ∀ (d : ℕ → ℕ) (φ : ∀ j, G → Matrix.unitaryGroup (Fin (d j)) ℂ),
    (∀ j, φ j 1 = 1) →
    (∀ a b, Tendsto (fun j ↦ opDist (φ j (a*b)) (φ j a*φ j b)) atTop (𝓝 0)) →
    Tendsto (fun j ↦ hsDist (φ j z) 1) atTop (𝓝 0)

/-- An elementary finite normal subgroup case of the normal Kazhdan theorem.
The universal quantifier over models is essential for compression to a corner. -/
def H3 : Prop := ∀ (G : Type) [Group G] [Countable G] (z : G),
  z*z = 1 → (∀ a : G, Commute z a) →
  (∀ (d : ℕ → ℕ) (φ : ∀ j, G → Matrix.unitaryGroup (Fin (d j)) ℂ),
    (∀ j, φ j 1 = 1) →
    (∀ a b, Tendsto (fun j ↦ opDist (φ j (a*b)) (φ j a*φ j b)) atTop (𝓝 0)) →
    Tendsto (fun j ↦ hsDist (φ j z) 1) atTop (𝓝 0)) →
  ∀ (d : ℕ → ℕ) (φ : ∀ j, G → Matrix.unitaryGroup (Fin (d j)) ℂ),
    (∀ j, φ j 1 = 1) →
    (∀ a b, Tendsto (fun j ↦ opDist (φ j (a*b)) (φ j a*φ j b)) atTop (𝓝 0)) →
    Tendsto (fun j ↦ opDist (φ j z) 1) atTop (𝓝 0)
end OMA.R_Green100_green_100_variants_operator_norm_R2
end
-- STEP Green100.green_100.variants.operator_norm.R2.H2
example : OMA.R_Green100_green_100_variants_operator_norm_R2.H2 := by
  unfold OMA.R_Green100_green_100_variants_operator_norm_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.variants.operator_norm.R2.H2
-- STEP Green100.green_100.variants.operator_norm.R2.H3
example : OMA.R_Green100_green_100_variants_operator_norm_R2.H3 := by
  unfold OMA.R_Green100_green_100_variants_operator_norm_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green100.green_100.variants.operator_norm.R2.H3
-- END Green100.green_100.variants.operator_norm.R2

-- ANC R Green14.W_3_17.R2
section

/-
Copyright 2026 The Formal Conjectures Authors.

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

/-!
# Reflection constraints for the published value W(3,17)

Ahmed, Kullmann and Snevily, Table 6 of arXiv:1102.5433, give the
palindromic breakpoints (256,279). An odd avoiding palindrome can have
length at most 255 and an even one at most 278. The hypotheses H1 and
H2 state the two spectra.

Fold each 129-site window into a palindrome of length 257, and each
140-site window into a palindrome of length 280. Any forbidden
progression in the folded word must cross its midline if the original
word avoids both progressions. H3 is the remaining ordinary upper bound
with precisely these crossing progressions available on every window.
The lower coloring at 278 is directly checked.

The ordinary value is due to Tanbir Ahmed, Integers 10 (2010), 369–377.
The interval lemmas adapt earlier Lean work by NickLeko, Halldon and
Dominic Dabish. Reflection proof and checked integration by @KoaOkano.
-/
-- Credit: @KoaOkano

open Set Green14
open scoped Classical

namespace OMA.R_Green14_W_3_17_R2

/-- Complete spectrum of reflection-symmetric avoiding colorings at odd lengths. -/
def H1 : Prop := ∀ (n : Nat) (_ : n % 2 = 1),
  (∃ c : Nat → Bool, (∀ x < n, c (n-1-x)=c x) ∧
    ∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d<n →
      ∃ t < (if b then 17 else 3), c (a+t*d)=b) ↔ n ≤ 255

/-- Complete spectrum of reflection-symmetric avoiding colorings at even lengths. -/
def H2 : Prop := ∀ (n : Nat) (_ : n % 2 = 0),
  (∃ c : Nat → Bool, (∀ x < n, c (n-1-x)=c x) ∧
    ∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d<n →
      ∃ t < (if b then 17 else 3), c (a+t*d)=b) ↔ n ≤ 278

/-- Every relevant window of an avoiding coloring would have a progression
crossing the reflection axis of its extension. -/
def H3 : Prop := ∀ c : Nat → Bool,
  (∀ n h o : Nat, ((n=257 ∧ h=129) ∨ (n=280 ∧ h=140)) → o+h ≤ 279 →
    ∃ (b : Bool) (a d : Nat), 0<d ∧ a<h ∧ h≤a+(if b then 2 else 16)*d ∧
      a+(if b then 2 else 16)*d<n ∧ ∀ t≤(if b then 2 else 16),
        c (o+min (a+t*d) (n-1-(a+t*d)))=b) →
  ∃ (b : Bool) (a d : Nat), 0<d ∧ a+(if b then 2 else 16)*d<279 ∧
    ∀ t≤(if b then 2 else 16), c (a+t*d)=b

theorem mixedMonoAPGuaranteeSet_upward (k r : ℕ) {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet k r) :
    N ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let emb : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N ↦ (z : Nat)) h⟩
  let restricted : Icc 1 M → Fin 2 := fun x ↦ coloring (emb x)
  rcases hM restricted with hzero | hone
  · left
    rcases hzero with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
  · right
    rcases hone with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy

/-- One bad coloring of `{1, ..., N}` proves the numerical lower bound
`W(k,r) ≥ N+1`. -/
private theorem W_ge_succ_of_not_mem (k r N : ℕ)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)

private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)


private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val-1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k-1)*d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val*d.val) = col := by
  obtain ⟨s,⟨a,d,hcard,hset⟩,hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i*d := by
    change a + i*d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k-1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k-1)*d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k-1)*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  refine ⟨⟨a-1,by omega⟩,⟨d,by omega⟩,hpos,by change a-1+(k-1)*d < N; omega,?_⟩
  intro i
  obtain ⟨x,hx,hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val*d) = col
  convert he using 2 <;> omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
/-- The bit pattern at length 278 avoids each forbidden progression. -/
theorem lower_coloring : ∀ (b : Bool) (a d : Fin 278), 0<d.val →
    a.val+((if b then 17 else 3)-1)*d.val<278 →
    ∃ t : Fin (if b then 17 else 3), (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : Nat).testBit (a.val+t.val*d.val)=b := by
  decide +kernel

private theorem lower_witness : 278 ∉ mixedMonoAPGuaranteeSet 3 17 := by
  let q (i : ℕ) : Fin 2 := if (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : ℕ).testBit i then 0 else 1
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    obtain ⟨i,hi⟩ := lower_coloring false a d hd hbound
    have hval := hc i
    simp [q,hi] at hval
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 17) q 1 hb
    obtain ⟨i,hi⟩ := lower_coloring true a d hd hbound
    have hval := hc i
    simp [q,hi] at hval

private lemma idx_val (i : ℕ) (hi : i < 279) : (Fin.ofNat 279 i).val = i :=
  Nat.mod_eq_of_lt hi


set_option maxRecDepth 10000 in
/-- The same 278-position lower witness is reflection-symmetric. -/
theorem lower_reflects : ∀ i : Fin 278,
    (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : Nat).testBit (277-i.val) = (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : Nat).testBit i.val := by decide +kernel

private theorem boundary (odd : H1) (even : H2) (n : Nat) (hn : n=257 ∨ n=280)
    (c : Nat → Bool) (hp : ∀ x < n, c (n-1-x)=c x) :
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a+(if b then 2 else 16)*d<n ∧
      ∀ t ≤ (if b then 2 else 16), c (a+t*d)=b := by
  classical
  by_contra bad
  have ha (b : Bool) (a d : Nat) (hd : 0<d) (he : a+((if b then 17 else 3)-1)*d<n) :
      ∃ t < (if b then 17 else 3), c (a+t*d)=b := by
    by_contra! fails
    apply bad
    cases b
    · refine ⟨true,a,d,hd,he,?_⟩
      intro t ht
      exact Bool.ne_false_iff.mp (fails t (by change t<3; change t≤2 at ht; omega))
    · refine ⟨false,a,d,hd,he,?_⟩
      intro t ht
      exact Bool.eq_false_iff.mpr (fails t (by change t<17; change t≤16 at ht; omega))
  rcases hn with rfl | rfl
  · exact (by decide : ¬257≤255) ((odd 257 (by decide)).mp ⟨c,hp,ha⟩)
  · exact (by decide : ¬280≤278) ((even 280 (by decide)).mp ⟨c,hp,ha⟩)

private lemma some_progression (h₁ : H1) (h₂ : H2) (h₃ : H3) (r : Fin 279 → Bool) :
    ∃ (b : Bool) (a d : Nat), 0<d ∧ a+(if b then 2 else 16)*d<279 ∧
      ∀ t≤(if b then 2 else 16), r (Fin.ofNat 279 (a+t*d))=b := by
  let c (x : Nat) := r (Fin.ofNat 279 x)
  change ∃ (b : Bool) (a d : Nat), 0<d ∧ a+(if b then 2 else 16)*d<279 ∧
    ∀ t≤(if b then 2 else 16), c (a+t*d)=b
  by_contra bad
  apply bad
  apply h₃ c
  intro n h o sizes room
  have len : n=257 ∨ n=280 := sizes.imp And.left And.left
  have shape : 2*h-1 ≤ n ∧ n ≤ 2*h ∧ 0<h := by rcases sizes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  let p (x : Nat) := c (o+min x (n-1-x))
  have pal (x : Nat) (hx : x<n) : p (n-1-x)=p x := by
    dsimp [p]
    rw [show n-1-(n-1-x)=x by omega,min_comm]
  obtain ⟨b,a,d,hd,bound,mono⟩ := boundary h₁ h₂ n len p pal
  let L := if b then 2 else 16
  change a+L*d<n at bound
  change ∀ t≤L, c (o+min (a+t*d) (n-1-(a+t*d)))=b at mono
  have inside (s : Nat) (fits : s+L*d<h) (all : ∀ t≤L, c (o+(s+t*d))=b) : False := by
    apply bad
    exact ⟨b,o+s,d,hd,by change o+s+L*d<279; omega,by simpa only [Nat.add_assoc] using all⟩
  have start : a<h := by
    by_contra! rev
    let s := n-1-(a+L*d)
    apply inside s (by dsimp [s]; omega)
    intro t ht
    have md := Nat.mul_le_mul_right d ht
    have hmono := mono (L-t) (Nat.sub_le _ _)
    have mirror : min (a+(L-t)*d) (n-1-(a+(L-t)*d))=s+t*d := by
      rw [Nat.sub_mul]
      dsimp [s]
      omega
    rwa [mirror] at hmono
  have stop : h≤a+L*d := by
    by_contra! fits
    apply inside a fits
    intro t ht
    have md := Nat.mul_le_mul_right d ht
    have mirror : min (a+t*d) (n-1-(a+t*d))=a+t*d := by omega
    simpa only [mirror] using mono t ht
  exact ⟨b,a,d,hd,start,stop,bound,mono⟩
end OMA.R_Green14_W_3_17_R2
end

-- BEGIN Green14.W_3_17.R2.H2.R1
section

/-! # Even palindromes avoiding progressions of lengths three and seventeen

Table 6 of Ahmed, Kullmann and Snevily (arXiv:1102.5433) gives 278 as
the largest even avoiding length. An explicit coloring attains it. At
length 280 the four cases distinguish the colors near the reflection
axis, in zero-based coordinates. Centered restriction gives the entire
even spectrum. Lean formalization by @KoaOkano. -/

namespace OMA.R_Green14_W_3_17_R2_H2_R1

def H1 : Prop := ∀ c : Nat → Bool,
  (∀ x < 280, c (280-1-x)=c x) →
  (∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d < 280 → ∃ t < (if b then 17 else 3), c (a+t*d)=b) →
  c 139=true → False

def H2 : Prop := ∀ c : Nat → Bool,
  (∀ x < 280, c (280-1-x)=c x) →
  (∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d < 280 → ∃ t < (if b then 17 else 3), c (a+t*d)=b) →
  c 139=false → (c 134=true ∨ c 135=true) → False

def H3 : Prop := ∀ c : Nat → Bool,
  (∀ x < 280, c (280-1-x)=c x) →
  (∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d < 280 → ∃ t < (if b then 17 else 3), c (a+t*d)=b) →
  c 139=false → c 134=false → c 135=false → (c 138=true ∨ c 136=true) → False

def H4 : Prop := ∀ c : Nat → Bool,
  (∀ x < 280, c (280-1-x)=c x) →
  (∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d < 280 → ∃ t < (if b then 17 else 3), c (a+t*d)=b) →
  c 139=false → c 134=false → c 135=false → c 138=false → c 136=false → False

private theorem witness : (∃ c : Nat → Bool, (∀ x < 278, c (278-1-x)=c x) ∧ (∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d < 278 → ∃ t < (if b then 17 else 3), c (a+t*d)=b)) := by
  let c (i : Nat) := (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : Nat).testBit i
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    exact OMA.R_Green14_W_3_17_R2.lower_reflects ⟨x,hx⟩
  · intro b a d hd bound
    have one : 1 ≤ (if b then 17 else 3)-1 := by cases b <;> decide
    have cmp : d ≤ ((if b then 17 else 3)-1)*d := by simpa using Nat.mul_le_mul_right d one
    obtain ⟨t,ht⟩ := OMA.R_Green14_W_3_17_R2.lower_coloring b ⟨a,by omega⟩ ⟨d,by omega⟩ hd bound
    exact ⟨t.val,t.isLt,ht⟩

private theorem restrict (n m s : Nat) (eqn : m+2*s=n) (h : (∃ c : Nat → Bool, (∀ x < n, c (n-1-x)=c x) ∧ (∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d < n → ∃ t < (if b then 17 else 3), c (a+t*d)=b))) :
    (∃ c : Nat → Bool, (∀ x < m, c (m-1-x)=c x) ∧ (∀ (b : Bool) (a d : Nat), 0 < d → a+((if b then 17 else 3)-1)*d < m → ∃ t < (if b then 17 else 3), c (a+t*d)=b)) := by
  obtain ⟨c,hp,ha⟩ := h
  refine ⟨fun x => c (x+s),?_,?_⟩
  · intro x hx
    change c (m-1-x+s)=c (x+s)
    rw [show m-1-x+s=n-1-(x+s) by omega]
    exact hp _ (by omega)
  · intro b a d hd he
    obtain ⟨t,ht,col⟩ := ha b (a+s) d hd (by omega)
    exact ⟨t,ht,by simpa only [Nat.add_right_comm a (t*d) s] using col⟩
end OMA.R_Green14_W_3_17_R2_H2_R1
end
-- STEP Green14.W_3_17.R2.H2.R1.H1
example : OMA.R_Green14_W_3_17_R2_H2_R1.H1 := by
  unfold OMA.R_Green14_W_3_17_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green14.W_3_17.R2.H2.R1.H1
-- END Green14.W_3_17.R2.H2.R1

-- BEGIN Green14.green_14_lower_bound_green.R1
section

/-! Green's lower bound for W(3, r) from Hunter's improvement. Hunter, Improved lower
bounds for van der Waerden numbers (2022), proves that W(3, r) is at least of order
exp (c (log r)^(2 - o(1))). With the same constant and the same error function, the
function exp (c (log r)^(4/3 - o(1))) is eventually smaller, since log r ≥ 1 and the
exponent 4/3 - o(r) is below 2 - o(r). -/

namespace OMA.R_Green14_green_14_lower_bound_green_R1
open Filter Topology

/-- Hunter's lower bound for W(3, r). -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ (o : ℕ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
  (fun (r : ℕ) => Real.exp (c * (Real.log r) ^ (2 - o r))) =O[atTop]
    (fun r => (Green14.W 3 r : ℝ))

/-- Comparison of the two shapes with the same constant and error function. -/
def H2 : Prop := ∀ c : ℝ, 0 < c → ∀ o : ℕ → ℝ,
  (fun (r : ℕ) => Real.exp (c * (Real.log r) ^ (4 / 3 - o r))) =O[atTop]
    fun (r : ℕ) => Real.exp (c * (Real.log r) ^ (2 - o r))
end OMA.R_Green14_green_14_lower_bound_green_R1
end
-- STEP Green14.green_14_lower_bound_green.R1.H1
example : OMA.R_Green14_green_14_lower_bound_green_R1.H1 := by
  unfold OMA.R_Green14_green_14_lower_bound_green_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green14.green_14_lower_bound_green.R1.H1
-- STEP Green14.green_14_lower_bound_green.R1.H2
example : OMA.R_Green14_green_14_lower_bound_green_R1.H2 := by
  unfold OMA.R_Green14_green_14_lower_bound_green_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Green14.green_14_lower_bound_green.R1.H2
-- END Green14.green_14_lower_bound_green.R1
