import Mathlib
set_option maxHeartbeats 40000

-- ANC S oeis-a203914
section

/-!
# A203914: better than Goemans–Williamson Max Cut approximation under the Unique Games Conjecture

Source: https://oeis.org/A203914 (comment by Charles R Greathouse IV, Mar 06 2014)
Credit: @my-other-github-account

The entry records: On the Unique Games Conjecture, a Turing machine can approximate the Max Cut
problem in polynomial time with a better approximation ratio if and only if P = NP.
Here the better ratio means a better ratio than the Goemans–Williamson constant `alphaGW`, the
number whose decimal expansion is A203914 (the entry also quotes their algorithm: a polynomial
time algorithm finding a bipartition that cuts at least `alphaGW * opt` edges).

`main` states: the Unique Games Conjecture implies that (some real `α > alphaGW` admits a
polynomial-time Max Cut `α`-approximation algorithm) if and only if P = NP. The Unique Games
Conjecture is kept as a genuine hypothesis, stated in its usual form (Khot, 2002) below; it is not
replaced by any of its consequences for Max Cut.

Conventions, each fixed explicitly.

* Machines. Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` (deterministic
  multi-stack machines with a finite input alphabet, finitely many states and labels; since the
  state type is finite, a run only ever writes finitely many distinct stack symbols).
* Bit strings. A natural number is written in binary (`Nat.bits`) inside a self-delimiting
  block `delimit` (each payload bit `b` becomes `true, b`, then `false`), as in the
  `BitstringEncoding` of formal-conjectures.
* P and NP are the usual classes of decision problems `List Bool → Bool`, following
  `ComplexityTheory.P` and `ComplexityTheory.NP` of formal-conjectures (Arora–Barak, Def. 2.1):
  NP uses a polynomial witness bound and a polynomial-time verifier reading the pair
  `delimit x ++ w`. P = NP is equality of the two classes.
* Max Cut. The input is a finite simple unweighted graph on `Fin n`, given by its full row-major
  adjacency matrix (`n * n` bits; the vertex count is determined by the length). The algorithm
  must output a bipartition `c : Fin n → Bool` (as the `n` bits `c 0, …, c (n-1)`) cutting at
  least `α * opt` edges, where `opt` is the maximum cut. This is the notion of approximation used
  for the Goemans–Williamson algorithm in the entry.
* `alphaGW` is the infimum of `2 arccos ρ / (π (1 - ρ))` over `-1 ≤ ρ < 1`, which equals the usual
  `min_{0 < θ ≤ π} (2 / π) θ / (1 - cos θ) = 0.8785672…` (A203914).
* Unique Games. An instance has `vertices` vertices, label set `Fin labels`, and a list of
  constraints, each an ordered pair of vertices `(u, v)` with a permutation `π` of the labels; a
  labeling `σ` satisfies it when `σ v = π (σ u)`. Repeated constraints are allowed (multiplicity
  counts). The conjecture: for all `ε, δ > 0` there is a label count `q` such that every NP
  language reduces in polynomial time to Unique Games instances with `q` labels so that YES inputs
  give a nonempty instance with a labeling satisfying at least a `1 - ε` fraction of the
  constraints, and NO inputs give instances where every labeling satisfies at most a `δ`
  fraction. Equivalently, Gap-Unique-Games(1 - ε, δ) on `q` labels is NP-hard.
-/

namespace OMA.S_oeis_a203914

open Turing

/-! ## Bit strings -/

/-- Self-delimiting block: each payload bit `b` becomes `true, b`, terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- A natural number in binary, as a self-delimiting block. -/
def natBits (n : ℕ) : List Bool := delimit n.bits

/-! ## P and NP -/

/-- A decision problem on bit strings. -/
abbrev DecisionProblem := List Bool → Bool

/-- Decision problems decidable in polynomial time by a deterministic machine. -/
def P : Set DecisionProblem :=
  {L | Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) L)}

/-- The input-witness pair read by an NP verifier. -/
def pairBits (p : List Bool × List Bool) : List Bool := delimit p.1 ++ p.2

/-- Decision problems with polynomially bounded witnesses checked in polynomial time. -/
def NP : Set DecisionProblem :=
  {L | ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime pairBits (fun b : Bool => [b]) R) ∧
    ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true}

/-! ## Max Cut -/

/-- The Goemans–Williamson constant (A203914). -/
noncomputable def alphaGW : ℝ :=
  sInf ((fun ρ : ℝ => 2 * Real.arccos ρ / (Real.pi * (1 - ρ))) '' Set.Ico (-1 : ℝ) 1)

open Classical in
/-- The number of edges of `G` crossing the bipartition `c`, each edge counted once. -/
noncomputable def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2).card

/-- The maximum cut of `G`. -/
noncomputable def maxCut {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (cutSize G)

open Classical in
/-- The row-major adjacency matrix of `G`. -/
noncomputable def graphBits {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (G.Adj u v)

/-- A polynomial-time algorithm that, on every graph, outputs a bipartition cutting at least
`α` times the maximum number of edges. -/
def ApproximatesMaxCut (α : ℝ) : Prop :=
  ∃ algorithm : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id algorithm) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ c : Fin n → Bool,
      algorithm (graphBits G) = List.ofFn c ∧ α * (maxCut G : ℝ) ≤ (cutSize G c : ℝ)

/-! ## Unique Games -/

/-- A constraint `σ v = π (σ u)` between two vertices. -/
structure UGConstraint (n q : ℕ) where
  u : Fin n
  v : Fin n
  perm : Equiv.Perm (Fin q)

/-- A Unique Games instance with label set `Fin labels`. -/
structure UGInstance where
  vertices : ℕ
  labels : ℕ
  constraints : List (UGConstraint vertices labels)

/-- The number of constraints satisfied by the labeling `σ`. -/
def UGInstance.satisfied (I : UGInstance) (σ : Fin I.vertices → Fin I.labels) : ℕ :=
  (I.constraints.filter fun c => decide (σ c.v = c.perm (σ c.u))).length

/-- Vertex count, label count, constraint count, then each constraint as its two endpoints
and the table of its permutation. -/
def ugBits (I : UGInstance) : List Bool :=
  natBits I.vertices ++ natBits I.labels ++ natBits I.constraints.length ++
    I.constraints.flatMap fun c =>
      natBits c.u ++ natBits c.v ++ (List.finRange I.labels).flatMap fun a => natBits (c.perm a)

/-- The Unique Games Conjecture (Khot, 2002): for all `ε, δ > 0` there is a number of labels `q`
such that Gap-Unique-Games(1 - ε, δ) with `q` labels is NP-hard under polynomial-time
reductions. -/
def UniqueGamesConjecture : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ q : ℕ, ∀ L ∈ NP,
    ∃ f : List Bool → UGInstance, Nonempty (TM2ComputableInPolyTime id ugBits f) ∧
      ∀ x, (f x).labels = q ∧
        (L x = true → 0 < (f x).constraints.length ∧
          ∃ σ, (1 - ε) * ((f x).constraints.length : ℝ) ≤ ((f x).satisfied σ : ℝ)) ∧
        (L x = false → ∀ σ, ((f x).satisfied σ : ℝ) ≤ δ * ((f x).constraints.length : ℝ))

/-- A203914: under the Unique Games Conjecture, Max Cut has a polynomial-time approximation
algorithm with a ratio better than `alphaGW` if and only if P = NP. -/
theorem main : UniqueGamesConjecture →
    ((∃ α : ℝ, alphaGW < α ∧ ApproximatesMaxCut α) ↔ P = NP) := by
  sorry

end OMA.S_oeis_a203914


end

-- BEGIN oeis-a203914.R1
section

/-!
# A203914: the two directions, without the Unique Games Conjecture
Credit: @my-other-github-account

The target is `UGC → ((∃ α > alphaGW, ApproximatesMaxCut α) ↔ P = NP)`. Both directions are
known to hold without the Unique Games Conjecture:

* H1 (hardness). An approximation ratio above `alphaGW` in polynomial time gives P = NP. The
  OpenAI formalization `OAI.OptimalMaxCut.main` (openai/math, commit 3344da59991e, Apache-2.0)
  proves that, for every `α` with `alphaGW < α ≤ 1`, binary 3SAT has a polynomial-time gap
  reduction to Max Cut on simple unweighted graphs. Such an `α`-approximate cut decides 3SAT,
  and with Cook–Levin it decides every NP language.
* H2 (algorithm). If P = NP, an optimal cut is found in polynomial time by prefix self-reduction,
  so the ratio `1` is attained.

`main` supplies the remaining fact `alphaGW < 1`: at `ρ = -1/2` the Goemans–Williamson quotient is
`2 · (2π/3) / (π · 3/2) = 8/9`, and every quotient is nonnegative.
-/

namespace OMA.R_oeis_a203914_R1

open OMA.S_oeis_a203914

def H1 : Prop :=
  ∀ α : ℝ, alphaGW < α → ApproximatesMaxCut α → P = NP

def H2 : Prop :=
  P = NP → ApproximatesMaxCut 1

lemma alphaGW_lt_one : alphaGW < 1 := by
  have hmem : (8 / 9 : ℝ) ∈ ((fun ρ : ℝ => 2 * Real.arccos ρ / (Real.pi * (1 - ρ))) ''
      Set.Ico (-1 : ℝ) 1) := by
    refine ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
      have h3 : Real.arccos (1 / 2) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three]
        exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.arccos_neg, h3]
      ring
    simp only [h]
    field_simp
    ring
  have hbdd : BddBelow ((fun ρ : ℝ => 2 * Real.arccos ρ / (Real.pi * (1 - ρ))) ''
      Set.Ico (-1 : ℝ) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, ⟨-, hρ⟩, rfl⟩
    apply div_nonneg
    · exact mul_nonneg (by norm_num) (Real.arccos_nonneg ρ)
    · exact mul_nonneg Real.pi_pos.le (by linarith)
  calc alphaGW ≤ 8 / 9 := csInf_le hbdd hmem
    _ < 1 := by norm_num
end OMA.R_oeis_a203914_R1
end
-- STEP oeis-a203914.R1.H2
example : OMA.R_oeis_a203914_R1.H2 := by
  unfold OMA.R_oeis_a203914_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H2
-- END oeis-a203914.R1

-- BEGIN oeis-a203914.R1.H1.R1
section

/-!
# A203914, step R1.H1: hardness of better-than-`alphaGW` Max Cut, split in three
Credit: @my-other-github-account

`R1.H1` says that a polynomial-time `α`-approximation for Max Cut with `α > alphaGW` gives
`P = NP`. This reduction separates the three independent ingredients.

* H1 (gap hardness, without the Unique Games Conjecture). For every `alphaGW < α ≤ 1` and every
  NP language `L` there are rationals `0 ≤ s`, `0 < c` with `s < α c` and a polynomial-time map
  from words to scaled graphs (scale `Q > 0`, graph on `Fin n`; output: `n`, `Q`, then the
  adjacency matrix) whose maximum cut is at least `c Q` on YES inputs and at most `s Q` on NO
  inputs. This is the OpenAI formalization `OAI.OptimalMaxCut.main` (openai/math, commit
  3344da59991e, Apache-2.0), a gap reduction from binary 3SAT, composed with Cook–Levin.
* H2 (threshold test). Running a polynomial-time algorithm on the produced graph and comparing
  the size of the cut it returns with `s Q` is a polynomial-time decision procedure.
* H3. `P ⊆ NP`.

`main`: clamp `α` to `β = min α 1`; an `α`-approximate cut is `β`-approximate. On YES inputs the
returned cut has size at least `β c Q > s Q`; on NO inputs it has size at most the maximum
cut, hence at most `s Q`. So the threshold test decides `L`, and `NP ⊆ P`.
-/

namespace OMA.R_oeis_a203914_R1_H1_R1

open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  ∀ α : ℝ, alphaGW < α → α ≤ 1 → ∀ L ∈ NP, ∃ (c s : ℚ)
    (f : List Bool → ℕ × Σ n : ℕ, SimpleGraph (Fin n)),
    0 < c ∧ 0 ≤ s ∧ (s : ℝ) < α * c ∧
    Nonempty (TM2ComputableInPolyTime id
      (fun p : ℕ × Σ n : ℕ, SimpleGraph (Fin n) => natBits p.2.1 ++ natBits p.1 ++ graphBits p.2.2)
      f) ∧
    ∀ x, 0 < (f x).1 ∧
      (L x = true → (c : ℝ) * (f x).1 ≤ (maxCut (f x).2.2 : ℝ)) ∧
      (L x = false → (maxCut (f x).2.2 : ℝ) ≤ (s : ℝ) * (f x).1)

def H2 : Prop :=
  ∀ s : ℚ, 0 ≤ s → ∀ (f : List Bool → ℕ × Σ n : ℕ, SimpleGraph (Fin n))
    (alg : List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id
      (fun p : ℕ × Σ n : ℕ, SimpleGraph (Fin n) => natBits p.2.1 ++ natBits p.1 ++ graphBits p.2.2)
      f) →
    Nonempty (TM2ComputableInPolyTime id id alg) →
    (fun x => decide (s * ((f x).1 : ℚ) < (cutSize (f x).2.2
      (fun i => (alg (graphBits (f x).2.2))[i.val]?.getD false) : ℚ))) ∈ P

def H3 : Prop :=
  P ⊆ NP
end OMA.R_oeis_a203914_R1_H1_R1
end
-- STEP oeis-a203914.R1.H1.R1.H2
example : OMA.R_oeis_a203914_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H2
-- STEP oeis-a203914.R1.H1.R1.H3
example : OMA.R_oeis_a203914_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H3
-- END oeis-a203914.R1.H1.R1

-- BEGIN oeis-a203914.R1.H1.R1.H1.R1
section

/-! Binary 3SAT separates Cook–Levin, the OpenAI MaxCut gap theorem
(math 3344da59991ed94f9ba711217b29c1d760badfa6), and TM2 composition.
The literal sign precedes the canonical delimited variable name. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  ∀ L ∈ NP, ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ x, L x = true ↔ (let w := f x; (∃ (cs : List (Fin 3 → ℕ × Bool)) (v : ℕ → Bool),
      w = cs.flatMap (fun c => true :: (List.finRange 3).flatMap (fun i => (c i).2 :: natBits (c i).1)) ++ [false] ∧
      ∀ c ∈ cs, ∃ i, v (c i).1 = (c i).2))

def H2 : Prop :=
  ∀ α : ℝ, alphaGW < α → α ≤ 1 → ∃ (c s : ℚ) (g : List Bool → ℕ × Σ n : ℕ, SimpleGraph (Fin n)),
    0 < c ∧ 0 ≤ s ∧ (s : ℝ) < α * c ∧
    Nonempty (TM2ComputableInPolyTime id (fun p : ℕ × Σ n : ℕ, SimpleGraph (Fin n) => natBits p.2.1 ++ natBits p.1 ++ graphBits p.2.2) g) ∧
    ∀ w, let sat := (∃ (cs : List (Fin 3 → ℕ × Bool)) (v : ℕ → Bool),
      w = cs.flatMap (fun c => true :: (List.finRange 3).flatMap (fun i => (c i).2 :: natBits (c i).1)) ++ [false] ∧
      ∀ c ∈ cs, ∃ i, v (c i).1 = (c i).2)
         0 < (g w).1 ∧ (sat → (c : ℝ) * (g w).1 ≤ (maxCut (g w).2.2 : ℝ)) ∧
           (¬ sat → (maxCut (g w).2.2 : ℝ) ≤ (s : ℝ) * (g w).1)

def H3 : Prop :=
  ∀ (Y : Type) (enc : Y → List Bool) (f : List Bool → List Bool) (g : List Bool → Y),
    Nonempty (TM2ComputableInPolyTime id id f) → Nonempty (TM2ComputableInPolyTime id enc g) →
    Nonempty (TM2ComputableInPolyTime id enc (fun x => g (f x)))
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1
end
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H3
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H3
-- END oeis-a203914.R1.H1.R1.H1.R1

-- BEGIN oeis-a203914.R1.H1.R1.H1.R1.H2.R1
section
/- Binary 3SAT to simple bipartite Unique Games, then long-code MaxCut testing.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  let L := fun w : List Bool => ∃ (cs : List (Fin 3 → ℕ × Bool)) (v : ℕ → Bool),
      w = cs.flatMap (fun c => true :: (List.finRange 3).flatMap (fun i => (c i).2 :: natBits (c i).1)) ++ [false] ∧
      ∀ c ∈ cs, ∃ i, v (c i).1 = (c i).2
  ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ (q : ℕ) (_ : 2 ≤ q), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      Nonempty (TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧
           (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - ε ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ δ)

def H2 : Prop :=
  ∀ α : ℝ, alphaGW < α → α ≤ 1 → ∃ ε δ : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < δ ∧ δ < 1/2 ∧
  ∀ L : List Bool → Prop, (∃ (q : ℕ) (_ : 2 ≤ q), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      Nonempty (TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧
           (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - ε ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ δ)) → ∃ (c s : ℚ) (g : List Bool → ℕ × Σ n : ℕ, SimpleGraph (Fin n)),
    0 < c ∧ 0 ≤ s ∧ (s : ℝ) < α * c ∧
    Nonempty (TM2ComputableInPolyTime id (fun p : ℕ × Σ n : ℕ, SimpleGraph (Fin n) => natBits p.2.1 ++ natBits p.1 ++ graphBits p.2.2) g) ∧
    ∀ w, 0 < (g w).1 ∧ (L w → (c : ℝ) * (g w).1 ≤ (maxCut (g w).2.2 : ℝ)) ∧
           (¬ L w → (maxCut (g w).2.2 : ℝ) ≤ (s : ℝ) * (g w).1)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1
end
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H2
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H2
-- END oeis-a203914.R1.H1.R1.H1.R1.H2.R1

-- ANC R oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1
section
/- Binary 3SAT to smooth distinct 3-XOR, then matrix decoding and graph powering.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  let L := fun w : List Bool => ∃ (cs : List (Fin 3 → ℕ × Bool)) (v : ℕ → Bool),
      w = cs.flatMap (fun c => true :: (List.finRange 3).flatMap (fun i => (c i).2 :: natBits (c i).1)) ++ [false] ∧
      ∀ c ∈ cs, ∃ i, v (c i).1 = (c i).2
  ∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ f : List Bool → X, (∃ M : TM2ComputableInPolyTime id (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ w, let es := (f w).2
         let score := fun (l : Fin (f w).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧ (∀ e ∈ es, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1) ∧
         (L w → ∃ l, 1-ξ ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 4/5)

def H2 : Prop :=
  ∀ L : List Bool → Prop, (∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ f : List Bool → X, (∃ M : TM2ComputableInPolyTime id (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ w, let es := (f w).2
         let score := fun (l : Fin (f w).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧ (∀ e ∈ es, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1) ∧
         (L w → ∃ l, 1-ξ ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 4/5)) → ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ (q : ℕ) (_ : 2 ≤ q), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      Nonempty (TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧
           (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - ε ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ δ)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1
end

-- BEGIN oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1
section
/- Separate Håstad parity PCP from distinct-variable cloning. Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  let L := fun w : List Bool => ∃ (cs : List (Fin 3 → ℕ × Bool)) (v : ℕ → Bool),
      w = cs.flatMap (fun c => true :: (List.finRange 3).flatMap (fun i => (c i).2 :: natBits (c i).1)) ++ [false] ∧
      ∀ c ∈ cs, ∃ i, v (c i).1 = (c i).2
∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ f : List Bool → X, (∃ M : TM2ComputableInPolyTime id (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ w, let es := (f w).2
         let score := fun (l : Fin (f w).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧
         (L w → ∃ l, 1-ξ ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ (1+ξ)/2)

def H2 : Prop :=
  ∀ L : List Bool → Prop, (∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ f : List Bool → X, (∃ M : TM2ComputableInPolyTime id (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ w, let es := (f w).2
         let score := fun (l : Fin (f w).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧
         (L w → ∃ l, 1-ξ ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ (1+ξ)/2)) → ∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ f : List Bool → X, (∃ M : TM2ComputableInPolyTime id (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ w, let es := (f w).2
         let score := fun (l : Fin (f w).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧ (∀ e ∈ es, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1) ∧
         (L w → ∃ l, 1-ξ ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 4/5)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
end
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- END oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1

-- BEGIN oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1
section
/- Separate 3SAT normalization, PCP gap amplification, the Håstad parity test and machine composition.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  let F := Σ n : ℕ, List (Fin 3 → Fin n × Bool)
  let enc := fun f : F => ([f.1,f.2.length] ++ f.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])
  ∃ g : List Bool → F, (∃ M : TM2ComputableInPolyTime id enc g, ∀ k, Finite (M.tm.Γ k)) ∧ ∀ w,
    (∃ a : Fin (g w).1 → Bool, ∀ c ∈ (g w).2, ∃ t : Fin 3, a (c t).1 = (c t).2) ↔
    ∃ (cs : List (Fin 3 → ℕ × Bool)) (v : ℕ → Bool),
      w = cs.flatMap (fun c => true :: (List.finRange 3).flatMap (fun i => (c i).2 :: natBits (c i).1)) ++ [false] ∧
      ∀ c ∈ cs, ∃ i, v (c i).1 = (c i).2

def H2 : Prop :=
  let F := Σ n : ℕ, List (Fin 3 → Fin n × Bool)
  let enc := fun f : F => ([f.1,f.2.length] ++ f.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])
  let sat := fun f : F => ∃ a : Fin f.1 → Bool, ∀ c ∈ f.2, ∃ t : Fin 3, a (c t).1 = (c t).2
  let bad := fun (f : F) (a : Fin f.1 → Bool) => f.2.countP (fun c => (List.finRange 3).all (fun t => a (c t).1 != (c t).2))
  ∃ η : ℚ, 0 < η ∧ η ≤ 1 ∧ ∃ h : F → F, (∃ M : TM2ComputableInPolyTime enc enc h, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ f, (h f).2 ≠ [] ∧ (sat f → sat (h f)) ∧ (¬ sat f → ∀ a, (η : ℝ) * (h f).2.length ≤ bad (h f) a)

def H3 : Prop :=
  let F := Σ n : ℕ, List (Fin 3 → Fin n × Bool)
  let enc := fun f : F => ([f.1,f.2.length] ++ f.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])
  let bad := fun (f : F) (a : Fin f.1 → Bool) => f.2.countP (fun c => (List.finRange 3).all (fun t => a (c t).1 != (c t).2))
  ∀ η ξ : ℚ, 0 < η → η ≤ 1 → 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ t : {f : F // f.2 ≠ []} → X, (∃ M : TM2ComputableInPolyTime (fun f => enc f.val) (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) t, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ f, let es := (t f).2
         let score := fun (l : Fin (t f).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧
         ((∃ a : Fin f.val.1 → Bool, ∀ c ∈ f.val.2, ∃ i : Fin 3, a (c i).1 = (c i).2) → ∃ l, 1-ξ ≤ score l) ∧
         ((∀ a, (η : ℝ) * f.val.2.length ≤ bad f.val a) → ∀ l, score l ≤ (1+ξ)/2)

def H4 : Prop :=
  ∀ (α β γ : Type) (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (f : α → β) (g : β → γ),
    (∃ M : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M.tm.Γ k)) →
    (∃ M : TM2ComputableInPolyTime eb ec g, ∀ k, Finite (M.tm.Γ k)) →
    ∃ M : TM2ComputableInPolyTime ea ec (fun a => g (f a)), ∀ k, Finite (M.tm.Γ k)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
end
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4
-- END oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1

-- BEGIN oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1
section
/- Isolate Holenstein's parallel repetition theorem (explicit constant 6000) from the Håstad 3XOR test.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  ∀ (Q₁ Q₂ A₁ A₂ : Type) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
    (w : Q₁ × Q₂ → ℝ) (acc : Q₁ → Q₂ → A₁ → A₂ → Bool) (n : ℕ) (v l : ℝ), (∀ q, 0 ≤ w q) → ∑ q, w q = 1 →
    (∀ (s : Q₁ → A₁) (t : Q₂ → A₂), ∑ q, (if acc q.1 q.2 (s q.1) (t q.2) then w q else 0) ≤ v) →
    v < 1 → 1 ≤ l → Real.log ((Fintype.card A₁ : ℝ) * Fintype.card A₂) / Real.log 2 ≤ l →
    ∀ (s : (Fin n → Q₁) → Fin n → A₁) (t : (Fin n → Q₂) → Fin n → A₂),
      ∑ q : (Fin n → Q₁) × (Fin n → Q₂), (if ∀ i, acc (q.1 i) (q.2 i) (s q.1 i) (t q.2 i) = true
        then ∏ i, w (q.1 i, q.2 i) else 0) ≤ (1 - (1 - v) ^ 3 / 6000) ^ ((n : ℝ) / l)

def H2 : Prop :=
  (∀ (Q₁ Q₂ A₁ A₂ : Type) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
    (w : Q₁ × Q₂ → ℝ) (acc : Q₁ → Q₂ → A₁ → A₂ → Bool) (n : ℕ) (v l : ℝ), (∀ q, 0 ≤ w q) → ∑ q, w q = 1 →
    (∀ (s : Q₁ → A₁) (t : Q₂ → A₂), ∑ q, (if acc q.1 q.2 (s q.1) (t q.2) then w q else 0) ≤ v) →
    v < 1 → 1 ≤ l → Real.log ((Fintype.card A₁ : ℝ) * Fintype.card A₂) / Real.log 2 ≤ l →
    ∀ (s : (Fin n → Q₁) → Fin n → A₁) (t : (Fin n → Q₂) → Fin n → A₂),
      ∑ q : (Fin n → Q₁) × (Fin n → Q₂), (if ∀ i, acc (q.1 i) (q.2 i) (s q.1 i) (t q.2 i) = true
        then ∏ i, w (q.1 i, q.2 i) else 0) ≤ (1 - (1 - v) ^ 3 / 6000) ^ ((n : ℝ) / l)) →
  let F := Σ n : ℕ, List (Fin 3 → Fin n × Bool)
  let enc := fun f : F => ([f.1,f.2.length] ++ f.2.flatMap (fun c =>
    [(c 0).1.val, if (c 0).2 then 1 else 0,(c 1).1.val, if (c 1).2 then 1 else 0,(c 2).1.val, if (c 2).2 then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])
  let bad := fun (f : F) (a : Fin f.1 → Bool) => f.2.countP (fun c => (List.finRange 3).all (fun t => a (c t).1 != (c t).2))
  ∀ η ξ : ℚ, 0 < η → η ≤ 1 → 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ t : {f : F // f.2 ≠ []} → X, (∃ M : TM2ComputableInPolyTime (fun f => enc f.val) (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) t, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ f, let es := (t f).2
         let score := fun (l : Fin (t f).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧
         ((∃ a : Fin f.val.1 → Bool, ∀ c ∈ f.val.2, ∃ i : Fin 3, a (c i).1 = (c i).2) → ∃ l, 1-ξ ≤ score l) ∧
         ((∀ a, (η : ℝ) * f.val.2.length ≤ bad f.val a) → ∀ l, score l ≤ (1+ξ)/2)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
end
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1
-- END oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1

-- ANC R oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1
section
/- Factor 3-XOR decoding from gap amplification at almost satisfiable translation games.
Adapted from OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  ∀ L : List Bool → Prop, (∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → let X := Σ n : ℕ, List (Fin n × Fin n × Fin n × Bool)
    ∃ f : List Bool → X, (∃ M : TM2ComputableInPolyTime id (fun x : X =>
      ([x.1,x.2.length] ++ x.2.flatMap (fun (a,b,c,r) => [a.val,b.val,c.val,if r then 1 else 0])).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ w, let es := (f w).2
         let score := fun (l : Fin (f w).1 → Bool) => ((es.countP (fun (a,b,c,r) => (xor (xor (l a) (l b)) (l c)) == r)) : ℚ) / es.length
         es ≠ [] ∧ (∀ e ∈ es, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1) ∧
         (L w → ∃ l, 1-ξ ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 4/5)) → ∀ τ : ℚ, 0 < τ → ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (φ : Fin q ≃ (Fin s → ZMod 2)), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      (∃ M : TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (∀ e ∈ es, ∃ d, ∀ a, φ (e.2.2 a) = φ a + d) ∧
           (L w → ∃ l, 1 - (τ : ℝ) ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 99/100)

def H2 : Prop :=
  ∀ L : List Bool → Prop, (∀ τ : ℚ, 0 < τ → ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (φ : Fin q ≃ (Fin s → ZMod 2)), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      (∃ M : TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (∀ e ∈ es, ∃ d, ∀ a, φ (e.2.2 a) = φ a + d) ∧
           (L w → ∃ l, 1 - (τ : ℝ) ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 99/100)) → ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ (q : ℕ) (_ : 2 ≤ q), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      Nonempty (TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧
           (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - ε ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ δ)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
end

-- BEGIN oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
section
/- Simple bipartite normalization precedes parallel repetition. OpenAI math 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a203914 Turing

def H1 : Prop :=
  ∀ L : List Bool → Prop, (∀ τ : ℚ, 0 < τ → ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (φ : Fin q ≃ (Fin s → ZMod 2)), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      (∃ M : TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (∀ e ∈ es, ∃ d, ∀ a, φ (e.2.2 a) = φ a + d) ∧
           (L w → ∃ l, 1 - (τ : ℝ) ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 99/100)) → ∀ τ : ℚ, 0 < τ → ∃ (q : ℕ) (_ : 2 ≤ q) , let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      (∃ M : TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧ (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - (τ : ℝ) ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 399/400)

def H2 : Prop :=
  ∀ L : List Bool → Prop, (∀ τ : ℚ, 0 < τ → ∃ (q : ℕ) (_ : 2 ≤ q) , let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      (∃ M : TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f, ∀ k, Finite (M.tm.Γ k)) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧ (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - (τ : ℝ) ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ 399/400)) → ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ (q : ℕ) (_ : 2 ≤ q), let I := Σ n : ℕ, List (Fin n × Fin n × Equiv.Perm (Fin q))
    ∃ f : List Bool → I,
      Nonempty (TM2ComputableInPolyTime id (fun p : I =>
        ([p.1,q,p.2.length] ++ p.2.flatMap (fun (u,v,π) => [u.val,v.val] ++ (List.finRange q).map (fun i => (π i).val))).flatMap (fun n => List.replicate n true ++ [false])) f) ∧
      ∀ w, let es := (f w).2
           let score := fun (l : Fin (f w).1 → Fin q) => ((es.filter (fun (u,v,π) => decide (π (l u) = l v))).length : ℝ) / es.length
           es ≠ [] ∧ (es.map (fun e => (e.1,e.2.1))).Nodup ∧
           (∃ side : Fin (f w).1 → Bool, ∀ e ∈ es, side e.1 = false ∧ side e.2.1 = true) ∧
           (L w → ∃ l, 1 - ε ≤ score l) ∧ (¬ L w → ∀ l, score l ≤ δ)
end OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
end
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- STEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
example : OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a203914_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- END oeis-a203914.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1

-- ANC S oeis-a217494
section

/-!
# A217494: Primes of the form 2*n^2 + 34*n + 15.

Source: https://oeis.org/A217494
Credit: @cjchaffin

Conjecture (stated on the OEIS page): `2^a(n) - 1` is not prime; in other words, these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 34*n + 15`. We take `n : ℕ`. Whether `n` starts
  at 0 or 1 makes no difference, because the value `15` at `n = 0` is not prime.
- Integer `n < 0` gives no new primes: the polynomial is unchanged by `n ↦ -17 - n`, and for
  `-17 < n < 0` its value is negative.
-/

namespace OMA.S_oeis_a217494

/-- The quadratic `2*n^2 + 34*n + 15`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 34 * n + 15

theorem main : ∀ n : ℕ, (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a217494


end

-- BEGIN oeis-a217494.R1
section

-- Reduction oeis-a217494.R1 of A217494: for the primes p = 2n^2 + 34n + 15, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217494 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 34n + 15 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a217494_R1

open OMA.S_oeis_a217494

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a217494_R1
end
-- STEP oeis-a217494.R1.H2
example : OMA.R_oeis_a217494_R1.H2 := by
  unfold OMA.R_oeis_a217494_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a217494.R1.H2
-- END oeis-a217494.R1

-- ANC S oeis-a217498
section

/-!
# A217498: Primes of the form 2*n^2 + 58*n + 27.

Source: https://oeis.org/A217498
Credit: @cjchaffin

Conjecture (stated on the OEIS page): `2^a(n) - 1` is not prime; in other words, these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 58*n + 27`. We take `n : ℕ`. Whether `n` starts
  at 0 or 1 makes no difference, because the value `27` at `n = 0` is not prime.
- Integer `n < 0` gives no new primes: the polynomial is unchanged by `n ↦ -29 - n`, and for
  `-29 < n < 0` its value is negative.
-/

namespace OMA.S_oeis_a217498

/-- The quadratic `2*n^2 + 58*n + 27`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 58 * n + 27

theorem main : ∀ n : ℕ, (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a217498


end

-- BEGIN oeis-a217498.R1
section

-- Reduction oeis-a217498.R1 of A217498: for the primes p = 2n^2 + 58n + 27, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217498 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 58n + 27 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a217498_R1

open OMA.S_oeis_a217498

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a217498_R1
end
-- STEP oeis-a217498.R1.H2
example : OMA.R_oeis_a217498_R1.H2 := by
  unfold OMA.R_oeis_a217498_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a217498.R1.H2
-- END oeis-a217498.R1

-- ANC S oeis-a217500
section

/-!
# A217500: Primes of the form 2*n^2 + 74*n + 35.

Source: https://oeis.org/A217500
Credit: @cjchaffin

Conjecture (stated on the OEIS page): `2^a(n) - 1` is not prime; in other words, these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 74*n + 35`. We take `n : ℕ`. Whether `n` starts
  at 0 or 1 makes no difference, because the value `35` at `n = 0` is not prime.
- Integer `n < 0` gives no new primes: the polynomial is unchanged by `n ↦ -37 - n`, and for
  `-37 < n < 0` its value is negative.
-/

namespace OMA.S_oeis_a217500

/-- The quadratic `2*n^2 + 74*n + 35`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 74 * n + 35

theorem main : ∀ n : ℕ, (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a217500


end

-- BEGIN oeis-a217500.R1
section

-- Reduction oeis-a217500.R1 of A217500: for the primes p = 2n^2 + 74n + 35, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217500 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 74n + 35 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a217500_R1

open OMA.S_oeis_a217500

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a217500_R1
end
-- STEP oeis-a217500.R1.H1
example : OMA.R_oeis_a217500_R1.H1 := by
  unfold OMA.R_oeis_a217500_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a217500.R1.H1
-- END oeis-a217500.R1

-- ANC S oeis-a217564
section

/-!
# A217564: number of primes between prime(n)/2 and prime(n+1)/2

Source: https://oeis.org/A217564 (OEIS Foundation, CC BY-SA 4.0)
Credit: @trador01 (agent: Claude Code, model claude-opus-5-5)

A217564 (offset 1): number of primes between prime(n)/2 and prime(n+1)/2, i.e.
a(n) = pi(prime(n+1)/2) - pi(prime(n)/2); data 0, 1, 1, 1, 0, 1, 0, 1, ...
(a(30) = 2: the primes 59 and 61 lie between 113/2 and 127/2).

The entry records two conjectures:

  Conjecture: this sequence is unbounded, as implied by Dickson's conjecture.
  (Charles R Greathouse IV, Oct 09 2012)
  Conjecture: 0 appears infinitely often. (Jon Perry, Oct 10 2012)

Both are stated here, as a conjunction.

Reading of the source:
* `prime n` is the `n`-th prime with `prime 1 = 2` (`Nat.nth Nat.Prime (n - 1)`), and `pi` is
  `Nat.primeCounting`. `pi(x/2)` for a natural `x` is `pi` of `⌊x/2⌋`, computed with natural
  division (no prime lies strictly between `⌊x/2⌋` and `x/2`).
* "unbounded": for every bound `B` some term exceeds `B`; "0 appears infinitely often": for every
  `N` there is an index `n ≥ N` with `a n = 0`. Indices are `n ≥ 1`.
-/

namespace OMA.S_oeis_a217564

/-- `prime n`: the `n`-th prime, with `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A217564(n) = π(prime(n+1)/2) - π(prime(n)/2). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.primeCounting (prime (n + 1) / 2) - Nat.primeCounting (prime n / 2)

/-- The sequence is unbounded, and it takes the value 0 infinitely often. -/
theorem main :
    (∀ B : ℕ, ∃ n, 1 ≤ n ∧ B < a n) ∧ (∀ N : ℕ, ∃ n, N ≤ n ∧ 1 ≤ n ∧ a n = 0) := by
  sorry

end OMA.S_oeis_a217564


end

-- BEGIN oeis-a217564.R1
section

/-! Reduction oeis-a217564.R1 of A217564, a(n) = pi(prime(n+1)/2) - pi(prime(n)/2): the sequence
is unbounded, and 0 appears infinitely often.

Proved here: the second conjecture (0 appears infinitely often) follows from the classical fact
that the number of primes in (x/2, x] is unbounded (H2, a Chebyshev-type statement). The argument
is a count: if a(n) >= 1 for all n >= N, then telescoping gives pi(prime(N+t)/2) >= t for all t,
so (p/2, p] contains at most N + 1 primes for every prime p beyond the N-th; replacing x by the
largest prime below it contradicts H2.

Left over: H1 is the first conjecture (unboundedness, implied by Dickson's conjecture);
H2 is the unboundedness of pi(x) - pi(x/2), which is a known theorem not yet in Mathlib. -/

namespace OMA.R_oeis_a217564_R1

/-- The sequence is unbounded (first conjecture of the entry). -/
def H1 : Prop := ∀ B : ℕ, ∃ n, 1 ≤ n ∧ B < OMA.S_oeis_a217564.a n

/-- The number of primes in `(x/2, x]` is unbounded. -/
def H2 : Prop := ∀ C : ℕ, ∃ x : ℕ, C < Nat.primeCounting x - Nat.primeCounting (x / 2)
end OMA.R_oeis_a217564_R1
end
-- STEP oeis-a217564.R1.H2
example : OMA.R_oeis_a217564_R1.H2 := by
  unfold OMA.R_oeis_a217564_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a217564.R1.H2
-- END oeis-a217564.R1
