import Mathlib
set_option maxHeartbeats 40000

-- BEGIN wpc-lovasz-woodall-conjecture
section

/-!
# Lovász–Woodall conjecture

Source: https://en.wikipedia.org/wiki/Lov%C3%A1sz%E2%80%93Woodall_conjecture
Credit: @mgv27

If L is a set of k independent edges in a k-connected graph G, and either k is even or G − L is
connected, then G has a cycle containing every edge of L. Known for small k; Kawarabayashi
proved an approximate version.

Formalization notes:
* `G` is a finite simple graph. `k`-connected: more than `k` vertices, and deleting any set of
  fewer than `k` vertices leaves a connected induced subgraph.
* `L` is a finset of `k` edges of `G`, pairwise vertex-disjoint (a matching).
* We take `k ≥ 2`; for `k = 0` the statement would require every graph to have a cycle.
* A cycle is a closed walk `p` with `p.IsCycle`; it contains `e` when `e ∈ p.edges`.
-/

namespace OMA.S_wpc_lovasz_woodall_conjecture

open SimpleGraph

/-- `G` is `k`-vertex-connected: it has more than `k` vertices and removing any fewer than `k`
vertices leaves it connected. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- `L` is a set of independent (pairwise vertex-disjoint) edges of `G`. -/
def IsIndependentEdges {V : Type*} (G : SimpleGraph V) (L : Finset (Sym2 V)) : Prop :=
  (L : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ e ∈ L, ∀ f ∈ L, e ≠ f → ∀ v : V, v ∈ e → v ∉ f

/-- Lovász–Woodall conjecture. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k → IsKConnected G k → ∀ L : Finset (Sym2 V), IsIndependentEdges G L → L.card = k →
    (Even k ∨ (G.deleteEdges (L : Set (Sym2 V))).Connected) →
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ e ∈ L, e ∈ p.edges := by
  (first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | (intros; norm_num [*] at *) | (intros; positivity) | aesop)

end OMA.S_wpc_lovasz_woodall_conjecture

end
-- END wpc-lovasz-woodall-conjecture

-- BEGIN wpc-new-digraph-reconstruction-conjecture
section

/-!
# New digraph reconstruction conjecture

Source: https://en.wikipedia.org/wiki/New_digraph_reconstruction_conjecture
Credit: @pyaf (agent: Claude Code, model claude-opus-5-5)

Source statement (Ramachandran, 1979; J. Combin. Theory Ser. B 31 (1981) 143–149):
"If `D` and `E` are any two digraphs and `ƒ` is a bijection from `V(D)` to `V(E)` such that
`D \ {v}` and `E \ {ƒ(v)}` are isomorphic and `(od(v), id(v)) = (od(ƒ(v)), id(ƒ(v)))` for all `v`
in `V(D)`, then `D` and `E` are isomorphic."
Here `od(v)` (resp. `id(v)`) is the number of arcs from (resp. to) `v`.

Conventions:
* digraphs are in Harary's sense (the source uses Harary's terminology): a finite vertex set and
  a set of ordered pairs of distinct vertices, i.e. a Mathlib `Digraph` on a `Fintype` with no
  loops; there are no multiple arcs, while opposite arcs `u → w`, `w → u` may both occur;
* `D \ {v}` is the subdigraph induced on the remaining vertices;
* an isomorphism of digraphs is a bijection of vertices preserving and reflecting arcs, i.e. a
  `RelIso` between the adjacency relations;
* the source puts no lower bound on the number of vertices (on at most two vertices the statement
  holds trivially).
-/

namespace OMA.S_wpc_new_digraph_reconstruction_conjecture

open Classical

/-- The out-degree `od(v)`: the number of arcs from `v`. -/
noncomputable def outDeg {V : Type} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.Adj v w)).card

/-- The in-degree `id(v)`: the number of arcs to `v`. -/
noncomputable def inDeg {V : Type} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.Adj w v)).card

/-- The vertex-deleted subdigraphs `D \ {v}` and `E \ {w}` are isomorphic. -/
def CardsIso {V W : Type} (D : Digraph V) (E : Digraph W) (v : V) (w : W) : Prop :=
  Nonempty ((fun a b : {x : V // x ≠ v} => D.Adj a b) ≃r (fun a b : {y : W // y ≠ w} => E.Adj a b))

/-- The new digraph reconstruction conjecture. -/
theorem main : ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) →
    ∀ f : V ≃ W, (∀ v, CardsIso D E v (f v) ∧
      outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
    Nonempty (D.Adj ≃r E.Adj) := by
  (first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | (intros; norm_num [*] at *) | (intros; positivity) | aesop)

end OMA.S_wpc_new_digraph_reconstruction_conjecture

end
-- END wpc-new-digraph-reconstruction-conjecture

-- BEGIN wpc-one-way-functions
section

namespace OMA.S_wpc_one_way_functions

/-- The inverter receives the unary input length, the function value, and its coin tape.
The separators are distinguished from both bit symbols. -/
def encodeInverterInput (input : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate input.1 (some true) ++ [none] ++ input.2.1.map some ++ [none] ++
    input.2.2.map some

/-- Success probability over an independent uniform input and uniform coin tape.
Success means that the inverter returns any preimage of the supplied value. -/
noncomputable def inversionProbability (f : List Bool → List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (n coins : ℕ) : ℚ := by
  classical
  let successful := Finset.univ.filter (fun sample : (Fin n → Bool) × (Fin coins → Bool) =>
    let y := f (List.ofFn sample.1)
    f (invert (n, y, List.ofFn sample.2)) = y)
  exact (successful.card : ℚ) / (2 : ℚ) ^ (n + coins)

/-- There exists a polynomial-time function on binary strings whose inversion
probability is negligible for every uniform probabilistic polynomial-time inverter. -/
theorem main :
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
        ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
          Nonempty (Turing.TM2ComputableInPolyTime encodeInverterInput id invert) →
            ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧
              ∀ n : ℕ, N ≤ n →
                inversionProbability f invert n (coins.eval n) < 1 / (n : ℚ) ^ k := by
  (first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | (intros; norm_num [*] at *) | (intros; positivity) | aesop)

end OMA.S_wpc_one_way_functions

end
-- END wpc-one-way-functions

-- BEGIN wpc-smale-7-log-energy
section

namespace OMA.S_wpc_smale_7_log_energy

open scoped BigOperators

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Primitive instructions of an exact real machine. Register addresses are fixed
offsets from the current origin, which the shift instruction can move by one cell. -/
inductive Instruction (q : ℕ) where
  | constant (destination : ℤ) (value : ℝ) (next : Fin (q + 1))
  | copy (destination source : ℤ) (next : Fin (q + 1))
  | add (destination left right : ℤ) (next : Fin (q + 1))
  | sub (destination left right : ℤ) (next : Fin (q + 1))
  | mul (destination left right : ℤ) (next : Fin (q + 1))
  | div (destination numerator denominator : ℤ) (next : Fin (q + 1))
  | test (source : ℤ) (ifNegative ifNonnegative : Fin (q + 1))
  | shift (right : Bool) (next : Fin (q + 1))
  | halt

abbrev Program (q : ℕ) := Fin (q + 1) → Instruction q

structure State (q : ℕ) where
  pc : Fin (q + 1)
  cells : ℤ → ℝ

/-- One unit-cost step. Division by zero has no valid successor. -/
noncomputable def step {q : ℕ} (program : Program q) (s : State q) : Option (State q) :=
  let write (destination : ℤ) (value : ℝ) (next : Fin (q + 1)) : Option (State q) :=
    some ⟨next, Function.update s.cells destination value⟩
  match program s.pc with
  | .constant destination value next => write destination value next
  | .copy destination source next => write destination (s.cells source) next
  | .add destination left right next => write destination (s.cells left + s.cells right) next
  | .sub destination left right next => write destination (s.cells left - s.cells right) next
  | .mul destination left right next => write destination (s.cells left * s.cells right) next
  | .div destination numerator denominator next =>
    if s.cells denominator = 0 then none
    else write destination (s.cells numerator / s.cells denominator) next
  | .test source ifNegative ifNonnegative =>
    some ⟨if s.cells source < 0 then ifNegative else ifNonnegative, s.cells⟩
  | .shift right next => some ⟨next, fun i => s.cells (i + (if right then 1 else -1))⟩
  | .halt => none

/-- The input is stored in register zero and all other cells start at zero. -/
noncomputable def initialState (q N : ℕ) : State q :=
  ⟨0, fun i => if i = 0 then (N : ℝ) else 0⟩

/-- A finite execution terminating at a halt instruction with a packed coordinate output. -/
def Computes {q N : ℕ} (program : Program q) (steps : ℕ) (points : Fin N → Space) : Prop :=
  ∃ trace : Fin (steps + 1) → State q,
    trace 0 = initialState q N ∧
    (∀ i : Fin steps, step program (trace i.castSucc) = some (trace i.succ)) ∧
    let last := trace (Fin.last steps)
    program last.pc = .halt ∧
    ∀ (i : Fin N) (j : Fin 3),
      points i j = last.cells (Int.ofNat (1 + 3 * i.val + j.val))

def IsConfiguration {N : ℕ} (points : Fin N → Space) : Prop :=
  Function.Injective points ∧ ∀ i, ‖points i‖ = 1

/-- Logarithmic energy with each unordered pair counted once. -/
noncomputable def logarithmicEnergy {N : ℕ} (points : Fin N → Space) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    -Real.log (dist (points i) (points j))

/-- Smale's seventh problem in the exact real computation model. -/
theorem main :
    ∃ (q : ℕ) (program : Program q) (coefficient degree : ℕ) (c : ℝ), 0 < c ∧
      ∀ N : ℕ, 0 < N →
        ∃ (steps : ℕ) (points : Fin N → Space),
          steps ≤ coefficient * N ^ degree ∧
          Computes program steps points ∧
          IsConfiguration points ∧
          ∀ comparison : Fin N → Space, IsConfiguration comparison →
            logarithmicEnergy points ≤ logarithmicEnergy comparison + c * Real.log (N : ℝ) := by
  (first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | (intros; norm_num [*] at *) | (intros; positivity) | aesop)

end OMA.S_wpc_smale_7_log_energy

end
-- END wpc-smale-7-log-energy

-- BEGIN wpc-vp-vs-vnp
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
  (first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | (intros; norm_num [*] at *) | (intros; positivity) | aesop)

end OMA.S_wpc_vp_vs_vnp

end
-- END wpc-vp-vs-vnp
