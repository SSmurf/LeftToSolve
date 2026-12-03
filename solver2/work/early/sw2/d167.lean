import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Logic.Relation
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- ANC S mo-280192
section

/-!
# Is there always one integer between these two rational numbers?

Source: https://mathoverflow.net/questions/280192/is-there-always-one-integer-between-these-two-rational-numbers
Credit: @mgv27

It appears that for each integer $k \geq 2$ there is always one integer $c$ satisfying
$$\frac{3^k-2^k}{2^k-1} < c \leq \frac{3^k-1}{2^k}.$$
Can this be proved?

Formalization notes:
* `main` states the expected "yes": for every `k ≥ 2` some integer `c` lies in the half-open
  interval `((3^k - 2^k)/(2^k - 1), (3^k - 1)/2^k]`, computed in `ℚ`.
* Writing `3^k = q 2^k + r` with `0 ≤ r < 2^k` (so `q = ⌊(3/2)^k⌋` is the only candidate), the
  condition is equivalent to `q + r < 2^k`, i.e. `2^k {(3/2)^k} + ⌊(3/2)^k⌋ ≤ 2^k - 1`.
  This is the classical open condition from the ideal Waring problem (`g(k) = 2^k + q - 2`);
  Mahler showed only finitely many `k` can fail, non-effectively. Verified numerically for
  `2 ≤ k < 3000`.
-/

namespace OMA.S_mo_280192

/-- The lower (strict) endpoint `(3^k - 2^k) / (2^k - 1)`. -/
def lower (k : ℕ) : ℚ := ((3 : ℚ) ^ k - 2 ^ k) / (2 ^ k - 1)

/-- The upper (inclusive) endpoint `(3^k - 1) / 2^k`. -/
def upper (k : ℕ) : ℚ := ((3 : ℚ) ^ k - 1) / 2 ^ k

/-- For every `k ≥ 2` there is an integer `c` with `lower k < c ≤ upper k`. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ c : ℤ, lower k < c ∧ (c : ℚ) ≤ upper k := by
  sorry

end OMA.S_mo_280192


end

-- BEGIN mo-280192.R1
section

namespace OMA.R_mo_280192_R1

open OMA.S_mo_280192

/-- Exact finite certificate: use the least integer multiple of `2^k` at or above `3^k`. -/
def H1 : Prop := ∀ i : Fin 4095,
  let k := i.val + 2
  let m := (3^k - 1) / 2^k + 1
  3^k + m ≤ 2^k * m

/-- Above the cutoff, it suffices to bound multiples indexed by integers prime to three. -/
def H2 : Prop := ∀ k m : ℕ, 4096 < k → ¬ 3 ∣ m → 3^k ≤ 2^k*m → 3^k + m ≤ 2^k*m

lemma extend_from_first {a b : ℕ} (hb : 0 < b) (ha : 0 < a)
    (first : a + ((a-1)/b+1) ≤ b*((a-1)/b+1))
    {m : ℕ} (above : a ≤ b*m) : a + m ≤ b*m := by
  have hq : (a-1)/b < m := (Nat.div_lt_iff_lt_mul hb).2 (by rw [Nat.mul_comm]; omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show (a-1)/b+1 ≤ m by omega)
  rw [ht, Nat.mul_add]
  have ht' : t ≤ b*t := by simpa using Nat.mul_le_mul_right t hb
  omega

lemma separation (prefixBound : H1) (tailBound : H2) (k : ℕ) (hk : 2 ≤ k) :
    ∀ m : ℕ, 3^k ≤ 2^k*m → 3^k + m ≤ 2^k*m := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m above
    by_cases small : k ≤ 4096
    · have finite := prefixBound ⟨k-2, by omega⟩
      dsimp only at finite
      rw [Nat.sub_add_cancel hk] at finite
      exact extend_from_first (by positivity) (by positivity) finite above
    by_cases multiple : 3 ∣ m
    · obtain ⟨u, rfl⟩ := multiple
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ, pow_succ] at above ⊢
      have prev : 3^j ≤ 2^j * (2*u) := by nlinarith only [above]
      have gap := ih j (by omega) (by omega) (2*u) prev
      nlinarith only [gap, Nat.zero_le u]
    · exact tailBound k m (by omega) multiple above
end OMA.R_mo_280192_R1
end
-- STEP mo-280192.R1.H1
example : OMA.R_mo_280192_R1.H1 := by
  unfold OMA.R_mo_280192_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-280192.R1.H1
-- END mo-280192.R1

-- ANC S mo-370694
section

namespace OMA.S_mo_370694

abbrev Vertex (height : ℕ) := Fin (2 ^ (height + 1) - 1)

/-- Vertices have heap labels starting at one, and each non-root
vertex is joined to the vertex with half its label, rounded down. -/
def binaryTree (height : ℕ) : SimpleGraph (Vertex height) :=
  SimpleGraph.fromRel fun v w => (v.val + 1) / 2 = w.val + 1

/-- A move sends the whole source pile to an occupied vertex
at distance equal to the size of the source pile. -/
def Move (height : ℕ) (before after : Vertex height → ℕ) : Prop :=
  ∃ src dst : Vertex height,
    src ≠ dst ∧ 0 < before src ∧ 0 < before dst ∧
      (binaryTree height).dist src dst = before src ∧
      after = fun v => if v = src then 0
        else if v = dst then before dst + before src else before v

/-- All frogs can end at the root of a complete binary tree
whenever its height is different from two. -/
theorem main :
    ∀ height : ℕ, height ≠ 2 →
      Relation.ReflTransGen (Move height) (fun _ => 1)
        (fun v => if v.val = 0 then 2 ^ (height + 1) - 1 else 0) := by
  sorry

end OMA.S_mo_370694


end

-- BEGIN mo-370694.R1
section

-- Reduction of the root-gathering problem to a bounded core and a six-level strip.
-- Credit: @Chihiro-g
namespace OMA.R_mo_370694_R1

open OMA.S_mo_370694



/-- Exponential supply of available bottom cherries in the large-height regime. -/
theorem powerDominates (s : ℕ) (hs : 32 ≤ s) : (64*s)^2 ≤ 2^(s-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction n with
  | zero => decide
  | succ n ih =>
    have he : 32+(n+1)-2 = (32+n-2)+1 := by omega
    rw [he, pow_succ]
    calc
      (64*(32+(n+1)))^2 ≤ 2*(64*(32+n))^2 := by nlinarith [Nat.zero_le (n^2)]
      _ ≤ _ := by omega

/-- Split U cherries into chains with q and q-1 cherries. -/
theorem chainCounts {q U : ℕ} (hq : 2 ≤ q) (hb : q*q ≤ U) :
    ∃ x y : ℕ, q*x + (q-1)*y = U ∧ (q-1)*(x+y) ≤ U := by
  have hd := Nat.div_add_mod U q
  have he : q - 1 + 1 = q := by omega
  have hbound : q ≤ U/q := (Nat.le_div_iff_mul_le (by omega)).mpr hb
  by_cases hh : U%q = 0
  · refine ⟨U/q,0,?_,?_⟩
    · simpa [hh] using hd
    · simp only [Nat.add_zero, hh] at *
      nlinarith [Nat.mul_le_mul_right (U/q) (Nat.sub_le q 1)]
  · have hm := Nat.mod_lt U (by omega : 0 < q)
    let y := q-U%q
    have hy : y + U%q = q := by dsimp [y]; omega
    let x := U/q+1-y
    have hx : x+y = U/q+1 := by dsimp [x]; omega
    have mul := congrArg (fun m : ℕ => q*m) hx
    have submul := congrArg (fun m : ℕ => m*y) he
    have eq : q*x+(q-1)*y = U := by nlinarith
    refine ⟨x,y,eq,?_⟩
    nlinarith [Nat.mul_le_mul_right x (Nat.sub_le q 1)]

/-- Per-copy capacities for the six-level strip. One cherry has three frogs.
The two terminal depths are 3q and 3q-3, and a seed contains s cherries. -/
theorem parameters (h : ℕ) (hh : 129 ≤ h) :
    ∃ e x y : ℕ, let s := 2^e; let L := s+3; let A := 2^(L-5); let q := h/3
      16 ≤ s ∧ L < h ∧ 2*L+2 ≤ 3*s ∧ s < q-1 ∧
      q*x+(q-1)*y = 21*A ∧ x+y ≤ A ∧ s*(x+y) ≤ 8*A := by
  have finish (s : ℕ) (hcap : 21*s ≤ 8*(h/3-1))
      (hbig : h/3*(h/3) ≤ 21*2^(s-2)) :
      ∃ x y : ℕ, h/3*x+(h/3-1)*y=21*2^(s-2) ∧ x+y ≤ 2^(s-2) ∧
        s*(x+y) ≤ 8*2^(s-2) := by
    obtain ⟨x,y,hxy,hm⟩ := chainCounts (q := h/3) (by omega) hbig
    have a := Nat.mul_le_mul_right (x+y) (by omega : 21 ≤ h/3-1)
    have b := Nat.mul_le_mul_right (x+y) hcap
    refine ⟨x,y,hxy,by nlinarith,?_⟩
    nlinarith [Nat.mul_le_mul_left 8 hm]
  by_cases small : h < 1024
  · have hq : h/3 ≤ 341 := by omega
    have hc : 21*16 ≤ 8*(h/3-1) := by omega
    have hb : h/3*(h/3) ≤ 21*2^(16-2) :=
      (Nat.mul_le_mul hq hq).trans (by decide)
    obtain ⟨x,y,hxy,h1,h2⟩ := finish 16 hc hb
    exact ⟨4,x,y,by decide,by omega,by decide,by omega,hxy,h1,h2⟩
  · let e := Nat.log 2 (h/32)
    let s := 2^e
    have lo : s ≤ h/32 := Nat.pow_log_le_self 2 (by omega)
    have hi : h/32 < 2*s := by
      simpa [s,e,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (b:=2) (by decide) (h/32)
    have hs : 32 ≤ s := by
      have he : 5 ≤ e := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      exact Nat.pow_le_pow_right (by decide : 0 < 2) he
    have sq := powerDominates s hs
    have hq : h/3 ≤ 64*s := by omega
    have hc : 21*s ≤ 8*(h/3-1) := by omega
    have hb : h/3*(h/3) ≤ 21*2^(s-2) := by
      have a := Nat.mul_le_mul hq hq
      nlinarith
    obtain ⟨x,y,hxy,h1,h2⟩ := finish s hc hb
    refine ⟨e,x,y,?_⟩
    change 16 ≤ s ∧ s+3 < h ∧ 2*(s+3)+2 ≤ 3*s ∧ s < h/3-1 ∧
      h/3*x+(h/3-1)*y = 21*2^(s+3-5) ∧ x+y ≤ 2^(s+3-5) ∧ s*(x+y) ≤ 8*2^(s+3-5)
    rw [show s+3-5=s-2 by omega]
    exact ⟨by omega, by omega, by omega, by omega, hxy, h1, h2⟩


/-- Finish a core of height at most 128. Frogs from higher levels are already at
the root. Distances and moves are those of the original ambient tree. -/
def H1 : Prop :=
  ∀ h k : ℕ, k ≤ h → k ≤ 128 → k ≠ 2 →
    Relation.ReflTransGen (Move h)
      (fun v => if v.val = 0 then 2^(h+1) - 2^(k+1) + 1
                else if v.val + 1 < 2^(k+1) then 1 else 0)
      (fun v => if v.val = 0 then 2^(h+1) - 1 else 0)

/-- Transfer the six deepest occupied non-root layers to the root, leaving every
frog in the smaller core in place. This is one strip, at arbitrary depth. -/
def H2 : Prop :=
  ∀ h k : ℕ, k ≤ h → 129 ≤ k →
    Relation.ReflTransGen (Move h)
      (fun v => if v.val = 0 then 2^(h+1) - 2^(k+1) + 1
                else if v.val + 1 < 2^(k+1) then 1 else 0)
      (fun v => if v.val = 0 then 2^(h+1) - 2^(k-6+1) + 1
                else if v.val + 1 < 2^(k-6+1) then 1 else 0)
end OMA.R_mo_370694_R1
end
-- STEP mo-370694.R1.H1
example : OMA.R_mo_370694_R1.H1 := by
  unfold OMA.R_mo_370694_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-370694.R1.H1
-- STEP mo-370694.R1.H2
example : OMA.R_mo_370694_R1.H2 := by
  unfold OMA.R_mo_370694_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-370694.R1.H2
-- END mo-370694.R1

-- ANC S mo-38547
section

/-!
# Efficient computation of a vertex-partition for graphs

Source: Roland Bacher, https://mathoverflow.net/questions/38547, September 2010.
Credit: @LDJAI

We interpret efficient as deterministic polynomial time in the length of
the adjacency-matrix encoding. The output is one bit per vertex. The bit
at vertex zero is fixed to false, resolving the irrelevant global sign.
-/

namespace OMA.S_mo_38547

/-- The complete row-major adjacency matrix; its square length specifies the order. -/
noncomputable def input {n : ℕ} (G : SimpleGraph (Fin (n+1))) : List Bool := by
  classical
  exact (List.ofFn (fun i : Fin (n+1) =>
    List.ofFn (fun j : Fin (n+1) => decide (G.Adj i j)))).flatten

/-- In a rooted spanning tree the sign at a vertex is negative exactly
when its distance from the root is odd. Multiplying all signs adds the
distances modulo two. Spanning trees are subgraphs on the full vertex set. -/
noncomputable def output {n : ℕ} (G : SimpleGraph (Fin (n+1))) : List Bool := by
  classical
  let trees := Finset.univ.filter (fun T : SimpleGraph (Fin (n+1)) => T ≤ G ∧ T.IsTree)
  exact List.ofFn (fun v : Fin (n+1) =>
    decide ((∑ T ∈ trees, T.dist 0 v) % 2 = 1))

/-- One uniform bitstring algorithm works for all connected inputs;
its running time is bounded by one polynomial in the input length. -/
theorem main :
    ∃ solve : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id solve) ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))), G.Connected → solve (input G) = output G := by
  sorry

end OMA.S_mo_38547


end

-- BEGIN mo-38547.R1
section

/-!
Bacher's rooted tree-color product is the diagonal-degree Cramer vector over
the binary field.  Step one is the combinatorial transfer-current identity.
Step two only asks a Turing machine to compute grounded binary Laplacian
determinants and cofactors.  The proof below converts the two expressions
for all symmetric matrices, including singular ones.
-/

open Matrix OMA.S_mo_38547

namespace OMA.R_mo_38547_R1

/-- Convert the rooted spanning-tree colorings into signed tree-path currents
by Cauchy–Binet on the reduced incidence matrix with one row replaced. -/
def H1 : Prop := by
  classical
  exact ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))), G.Connected →
    let L := (G.lapMatrix (ZMod 2)).submatrix Fin.succ Fin.succ
    output G = false :: List.ofFn (fun v => decide (L.cramer L.diag v = 1))

/-- Compute binary principal cofactors of a grounded Laplacian from
the adjacency encoding by polynomial-time Gaussian elimination. -/
def H2 : Prop := by
  classical
  exact ∃ solve : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id solve) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))),
      let L := (G.lapMatrix (ZMod 2)).submatrix Fin.succ Fin.succ
      solve (input G) = false :: List.ofFn (fun v => decide (L.det * L.adjugate v v = 1))

lemma add_self_two (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma square_two (a : ZMod 2) : a * a = a := by
  exact (by decide : ∀ x : ZMod 2, x * x = x) a

lemma symmetric_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ι → ZMod 2) (h : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ i ∈ s, f i i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ih]
    have hc : (∑ i ∈ s, f i a) = ∑ i ∈ s, f a i := Finset.sum_congr rfl fun i _ => h i a
    rw [hc]
    generalize (∑ i ∈ s, f a i) = u
    rw [show f a a + u + (u + ∑ i ∈ s, f i i) =
        f a a + (u + u) + ∑ i ∈ s, f i i by abel, add_self_two, add_zero]

lemma adjugate_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA : A.IsSymm) (v : ι) :
    (A.adjugate *ᵥ A.diag) v = A.det * A.adjugate v v := by
  let f := fun i j : ι => A.adjugate v i * A i j * A.adjugate v j
  have hs : ∀ i j, f i j = f j i := by
    intro i j
    dsimp [f]
    rw [hA.apply i j]
    ring
  have hdiag (i : ι) : f i i = A.adjugate v i * A i i := by
    dsimp [f]
    rw [show A.adjugate v i * A i i * A.adjugate v i =
      (A.adjugate v i * A.adjugate v i) * A i i by ring, square_two]
  have hm : (A.adjugate * A * A.adjugate) v v = A.det * A.adjugate v v := by
    rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
    rfl
  rw [← hm, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  change (∑ i, A.adjugate v i * A i i) =
    ∑ i, ∑ j, A.adjugate v i * A i j * A.adjugate j v
  calc
    _ = ∑ i, f i i := Finset.sum_congr rfl fun i _ => (hdiag i).symm
    _ = ∑ i, ∑ j, f i j := (symmetric_sum Finset.univ f hs).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      rw [hA.adjugate.apply v j]
end OMA.R_mo_38547_R1
end
-- STEP mo-38547.R1.H1
example : OMA.R_mo_38547_R1.H1 := by
  unfold OMA.R_mo_38547_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-38547.R1.H1
-- STEP mo-38547.R1.H2
example : OMA.R_mo_38547_R1.H2 := by
  unfold OMA.R_mo_38547_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-38547.R1.H2
-- END mo-38547.R1

-- ANC S mo-438166
section

/-!
# Finitistic dimension conjecture — why artin algebras?

Source: https://mathoverflow.net/questions/438166
Credit: @my-other-github-account

The question asks whether there is a ring `A`, finitely generated over a commutative Noetherian
ring `K` of finite Krull dimension, such that `A` has infinite finitistic dimension.

Conventions, following the setting of the finitistic dimension conjecture for Artin algebras that
the source quotes:
- `A` finitely generated over `K` is read as an Artin-algebra-style `K`-algebra which is finitely
  generated as a `K`-module (`Module.Finite K A`).
- finite Krull dimension is `ringKrullDim K < ⊤`.
- the finitistic dimension is the little finitistic dimension of left `A`-modules: the supremum of
  the projective dimensions of finitely generated `A`-modules of finite projective dimension.
  Infinite means this supremum is `⊤`.

The definition of `littleFinitisticDimension` is adapted from OpenAI, openai/math (Apache-2.0),
commit 3344da59991ed94f9ba711217b29c1d760badfa6, lean/ComparatorChallenges/LittleFinitistic.lean.
The question is stated as the existence of such a pair `K`, `A`.
-/

namespace OMA.S_mo_438166

noncomputable section

open CategoryTheory

universe u

/-- The little finitistic dimension of a ring `A`: the supremum of the projective dimensions of
the finitely generated left `A`-modules whose projective dimension is finite. -/
def littleFinitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} A) (_ : Module.Finite A M) (_ : projectiveDimension M < ⊤),
    projectiveDimension M

theorem main :
    ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A),
      IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧
        littleFinitisticDimension A = ⊤ := by
  sorry

end

end OMA.S_mo_438166


end

-- BEGIN mo-438166.R1
section

/- Square-zero base change and unbounded finite Tor amplitudes, following
OpenAI, openai/math at 3344da59 (Apache-2.0); MathOverflow question 438166
by Finitistic dimension (CC BY-SA). -/
namespace OMA.R_mo_438166_R1
open CategoryTheory CategoryTheory.Limits
noncomputable section

def H1 : Prop := ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (D : Type) (_ : Ring D)
    (e : A →+* D) (g : ℕ) (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) (_ : F.Additive),
    Module.Finite ℂ A ∧ Function.Surjective e ∧
    (∀ x y : A, e x = 0 → e y = 0 → x*y = 0) ∧
    (∀ V : ModuleCat.{0} D, HasProjectiveDimensionLE V g) ∧
    Nonempty (F ⊣ ModuleCat.restrictScalars e) ∧
    ∀ m : ℕ, ∃ N : ModuleCat.{0} A, Module.Finite A N ∧
      (∃ b : ℕ, ∀ n > b, IsZero ((F.leftDerived n).obj N)) ∧
      ∃ n ≥ m, ¬ IsZero ((F.leftDerived n).obj N)

def H2 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : Type) [Ring D]
    (e : A →+* D) (g : ℕ) (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) [F.Additive],
    Module.Finite ℂ A → Function.Surjective e →
    (∀ x y : A, e x = 0 → e y = 0 → x*y = 0) →
    (∀ V : ModuleCat.{0} D, HasProjectiveDimensionLE V g) →
    Nonempty (F ⊣ ModuleCat.restrictScalars e) →
    ∀ N : ModuleCat.{0} A, Module.Finite A N →
      (∃ b : ℕ, ∀ n > b, IsZero ((F.leftDerived n).obj N)) → projectiveDimension N < ⊤

def H3 : Prop := ∀ (A D : Type) [Ring A] [Ring D]
    (F : ModuleCat.{0} A ⥤ ModuleCat.{0} D) [F.Additive] (N : ModuleCat.{0} A) (n : ℕ),
    ¬ IsZero ((F.leftDerived n).obj N) → (n : WithBot ℕ∞) ≤ projectiveDimension N
end OMA.R_mo_438166_R1
end
-- STEP mo-438166.R1.H2
example : OMA.R_mo_438166_R1.H2 := by
  unfold OMA.R_mo_438166_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-438166.R1.H2
-- STEP mo-438166.R1.H3
example : OMA.R_mo_438166_R1.H3 := by
  unfold OMA.R_mo_438166_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-438166.R1.H3
-- END mo-438166.R1

-- ANC S mo-487119
section

/-! Source: https://mathoverflow.net/questions/487119 -/

namespace OMA.S_mo_487119

/-- The final second coordinate after simultaneous updates from 1 through n - 1. -/
def finalB (n : ℕ) : ℕ :=
  ((List.range (n - 1)).foldl
    (fun s j =>
      let i := j + 1
      (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + i),
       s.2 + Nat.gcd (s.1 + n - i) (s.2 + i - 1)))
    (n, 1)).2

theorem main :
    ∀ k : ℕ, k % 2 = 1 →
      ((k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime) ↔
        k ≠ 1 ∧ k ≠ 5 ∧ finalB k = k) := by
  sorry

end OMA.S_mo_487119


end

-- BEGIN mo-487119.R1
section

/-! Split the equivalence into its two directions.
H1 (prime triple gives finalB k = k) is a direct computation of the fold: with n = k = 2h + 1,
the state after j steps is (n + j, j + 1) for j <= h, and (2n + j - 1, j + 1) afterwards; the
gcds in the second coordinate are gcd(2n - 1, 2i - 1) and then gcd(3n - 2, 2i - 1), all equal
to 1 because 2n - 1 and 3n - 2 are prime, and the first-coordinate gcds are 1 except at
i = h + 1 where it is n. H2 is the converse, which contains the hard part (composite k).
Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2). -/
namespace OMA.R_mo_487119_R1
open OMA.S_mo_487119

def H1 : Prop := ∀ k : ℕ, k % 2 = 1 → k.Prime → (2 * k - 1).Prime → (3 * k - 2).Prime →
    finalB k = k

def H2 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k →
    k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime
end OMA.R_mo_487119_R1
end
-- STEP mo-487119.R1.H1
example : OMA.R_mo_487119_R1.H1 := by
  unfold OMA.R_mo_487119_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-487119.R1.H1
-- END mo-487119.R1

-- BEGIN mo-487119.R1.H2.R1
section

/-! Split the converse direction (H2 of mo-487119.R1) by whether k is prime.
H1: for prime k, finalB k = k forces 2k - 1 and 3k - 2 prime. This is a direct analysis of the
fold: the least prime factor r of 2k - 1 (resp. an odd multiple of the least prime factor of
3k - 2 in the window [k + 2, 2k - 3]) makes the second coordinate jump by more than 1.
H2: finalB k = k forces k prime. This is the remaining hard part.
Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2). -/
namespace OMA.R_mo_487119_R1_H2_R1
open OMA.S_mo_487119

def H1 : Prop := ∀ k : ℕ, k % 2 = 1 → k.Prime → finalB k = k →
    (2 * k - 1).Prime ∧ (3 * k - 2).Prime

def H2 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → finalB k = k → k.Prime
end OMA.R_mo_487119_R1_H2_R1
end
-- STEP mo-487119.R1.H2.R1.H1
example : OMA.R_mo_487119_R1_H2_R1.H1 := by
  unfold OMA.R_mo_487119_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-487119.R1.H2.R1.H1
-- END mo-487119.R1.H2.R1

-- ANC S mo-503999
section

/-!
# Is 1001 the only palindrome which is a product of three consecutive primes?

Source: https://mathoverflow.net/questions/503999 (CC BY-SA 4.0).

Question (the title): is `1001 = 7 · 11 · 13` the only decimal palindrome that is the product of
three consecutive primes? A search over all such products below the poser's bound found no other.
`main` states the expected yes. The primes are `Nat.nth Nat.Prime i` (`i = 0` gives `2`), and a
number is a decimal palindrome when its list of base-`10` digits equals its reverse.
-/

namespace OMA.S_mo_503999

/-- `n` is a palindrome in base `10`. -/
def IsPalindrome (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

theorem main : ∀ i : ℕ,
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001 := by
  sorry

end OMA.S_mo_503999


end

-- BEGIN mo-503999.R1
section

-- Reduction mo-503999.R1 of Is 1001 the only palindrome which is a product of three consecutive primes?
-- Credit: @futurum-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: a decimal palindrome with an even number of digits is divisible by 11, because
-- 10 = -1 (mod 11) and the alternating digit sum of an even-length palindrome cancels in pairs
-- (Mathlib's `Nat.eleven_dvd_of_palindrome`). So a palindromic product of three consecutive
-- primes either has 11 as a factor (H1: then the primes are among 5, 7, 11, 13, 17 and only
-- 7 * 11 * 13 = 1001 is a palindrome) or has an odd number of digits and is prime to 11 (H2,
-- the open core).

namespace OMA.R_mo_503999_R1

open OMA.S_mo_503999

/-- The product contains the factor 11: only `7 * 11 * 13 = 1001` is a palindrome. -/
def H1 : Prop := ∀ i : ℕ,
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
    11 ∣ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001

/-- The open core: an odd number of digits and no factor 11. -/
def H2 : Prop := ∀ i : ℕ,
    IsPalindrome (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2)) →
    Odd (Nat.digits 10
      (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2))).length →
    ¬ 11 ∣ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) →
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) * Nat.nth Nat.Prime (i + 2) = 1001
end OMA.R_mo_503999_R1
end
-- STEP mo-503999.R1.H1
example : OMA.R_mo_503999_R1.H1 := by
  unfold OMA.R_mo_503999_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mo-503999.R1.H1
-- END mo-503999.R1

-- ANC S mse-1416221
section

/-!
# Conjectured new primality test for Mersenne numbers

Source: https://math.stackexchange.com/questions/1416221/conjectured-new-primality-test-for-mersenne-numbers
Credit: @mgv27

Let $M_q = 2^q - 1$, $S_0 = 3^2 + 1/3^2$, and $S_{i+1} = S_i^2 - 2 \pmod{M_q}$.
Conjecture: $M_q$ is a prime iff $S_{q-1} \equiv S_0 \pmod{M_q}$ (and iff
$\prod_{i=0}^{q-2} S_i \equiv 1$, and iff $S_i \not\equiv S_0$ for $0 < i < q-1$).
The easy part (if $M_q$ is prime then $S_{q-1} \equiv S_0$) has been proven; a proof of the
converse is needed.

Formalization notes:
* `main` states the first (principal) equivalence for odd primes `q`:
  `M_q` prime `↔ S_{q-1} = S_0` in `ZMod M_q`. Only the direction `←` is open.
* The asker's context (Mersenne exponents, "universal seed works for all q prime") is prime
  `q`; `q = 2` is excluded since `9` is not invertible mod `M_2 = 3`. For odd `q`,
  `3 ∤ M_q`, so `1/9` is the genuine inverse in `ZMod M_q`.
* The secondary product and cycle-length conditions are not formalized (the asker remarks
  in comments that the product condition is not relevant).
* Sanity check: for odd primes `q < 37` the condition holds exactly for
  `q = 3, 5, 7, 13, 17, 19, 31`, the Mersenne prime exponents in that range.
-/

namespace OMA.S_mse_1416221

/-- The sequence `S_0 = 9 + 9⁻¹`, `S_{i+1} = S_i ^ 2 - 2` in `ZMod (2 ^ q - 1)`. -/
def S (q : ℕ) : ℕ → ZMod (mersenne q)
  | 0 => 9 + (9 : ZMod (mersenne q))⁻¹
  | i + 1 => S q i ^ 2 - 2

/-- Reix's conjectured test: for an odd prime `q`, `2^q - 1` is prime iff `S_{q-1} = S_0`. -/
theorem main : ∀ q : ℕ, q.Prime → 2 < q →
    ((mersenne q).Prime ↔ S q (q - 1) = S q 0) := by
  sorry

end OMA.S_mse_1416221


end

-- BEGIN mse-1416221.R1
section

/-!
# Reduction of Math.SE 1416221 (Reix's Mersenne test): the prime direction and the converse

`S q 0 = 9 + 9⁻¹` and `S q (i + 1) = S q i ^ 2 - 2` in `ZMod (2 ^ q - 1)`.

* `H1` (the classical direction, every odd prime exponent): if `M_q = 2 ^ q - 1` is prime then
  `S q (q - 1) = S q 0`. Writing `a = 9 ^ (2 ^ i)`, induction gives `S q i = a + a⁻¹`, and Fermat's
  little theorem for the base `3` gives `9 ^ (2 ^ (q - 1)) = 3 ^ (M_q + 1) = 9`.
* `H2` (the open converse): `S q (q - 1) = S q 0` forces `M_q` to be prime.

This separates the proved direction from the open one; it is not progress on the converse.
-/

namespace OMA.R_mse_1416221_R1

/-- If `2 ^ q - 1` is prime (with `q` an odd prime), the sequence returns to its seed. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q → (mersenne q).Prime →
    OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0

/-- The open converse: a return to the seed at step `q - 1` certifies that `2 ^ q - 1` is prime. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q →
    OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0 → (mersenne q).Prime
end OMA.R_mse_1416221_R1
end
-- STEP mse-1416221.R1.H1
example : OMA.R_mse_1416221_R1.H1 := by
  unfold OMA.R_mse_1416221_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1416221.R1.H1
-- END mse-1416221.R1

-- ANC S mse-1426354
section

/-!
# An explicit improvement of the Lagarias bound

The question asks for an intermediate upper bound between the divisor sum and
the Lagarias expression. We propose the latter up to 5040, then drop its
additive harmonic-number term. The integral expression in the question equals
the Lagarias expression by integration by parts.

Source: https://math.stackexchange.com/q/1426354 (user243301, CC BY-SA 3.0)
Formalization: @DomTheDeveloper
-/

namespace OMA.S_mse_1426354

noncomputable def tailTerm (n : ℕ) : ℝ :=
  Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

noncomputable def upperBound (n : ℕ) : ℝ :=
  if n ≤ 5040 then (harmonic n : ℝ) + tailTerm n else tailTerm n

theorem main : ∀ n : ℕ, 1 ≤ n →
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n ∧
    upperBound n ≤ (harmonic n : ℝ) + tailTerm n ∧
    (5040 < n → upperBound n < (harmonic n : ℝ) + tailTerm n) := by
  sorry

end OMA.S_mse_1426354


end

-- BEGIN mse-1426354.R1
section

namespace OMA.R_mse_1426354_R1

open OMA.S_mse_1426354

/-- Every nonabundant number beyond the cutoff satisfies the stronger bound. -/
def H1 : Prop := ∀ n : ℕ, 5040 < n → ArithmeticFunction.sigma 1 n ≤ 2 * n →
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ tailTerm n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (n ≤ 5040 ∨ 2 * n < ArithmeticFunction.sigma 1 n) →
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n
end OMA.R_mse_1426354_R1
end
-- STEP mse-1426354.R1.H1
example : OMA.R_mse_1426354_R1.H1 := by
  unfold OMA.R_mse_1426354_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1426354.R1.H1
-- END mse-1426354.R1

-- ANC S mse-1688329
section

/-!
# Existence of a cycle of length $2^k$?

Source: https://math.stackexchange.com/questions/1688329/existence-of-a-cycle-of-length-2k
Credit: @mgv27

Show that if each vertex of a graph has degree $\geq 3$, then it has a cycle whose length is
some power of $2$. (The asker could only show that there is an even cycle.)

Formalization notes:
* This is the Erdős–Gyárfás conjecture, which is open; `main` states the expected "yes".
* Graphs are finite simple graphs on a nonempty finite vertex type `V` with minimum degree
  at least `3` (written as `3 ≤ G.degree v` for every `v`).
* A cycle is a `SimpleGraph.Walk.IsCycle`; its length is the walk length. Every cycle has
  length `≥ 3`, so the power of two is automatically `2^k` with `k ≥ 2`.
* Nonemptiness of `V` is required, since otherwise the degree condition holds vacuously.
-/

namespace OMA.S_mse_1688329

/-- `G` has a cycle whose length is a power of two. -/
def HasPowerOfTwoCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u) (k : ℕ), p.IsCycle ∧ p.length = 2 ^ k

/-- Erdős–Gyárfás: every finite graph with minimum degree at least 3 has a cycle of length a
power of two. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → HasPowerOfTwoCycle G := by
  sorry

end OMA.S_mse_1688329


end

-- BEGIN mse-1688329.R1
section

-- Reduction mse-1688329.R1 of the Erdos-Gyarfas power-of-two cycle conjecture.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the classical dense case: under Dirac's condition 2 deg v >= n every graph with minimum
-- degree at least 3 has a 4-cycle (two non-adjacent vertices have at least two common neighbours
-- by inclusion-exclusion; a complete graph on at least 4 vertices has a 4-cycle outright).
-- H2 is the open rest: graphs with some vertex of degree below n / 2.

namespace OMA.R_mse_1688329_R1

open OMA.S_mse_1688329

/-- Dirac-dense graphs (`n ≤ 2 deg v` for every vertex) of minimum degree at least 3 contain a
cycle of length `4 = 2^2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∀ v, Fintype.card V ≤ 2 * G.degree v) → HasPowerOfTwoCycle G

/-- The open core: minimum degree at least 3 and some vertex of degree below `n / 2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → (∃ v, 2 * G.degree v < Fintype.card V) → HasPowerOfTwoCycle G
end OMA.R_mse_1688329_R1
end
-- STEP mse-1688329.R1.H1
example : OMA.R_mse_1688329_R1.H1 := by
  unfold OMA.R_mse_1688329_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1688329.R1.H1
-- END mse-1688329.R1

-- BEGIN mse-1688329.R1.H2.R1
section

/-! Count the non-backtracking two-edge walks out of a single vertex. More
than |V|-1 force two to land on the same vertex, producing a 4-cycle. -/
namespace OMA.R_mse_1688329_R1_H2_R1
open OMA.S_mse_1688329

def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
  Fintype.card V - 1 < ∑ u ∈ G.neighborFinset v, (G.degree u - 1) → HasPowerOfTwoCycle G

def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ v, 3 ≤ G.degree v) → (∃ v, 2 * G.degree v < Fintype.card V) →
  (∀ v, ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1) → HasPowerOfTwoCycle G
end OMA.R_mse_1688329_R1_H2_R1
end
-- STEP mse-1688329.R1.H2.R1.H1
example : OMA.R_mse_1688329_R1_H2_R1.H1 := by
  unfold OMA.R_mse_1688329_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-1688329.R1.H2.R1.H1
-- END mse-1688329.R1.H2.R1

-- ANC S mse-2161989
section

/-!
# Records of the fundamental Pell solution occur only at primes beyond 46

Source: https://math.stackexchange.com/questions/2161989

For a positive integer `n` that is not a perfect square, let `(a, b)` be the fundamental
solution of `x² - n y² = 1`, i.e. `f(n) = b` is the smallest positive integer such that
`n b² + 1` is a perfect square. Conjecture: if `s > 46` is a composite non-square number, there
is a prime `p < s` with `f(p) > f(s)`. Equivalently, apart from `10` and `46`, every record
value of `f` occurs at a prime (OEIS A033316). It has been checked for `s ≤ 10^6`.

Formalization notes:
* `f n` is the infimum of the positive `b` with `n b² + 1` a square; this set is nonempty for
  every non-square `n` (and primes are non-squares).
* For `s > 46`, "composite" is `¬ s.Prime`.
-/

namespace OMA.S_mse_2161989

/-- The least positive `b` such that `n b² + 1` is a perfect square. -/
noncomputable def f (n : ℕ) : ℕ := sInf {b : ℕ | 0 < b ∧ IsSquare (n * b ^ 2 + 1)}

/-- Every composite non-square `s > 46` has a prime `p < s` with `f p > f s`. -/
theorem main : ∀ s : ℕ, 46 < s → ¬ s.Prime → ¬ IsSquare s →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p := by
  sorry

end OMA.S_mse_2161989


end

-- BEGIN mse-2161989.R1
section

/-! A Pell solution at p with denominator divisible by t descends to p*t².
The fundamental denominator descends exactly when t divides it. The squared
fundamental unit gives a second slice: if its denominator 2ab is divisible
by t and t exceeds 2a, the descended denominator is smaller than b.
In either case the squarefree kernel p itself beats the proposed record. -/

namespace OMA.R_mse_2161989_R1
open OMA.S_mse_2161989

def H1 : Prop := ∀ p t : ℕ, p.Prime → 1 < t →
    (t ∣ f p ∨ ∃ a : ℕ, p * (f p) ^ 2 + 1 = a * a ∧ 2 * a < t ∧ t ∣ 2 * a * f p) →
    f (p * t ^ 2) < f p

def H2 : Prop := ∀ s : ℕ, 46 < s → ¬ s.Prime → ¬ IsSquare s →
    (∀ p t : ℕ, p.Prime → 1 < t → s = p * t ^ 2 →
      ¬ (t ∣ f p ∨ ∃ a : ℕ, p * (f p) ^ 2 + 1 = a * a ∧ 2 * a < t ∧ t ∣ 2 * a * f p)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p
end OMA.R_mse_2161989_R1
end
-- STEP mse-2161989.R1.H1
example : OMA.R_mse_2161989_R1.H1 := by
  unfold OMA.R_mse_2161989_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP mse-2161989.R1.H1
-- END mse-2161989.R1
