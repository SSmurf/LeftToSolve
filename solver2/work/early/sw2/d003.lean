import Mathlib
import FormalConjectures.Arxiv.«0912.2382».CurlingNumberConjecture
import FormalConjectures.Arxiv.«1601.03081».UniqueCrystalComponents
import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples
import FormalConjectures.Arxiv.«2107.00295».IndependentDomination
import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- BEGIN Arxiv.0912.2382.curling_number_conjecture.R1
section

/-!
Reduction Arxiv.0912.2382.curling_number_conjecture.R1: split by whether the curling number
ever appends a new value.

H1 is the structural case: if at some stage `m` the curling number `c = k (S m)` does not yet occur
in `S m`, then the next sequence `S (m + 1) = S m ++ [c]` has curling number 1. Indeed a
decomposition `S m ++ [c] = X Y^r` with `r ≥ 2` ends in a copy of `Y`, whose last entry is `c`,
and the copy of `Y` before it lies inside `S m`, so `c` would already occur. This covers, for
instance, every starting sequence of non-positive integers. A known observation of Chaffin and
Sloane, not progress on the conjecture.

H2 is the open remainder: starting sequences for which every appended curling number already
occurs in the current sequence.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1

open Arxiv.«0912.2382»

/-- The conjecture when some appended curling number is a new value. -/
def H1 : Prop :=
  ∀ S₀ : List ℤ, S₀ ≠ [] → (∃ m, ((k (S S₀ m) : ℕ) : ℤ) ∉ S S₀ m) → ∃ m, k (S S₀ m) = 1

/-- The open remainder: every appended curling number already occurs. -/
def H2 : Prop :=
  ∀ S₀ : List ℤ, S₀ ≠ [] → (∀ m, ((k (S S₀ m) : ℕ) : ℤ) ∈ S S₀ m) → ∃ m, k (S S₀ m) = 1
end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1
end
-- STEP Arxiv.0912.2382.curling_number_conjecture.R1.H1
example : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1.H1 := by
  unfold OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.0912.2382.curling_number_conjecture.R1.H1
-- END Arxiv.0912.2382.curling_number_conjecture.R1

-- ANC R Arxiv.1601.03081.crystals_components_unique.R1
section

/-!
# Crystal uniqueness from disjointness of distinct parameter families

The product and the parameter in Proposition 1 of arXiv:1601.03081
determine the unordered components. For distinct parameters, sort each
factorization and separate the coprime-small-factor case from the case
with a shared divisor. In the coprime case each smaller factor divides
the opposite larger factor. In the shared-divisor case cancellation
leaves two coprime quotients with that divisor retained in the crystal
equations.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1

open Arxiv.«1601.03081»

def H1 : Prop :=
  ∀ n a b c d : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c d →
    a ≤ b → c ≤ d → a.Coprime c →
    (a + b)^2 / ((a + 1) * (b + 1)) = (c + d)^2 / ((c + 1) * (d + 1))

def H2 : Prop :=
  ∀ n a b c d : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c d →
    a ≤ b → c ≤ d → ¬ a.Coprime c →
    (a + b)^2 / ((a + 1) * (b + 1)) = (c + d)^2 / ((c + 1) * (d + 1))

open Finset

theorem crystal_same_parameter {n a b c d w : ℕ}
    (hn₁ : n = a * b) (hn₂ : n = c * d)
    (h₁ : (a + b)^2 = w * ((a + 1) * (b + 1)))
    (h₂ : (c + d)^2 = w * ((c + 1) * (d + 1))) :
    ({a, b} : Finset ℕ) = {c, d} := by
  have hn₁' : (n : ℤ) = a * b := by exact_mod_cast hn₁
  have hn₂' : (n : ℤ) = c * d := by exact_mod_cast hn₂
  have h₁' : ((a : ℤ) + b)^2 = w * ((n : ℤ) + (a + b) + 1) := by
    have h : ((a : ℤ) + b)^2 = w * ((a + 1) * (b + 1)) := by exact_mod_cast h₁
    rw [hn₁']
    convert h using 1; ring
  have h₂' : ((c : ℤ) + d)^2 = w * ((n : ℤ) + (c + d) + 1) := by
    have h : ((c : ℤ) + d)^2 = w * ((c + 1) * (d + 1)) := by exact_mod_cast h₂
    rw [hn₂']
    convert h using 1; ring
  let x : ℤ := a + b
  let y : ℤ := c + d
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  change x^2 = w * ((n : ℤ) + x + 1) at h₁'
  change y^2 = w * ((n : ℤ) + y + 1) at h₂'
  have hz : (x - y) * ((x + y) * ((n : ℤ) + 1) + x * y) = 0 := by
    calc
      _ = x^2 * ((n : ℤ) + y + 1) - y^2 * ((n : ℤ) + x + 1) := by ring
      _ = 0 := by rw [h₁', h₂']; ring
  have hxy : x = y := by
    by_contra h
    have hs : 0 < x + y := by omega
    have hh : 0 < (x + y) * ((n : ℤ) + 1) + x * y := by positivity
    exact (mul_ne_zero (sub_ne_zero.mpr h) hh.ne') hz
  have hsum : (a : ℤ) + b = c + d := hxy
  have hprod : (a : ℤ) * b = c * d := hn₁'.symm.trans hn₂'
  have hroot : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    calc
      _ = (a : ℤ)^2 - a * (c + d) + c * d := by ring
      _ = 0 := by rw [← hsum, ← hprod]; ring
  rcases mul_eq_zero.mp hroot with h | h
  · have hac : a = c := by exact_mod_cast sub_eq_zero.mp h
    subst c
    have hbd : b = d := by omega
    simp [hbd]
  · have had : a = d := by exact_mod_cast sub_eq_zero.mp h
    subst d
    have hbc : b = c := by omega
    simp [hbc, Finset.pair_comm]


open Arxiv.«1601.03081»

theorem crystals_eq_of_same_parameter {n a b c d : ℕ}
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hw : (a + b)^2 / ((a + 1) * (b + 1)) =
      (c + d)^2 / ((c + 1) * (d + 1))) :
    ({a, b} : Finset ℕ) = {c, d} := by
  obtain ⟨_, _, _, hnab, hdab⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hab
  obtain ⟨_, _, _, hncd, hdcd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n c d).mp hcd
  refine crystal_same_parameter hnab hncd (Nat.div_mul_cancel hdab).symm ?_
  rw [hw, Nat.div_mul_cancel hdcd]


private theorem swap {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    IsCrystalWithComponents n b a := by
  obtain ⟨ho, ha, hb, hn, hd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp h
  apply (isCrystalWithComponents_iff_sum_sq_dvd n b a).mpr
  exact ⟨ho, hb, ha, by simpa only [mul_comm] using hn,
    by simpa only [mul_comm, add_comm] using hd⟩

private theorem ordered_unique (h₁ : H1) (h₂ : H2) {n a b c d : ℕ}
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hab' : a ≤ b) (hcd' : c ≤ d) : ({a, b} : Finset ℕ) = {c, d} := by
  apply crystals_eq_of_same_parameter hab hcd
  by_cases h : a.Coprime c
  · exact h₁ n a b c d hab hcd hab' hcd' h
  · exact h₂ n a b c d hab hcd hab' hcd' h
end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1
end

-- BEGIN Arxiv.1601.03081.crystals_components_unique.R1.H1.R1
section

/-!
# Coprime crystal pairs share a cross multiplier

If the smaller components a and c are coprime and their products agree,
the factorizations are (a, c*m) and (c, a*m). The multiplier is odd, the
case m = 1 is identical after sorting, and sorting bounds each smaller
component by m times the other. Separate the first remaining multiplier
m = 3 from the variable-multiplier problem. The former has only two free
component variables with a ratio between one third and three.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1

open Arxiv.«1601.03081»

def H1 : Prop :=
  ∀ a c : ℕ, a.Coprime c → a ≤ c * 3 → c ≤ a * 3 →
    IsCrystalWithComponents (a * (c * 3)) a (c * 3) →
    IsCrystalWithComponents (a * (c * 3)) c (a * 3) →
    (a + c * 3)^2 / ((a + 1) * (c * 3 + 1)) =
      (c + a * 3)^2 / ((c + 1) * (a * 3 + 1))

def H2 : Prop :=
  ∀ a c m : ℕ, 5 ≤ m → Odd m → a.Coprime c → a ≤ c * m → c ≤ a * m →
    IsCrystalWithComponents (a * (c * m)) a (c * m) →
    IsCrystalWithComponents (a * (c * m)) c (a * m) →
    (a + c * m)^2 / ((a + 1) * (c * m + 1)) =
      (c + a * m)^2 / ((c + 1) * (a * m + 1))
end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1
end
-- STEP Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H1
example : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1.H1 := by
  unfold OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.1601.03081.crystals_components_unique.R1.H1.R1.H1
-- END Arxiv.1601.03081.crystals_components_unique.R1.H1.R1

-- BEGIN Arxiv.1601.03081.crystals_components_unique.R2
section

/-! Separate crystal products whose successor has at most one distinct odd prime divisor.
The first class can be handled by the cofactor of the sum in the successor. -/

open Arxiv.«1601.03081»

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R2

def H1 : Prop :=
  ∀ n a b c d : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c d →
    (∃ p A B : ℕ, p.Prime ∧ Odd p ∧ n+1 = 2^A*p^B) →
    ({a, b} : Finset ℕ) = {c, d}

def H2 : Prop :=
  ∀ n a b c d : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c d →
    (∀ p A B : ℕ, p.Prime → Odd p → n+1 ≠ 2^A*p^B) →
    ({a, b} : Finset ℕ) = {c, d}
end OMA.R_Arxiv_1601_03081_crystals_components_unique_R2
end
-- STEP Arxiv.1601.03081.crystals_components_unique.R2.H1
example : OMA.R_Arxiv_1601_03081_crystals_components_unique_R2.H1 := by
  unfold OMA.R_Arxiv_1601_03081_crystals_components_unique_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.1601.03081.crystals_components_unique.R2.H1
-- END Arxiv.1601.03081.crystals_components_unique.R2

-- BEGIN Arxiv.1601.03081.crystals_components_unique.R3
section

/-! A crystal decomposes into the cubic family, the parabolic family, or an
exponentially growing row past its first nontrivial member. The two dominant
families have no nontrivial intersection: this is an integral-point computation
on 2432.a1. The sparse families contain the remaining open cases.

Source of the underlying recurrence: Abrate, Barbero, Cerruti and Murru,
*The biharmonic mean*, arXiv:1601.03081, §3. The separation by growth, the
elliptic-curve identification, and this reduction are our argument. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R3
open Arxiv.«1601.03081»

private theorem cubic_strict : StrictMono (fun d : ℕ => (2*d+7)*(2*d^2+12*d+17)) := by
  apply strictMono_nat_of_lt_succ
  intro d
  nlinarith

private theorem para_strict : StrictMono (fun j : ℕ =>
    (2*j^2+4*j+1)*(2*j^2+8*j+7)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  ring_nf
  omega

/-- Four types of sorted decompositions, from the crystal recurrence. -/
def H1 : Prop := ∀ n a b : ℕ, IsCrystalWithComponents n a b → a≤b →
    (a=5 ∧ b=7) ∨ (∃ d : ℕ, a=2*d+7 ∧ b=2*d^2+12*d+17) ∨
    (∃ j : ℕ, a=2*j^2+4*j+1 ∧ b=2*j^2+8*j+7) ∨
    ∃ q : ℕ, 5≤q ∧ 2*q<a ∧ (a+b)^2=q*((a+1)*(b+1))

/-- The exhaustive integral x-coordinate list for LMFDB curve 2432.a1
(Cremona 2432d1), using its minimal equation. Magma and SageMath independently
computed this data; the enumeration itself is an explicit formal hypothesis. -/
def H2 : Prop := ∀ X Y : ℤ, Y^2=X^3-X^2-9*X+25 →
    X ∈ ({-3,0,1,3,7,13,16,81,1197} : Finset ℤ)

/-- Uniqueness when one of the decompositions lies on a sparse row:
its quotient is at least five and it lies past the cubic member. -/
def H3 : Prop := ∀ n a b c e q : ℕ, IsCrystalWithComponents n a b → a≤b →
    IsCrystalWithComponents n c e → c≤e → 5≤q → 2*q<a →
    (a+b)^2=q*((a+1)*(b+1)) → a=c

/-- The cubic/parabolic intersection consists only of the identical pair (7,17). -/
theorem cross (list : H2) (d j : ℕ)
    (eq : (2*d+7)*(2*d^2+12*d+17)=(2*j^2+4*j+1)*(2*j^2+8*j+7)) :
    d=0 ∧ j=1 := by
  have eqZ : (2*(d:ℤ)+7)*(2*d^2+12*d+17)=
      (2*(j:ℤ)^2+4*j+1)*(2*j^2+8*j+7) := by exact_mod_cast eq
  have hit := list (4*(d:ℤ)+13) (4*(2*(j:ℤ)^2+6*j+3)) (by nlinarith only [eqZ])
  simp only [Finset.mem_insert,Finset.mem_singleton] at hit
  have choices : d=0 ∨ d=17 ∨ d=296 := by omega
  rcases choices with rfl|rfl|rfl
  · exact ⟨rfl,para_strict.injective (a₁:=j) (a₂:=1) (by simpa using eq.symm)⟩
  · by_cases h : j≤8
    · have b := para_strict.monotone h
      norm_num at eq b
      omega
    · have b := para_strict.monotone (show 9≤j by omega)
      norm_num at eq b
      omega
  · by_cases h : j≤70
    · have b := para_strict.monotone h
      norm_num at eq b
      omega
    · have b := para_strict.monotone (show 71≤j by omega)
      norm_num at eq b
      omega

private theorem thirtyfive {a b : ℕ} (h : IsCrystalWithComponents 35 a b) (ord : a≤b) : a=5 := by
  obtain ⟨_,ha,_,prod,_⟩ := h
  have sq : a*a≤35 := by rw [prod]; exact Nat.mul_le_mul_left _ ord
  have bound : a≤5 := by nlinarith
  interval_cases a <;> omega

private theorem ordered (cls : H1) (list : H2) (sp : H3) {n a b c e : ℕ}
    (hab : IsCrystalWithComponents n a b) (ab : a≤b)
    (hce : IsCrystalWithComponents n c e) (ce : c≤e) : a=c := by
  have prod : a*b=c*e := hab.2.2.2.1.symm.trans hce.2.2.2.1
  by_cases small : n=35
  · subst n
    exact (thirtyfive hab ab).trans (thirtyfive hce ce).symm
  have notSmall : ∀ u v, IsCrystalWithComponents n u v → ¬(u=5 ∧ v=7) := by
    rintro u v h ⟨rfl,rfl⟩
    exact small h.2.2.2.1
  rcases (cls n a b hab ab).resolve_left (notSmall a b hab) with
    ⟨d,ha,hb⟩ | ⟨j,ha,hb⟩ | ⟨q,hq,lo,eq⟩
  · rcases (cls n c e hce ce).resolve_left (notSmall c e hce) with
      ⟨D,hc,he⟩ | ⟨J,hc,he⟩ | ⟨q,hq,lo,eq⟩
    · rw [ha,hb,hc,he] at prod
      rw [ha,hc,cubic_strict.injective prod]
    · rw [ha,hb,hc,he] at prod
      obtain ⟨rfl,rfl⟩ := cross list d J prod
      omega
    · exact (sp n c e a b q hce ce hab ab hq lo eq).symm
  · rcases (cls n c e hce ce).resolve_left (notSmall c e hce) with
      ⟨D,hc,he⟩ | ⟨J,hc,he⟩ | ⟨q,hq,lo,eq⟩
    · rw [ha,hb,hc,he] at prod
      obtain ⟨rfl,rfl⟩ := cross list D j prod.symm
      omega
    · rw [ha,hb,hc,he] at prod
      rw [ha,hc,para_strict.injective prod]
    · exact (sp n c e a b q hce ce hab ab hq lo eq).symm
  · exact sp n a b c e q hab ab hce ce hq lo eq

private theorem sort_pair {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    ∃ u v, IsCrystalWithComponents n u v ∧ u≤v ∧ ({a,b}:Finset ℕ)={u,v} := by
  rcases le_total a b with ab|ba
  · exact ⟨a,b,h,ab,rfl⟩
  refine ⟨b,a,?_,ba,Finset.pair_comm ..⟩
  obtain ⟨hn,ha,hb,prod,dvd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  exact (isCrystalWithComponents_iff_sum_sq_dvd ..).mpr
    ⟨hn,hb,ha,by simpa only [Nat.mul_comm] using prod,by simpa only [Nat.add_comm,Nat.mul_comm] using dvd⟩
end OMA.R_Arxiv_1601_03081_crystals_components_unique_R3
end
-- STEP Arxiv.1601.03081.crystals_components_unique.R3.H1
example : OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H1 := by
  unfold OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.1601.03081.crystals_components_unique.R3.H1
-- END Arxiv.1601.03081.crystals_components_unique.R3

-- BEGIN Arxiv.1609.08688.maximalLength_le_isBigO.R1
section

/-! Separate the tripartite graph bound from the encoding of two-increasing sequences. -/

open Arxiv.«1609.08688» SimpleGraph.TripartiteFromTriangles Filter

namespace OMA.R_Arxiv_1609_08688_maximalLength_le_isBigO_R1

/-- The quantitative Ruzsa–Szemerédi bound for tripartite graphs in which each edge lies in a unique triangle. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ t : Finset (Fin n × Fin n × Fin n), ExplicitDisjoint t → NoAccidental t →
      (t.card : ℝ) ≤ (n : ℝ)^2 / Real.exp (c * (Real.iteratedLog n : ℝ))

/-- A longest two-increasing sequence gives the same number of edge-disjoint triangles and no additional triangles. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ t : Finset (Fin n × Fin n × Fin n),
    t.card = maximalLength n ∧ ExplicitDisjoint t ∧ NoAccidental t
end OMA.R_Arxiv_1609_08688_maximalLength_le_isBigO_R1
end
-- STEP Arxiv.1609.08688.maximalLength_le_isBigO.R1.H1
example : OMA.R_Arxiv_1609_08688_maximalLength_le_isBigO_R1.H1 := by
  unfold OMA.R_Arxiv_1609_08688_maximalLength_le_isBigO_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.1609.08688.maximalLength_le_isBigO.R1.H1
-- STEP Arxiv.1609.08688.maximalLength_le_isBigO.R1.H2
example : OMA.R_Arxiv_1609_08688_maximalLength_le_isBigO_R1.H2 := by
  unfold OMA.R_Arxiv_1609_08688_maximalLength_le_isBigO_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.1609.08688.maximalLength_le_isBigO.R1.H2
-- END Arxiv.1609.08688.maximalLength_le_isBigO.R1

-- BEGIN Arxiv.2107.00295.independentDominationOdd.R1
section

/-!
The proof of Corollary 1.3 in [Cho, Kim, Kim and Oum](https://arxiv.org/abs/2202.09594)
separates the subcubic bound from the argument for larger degree bounds.
The connected-component step is stated for arbitrary fixed coefficients.
-/

namespace OMA.R_Arxiv_2107_00295_independentDominationOdd_R1

/-- The independent domination bound for isolate-free subcubic graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < G.minDegree → G.maxDegree ≤ 3 →
    2 * G.indepDominationNumber ≤ Fintype.card V

/-- The connected case of Corollary 1.3 for an odd degree bound of at least five. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), 5 ≤ D → Odd D → 0 < G.minDegree → G.maxDegree ≤ D → G.Connected →
    let m := (D + 2)^2 / 4
    m * G.indepDominationNumber ≤ (m - D) * Fintype.card V

/-- A uniform linear bound for connected graphs extends to their disjoint unions. -/
def H3 : Prop :=
  ∀ (D A B : ℕ),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < G.minDegree → G.maxDegree ≤ D → G.Connected →
      A * G.indepDominationNumber ≤ B * Fintype.card V) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < G.minDegree → G.maxDegree ≤ D →
      A * G.indepDominationNumber ≤ B * Fintype.card V

lemma map_indep_dominating_set {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) {n : ℕ} {s : Finset V} (hs : G.IsNIndepDominatingSet n s) :
    K.IsNIndepDominatingSet n (s.map e.toEquiv.toEmbedding) := by
  have hmem {x : W} : x ∈ s.map e.toEquiv.toEmbedding ↔ e.symm x ∈ s := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  refine ⟨?_, ?_, (Finset.card_map _).trans hs.card_eq⟩
  · intro x hx y hy hne hadj
    exact hs.isIndep (hmem.mp hx) (hmem.mp hy) (fun h ↦ hne (e.symm.injective h))
      (e.symm.map_rel_iff.mpr hadj)
  · intro x
    rcases hs.isDominating (e.symm x) with hx | ⟨y, hy, hxy⟩
    · exact Or.inl (hmem.mpr hx)
    · refine Or.inr ⟨e y, hmem.mpr (by simpa using hy), e.symm.map_rel_iff.mp ?_⟩
      simpa using hxy

lemma indep_domination_number_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) : G.indepDominationNumber = K.indepDominationNumber := by
  unfold SimpleGraph.indepDominationNumber
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, map_indep_dominating_set e hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, map_indep_dominating_set e.symm hs⟩

lemma combine_bounds (subcubic : H1) (connected : H2) (components : H3)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    (G.maxDegree + 1) * (G.maxDegree + 3) * G.indepDominationNumber ≤
      (G.maxDegree^2 + 3) * Fintype.card V := by
  let D := G.maxDegree
  let m := (D + 2)^2 / 4
  change (D + 1) * (D + 3) * G.indepDominationNumber ≤ (D^2 + 3) * Fintype.card V
  by_cases hsmall : D ≤ 3
  · have hbound := subcubic V G hIso hsmall
    obtain ⟨k, hk⟩ := hOdd
    change D = 2 * k + 1 at hk
    have hc : D = 1 ∨ D = 3 := by omega
    rcases hc with hc | hc <;> rw [hc] <;> norm_num <;> omega
  · have hlarge : 5 ≤ D := by
      obtain ⟨k, hk⟩ := hOdd
      change D = 2 * k + 1 at hk
      omega
    have hconnected (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
        [DecidableRel K.Adj] (hpos : 0 < K.minDegree) (hmax : K.maxDegree ≤ D)
        (hconn : K.Connected) :
        m * K.indepDominationNumber ≤ (m - D) * Fintype.card W :=
      connected W K D hlarge hOdd hpos hmax hconn
    have hbound := components D m (m - D) hconnected V G hIso le_rfl
    obtain ⟨k, hk⟩ := hOdd
    change D = 2 * k + 1 at hk
    have hsq : (D + 2)^2 = 4 * ((k + 1) * (k + 2)) + 1 := by rw [hk]; ring
    have hm : m = (k + 1) * (k + 2) := by
      change (D + 2)^2 / 4 = _
      omega
    have hDm : D ≤ m := by rw [hm, hk]; nlinarith
    have hleft : (D + 1) * (D + 3) = 4 * m := by rw [hm, hk]; ring
    have hright_add : D^2 + 3 + 4 * D = 4 * m := by rw [hm, hk]; ring
    have hright : D^2 + 3 = 4 * (m - D) := by omega
    rw [hleft, hright, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left 4 hbound
end OMA.R_Arxiv_2107_00295_independentDominationOdd_R1
end
-- STEP Arxiv.2107.00295.independentDominationOdd.R1.H1
example : OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H1 := by
  unfold OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2107.00295.independentDominationOdd.R1.H1
-- STEP Arxiv.2107.00295.independentDominationOdd.R1.H2
example : OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H2 := by
  unfold OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2107.00295.independentDominationOdd.R1.H2
-- STEP Arxiv.2107.00295.independentDominationOdd.R1.H3
example : OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H3 := by
  unfold OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2107.00295.independentDominationOdd.R1.H3
-- END Arxiv.2107.00295.independentDominationOdd.R1

-- ANC R Arxiv.2501.03234.conjecture_1_1.R1
section

/-! Reduction of Conjecture 1.1 of arXiv 2501.03234.

For an odd prime p we prove (below, fully) the exact identity

  S(p) = T(p) := -2 * sum over 1 <= m < a < p of (-1)^m * floor((m*p - 1)/a).

Route: the floor shift (h+p)j/p = hj/p + j, the reflection h -> p - h (which uses that p
does not divide h*j), and an interval count of j in [1, p) between consecutive multiples
of p/a.  Writing floor((m p - 1)/a) = (m p - 1 - r)/a gives T(p) = M(p) + E(p) with main term
M(p) = p * (sum of 1/a over odd a < p), roughly (p/2) log p, and an error E(p) made of residues
(m p - 1) mod a.  Positivity is then split into a finite range (H1) and the
quantitative bound 2 T(p) >= M(p) for large p (H2), i.e. the error is at most half of the
main term.  Exact computation: T(p) > 0 for every odd prime p < 100000, and 2 T(p) >= M(p)
for every prime 180 <= p < 150000 (worst ratio E/M = -0.4377 at p = 233).
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R1

/-- Finite range: T(p) > 0 for every odd prime p below 100000 (checked by exact computation). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p < 100000 →
    0 < -2 * ∑ a ∈ Ico 1 p, ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ)

/-- Large primes: T(p) is at least half of the main term p * (sum of 1/a over odd a < p). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a ≤
      2 * (((-2 * ∑ a ∈ Ico 1 p, ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ)) : ℤ) : ℚ)


lemma floor_eq (h j k : ℕ) : ⌊((h * j : ℚ)) / k⌋₊ = h * j / k := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

lemma refl_aux (p h j : ℕ) (hp : p.Prime) (h0 : 0 < h) (hh : h < p) (j0 : 0 < j) (hj : j < p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · exact absurd (Nat.le_of_dvd h0 hd) (by omega)
    · exact absurd (Nat.le_of_dvd j0 hd) (by omega)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun h' => hnd (Nat.dvd_of_mod_eq_zero h'))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by rw [← add_mul, Nat.sub_add_cancel hh.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  set r1 := h * j % p
  set r2 := (p - h) * j % p
  have key : p * (q1 + q2) + (r1 + r2) = p * j := by rw [← hsum, ← e1, ← e2]; ring
  have hlt : q1 + q2 < j := by
    by_contra hc; rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc; rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

lemma S_eq (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  have hr : ∀ g : ℕ → ℤ, ∑ h ∈ Ico 1 p, g h = ∑ h ∈ Ico 1 p, g (p - h) := by
    intro g
    rw [Finset.sum_Ico_reflect g 1 (by omega)]
    congr 1
    ext x; simp only [mem_Ico]; omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_Ico] at hh hj
  rw [floor_eq]
  have := refl_aux p h j hp (by omega) (by omega) (by omega) (by omega)
  have e : j + 1 + (p - h) * j / p = h * j / p + 2 * ((p - h) * j / p + 1) := by omega
  rw [e, pow_add, pow_mul]
  simp


lemma neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

lemma card_filter_eq (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) = ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]; omega
      omega
    · rintro ⟨h1, h2⟩
      have : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at this
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

lemma inner_eq (p a : ℕ) (hp : 0 < p) (ha : 0 < a) (_hap : a < p) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) * (-1) ^ (a - 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]; exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a, ∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) =
      (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_eq p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring


lemma alt_sum_zero (n : ℕ) : ∑ a ∈ Ico 1 (2 * n + 1), (-1 : ℤ) ^ (a - 1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih]
    rw [show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega, show 2 * n + 1 - 1 = 2 * n by omega,
      pow_succ, pow_mul]
    simp

/-- The conjectured sum equals an explicit floor sum. -/
lemma S_eq_T (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    Arxiv.«2501.03234».S p = -2 * ∑ a ∈ Ico 1 p, ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  rw [S_eq p hp]
  rw [Finset.sum_congr rfl (fun a ha => inner_eq p a hp.pos (by simp only [mem_Ico] at ha; omega)
    (by simp only [mem_Ico] at ha; omega))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  obtain ⟨n, rfl⟩ := hodd
  rw [alt_sum_zero]
  ring
end OMA.R_Arxiv_2501_03234_conjecture_1_1_R1
end

-- BEGIN Arxiv.2501.03234.conjecture_1_1.R1.H1.R1
section

/-!
Index the nonzero residues by powers of a generator. Their parity bits
form a cyclic word w. The theta sum is four times the number of ordered
pairs of ones whose cyclic sum is another one, minus twice the square of
the number of ones. This replaces a triangular array of floor divisions
with a cyclic convolution.

Packing the word in base B and multiplying by its reversal converts the
convolution into two digits of a single product. Each coefficient counts
at most n² pairs, so B = 2^34 prevents carries throughout this range.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H1_R1

open Finset

/-- Carry-free extraction of the cyclic triple correlation of a binary word. -/
def H1 : Prop := ∀ (n B : ℕ) (w : ℕ → ℕ), 0<n → n^2<B → (∀ i<n, w i≤1) →
  let A := ∑ i ∈ range n, w i * B^i
  let R := ∑ i ∈ range n, w i * B^(n-1-i)
  let P := A^2 * R
  (∑ i ∈ range n, ∑ j ∈ range n, w i*w j*w ((i+j)%n)) =
    (P/B^(n-1))%B + (P/B^(2*n-1))%B

/-- The finite test uses only parities of successive powers and a product of
packed integers. The generator can be chosen separately for each prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2<p → p<100000 →
  ∃ (g : (ZMod p)ˣ) (B : ℕ), orderOf g=p-1 ∧ (p-1)^2<B ∧
    let n := p-1
    let w (i : ℕ) := ((↑(g^i) : ZMod p).val)%2
    let A := ∑ i ∈ range n, w i * B^i
    let R := ∑ i ∈ range n, w i * B^(n-1-i)
    let P := A^2 * R
    (∑ i ∈ range n, w i)^2 < 2*((P/B^(n-1))%B + (P/B^(2*n-1))%B)

section Proof

private theorem reindex {α β γ : Type} [DecidableEq β] [AddCommMonoid γ]
    (S : Finset α) (T : Finset β) (v : α → β) (hc : S.card = T.card)
    (hm : ∀ x ∈ S, v x ∈ T) (hi : Set.InjOn v (S:Set α)) (F : β → γ) :
    (∑ y ∈ T,F y) = ∑ x ∈ S,F (v x) := by
  have h : S.image v = T := eq_of_subset_of_card_le (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hm x hx)
    (by rw [card_image_of_injOn hi,hc])
  rw [← h,sum_image hi]

private theorem baseline (p a : ℕ) (hp : p.Prime) (hodd : Odd p) (ha : a ∈ Ico 1 p) :
    (∑ j ∈ Ico 1 p, (-1:ℤ)^((a*j)%p)) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have ha0 : (a:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact (Nat.not_le_of_lt (mem_Ico.mp ha).2) (Nat.le_of_dvd (mem_Ico.mp ha).1 h)
  have hm (j : ℕ) (hj : j ∈ Ico 1 p) : (a*j)%p ∈ Ico 1 p := by
    refine mem_Ico.mpr ⟨?_,Nat.mod_lt _ hp.pos⟩
    apply Nat.pos_of_ne_zero
    intro hz
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with h | h
    · exact ha0 ((ZMod.natCast_eq_zero_iff a p).mpr h)
    · exact (Nat.not_le_of_lt (mem_Ico.mp hj).2) (Nat.le_of_dvd (mem_Ico.mp hj).1 h)
  have hi : Set.InjOn (fun j => (a*j)%p) (Ico 1 p : Finset ℕ) := by
    intro i hi j hj he
    have hm' : (a:ZMod p)*(i:ZMod p) = (a:ZMod p)*(j:ZMod p) := by
      apply (ZMod.val_injective p)
      rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.val_natCast,ZMod.val_natCast]
      exact he
    have he' := congrArg ZMod.val (mul_left_cancel₀ ha0 hm')
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_Ico.mp hi).2,
      Nat.mod_eq_of_lt (mem_Ico.mp hj).2] using he'
  rw [← reindex (Ico 1 p) (Ico 1 p) _ rfl hm hi (fun i => (-1:ℤ)^i)]
  obtain ⟨n,hn⟩ := hodd
  have he := OMA.R_Arxiv_2501_03234_conjecture_1_1_R1.alt_sum_zero n
  have hs : p=2*n+1 := by omega
  rw [← hs] at he
  have hneg : (∑ a ∈ Ico 1 p,(-1:ℤ)^a) = -(∑ a ∈ Ico 1 p,(-1:ℤ)^(a-1)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    conv_lhs => rw [← Nat.sub_add_cancel (mem_Ico.mp ha).1,pow_succ]
    ring
  omega

private theorem sign_formula (a j p : ℕ) (hp : Odd p) :
    (-1:ℤ)^(a*j/p) = (-1:ℤ)^((a*j)%p) +
      4*((a%2)*(j%2)*(((a*j)%p)%2):ℕ) - 2*((a%2)*(j%2):ℕ) := by
  have h := congrArg (· % 2) (Nat.div_add_mod (a*j) p)
  have hmod : p % 2 = 1 := Nat.odd_iff.mp hp
  simp only [Nat.add_mod, Nat.mul_mod, hmod, one_mul, Nat.mod_mod] at h
  rw [neg_one_pow_eq_pow_mod_two (a*j/p),neg_one_pow_eq_pow_mod_two ((a*j)%p)]
  have split (v : ℕ) : v%2=0 ∨ v%2=1 := by omega
  rcases split a with ha|ha <;> rcases split j with hj|hj <;>
    rcases split (a*j/p) with hk|hk <;> rcases split ((a*j)%p) with hr|hr <;>
    first | (exfalso; norm_num [ha,hj,hk,hr] at h; done) | norm_num [ha,hj,hk,hr]
end Proof
end OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H1_R1
end
-- STEP Arxiv.2501.03234.conjecture_1_1.R1.H1.R1.H1
example : OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H1_R1.H1 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_1_1.R1.H1.R1.H1
-- STEP Arxiv.2501.03234.conjecture_1_1.R1.H1.R1.H2
example : OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H1_R1.H2 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_1_1.R1.H1.R1.H2
-- END Arxiv.2501.03234.conjecture_1_1.R1.H1.R1

-- BEGIN Arxiv.2501.03234.conjecture_1_1.R1.H2.R1
section

/-!
We use the floor-row identity and reflection formula of the parent reduction.
Even rows cancel. For an odd row a = 2k+1, each of the k differences of
adjacent floors costs at most p/a+1, so the signed row is at least p/a-a.
The total cost of the first L odd rows is at most 1+3+...+(2L-1) = L².
The remaining arithmetic question is a lower bound on the long-row tail.
-/
open Finset
namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R1

/-- Square-block estimate for the odd harmonic sum. -/
def H1 : Prop := ∀ n L : ℕ, L ≤ n → n ≤ L^2 →
    ∑ k ∈ range n, (1 : ℚ)/(2*k+1) ≤ 2*∑ k ∈ range L, (1 : ℚ)/(2*k+1)

/-- Large odd rows cover the worst possible total rounding loss on the short ones. -/
def H2 : Prop := ∀ n : ℕ, (2*n+1).Prime → 100000 ≤ 2*n+1 →
    ((Nat.sqrt n + 1 : ℕ) : ℤ)^2 ≤ ∑ k ∈ Ico (Nat.sqrt n + 1) n,
      ∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+1)*j/(2*n+1))

lemma row_even (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (he : Even a) : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = 0 := by
  have aux (j : ℕ) (hj : j ∈ Ico 1 p) :
      (-1 : ℤ)^(a*(p-j)/p) = -((-1 : ℤ)^(a*j/p)) := by
    rcases mem_Ico.mp hj with ⟨hj1,hjp⟩
    have h := refl_aux p j a hp hj1 hjp ha hap
    rw [mul_comm (p-j) a, mul_comm j a] at h
    obtain ⟨b,hb⟩ := he
    have hpow : (-1 : ℤ)^(a*(p-j)/p) * (-1 : ℤ)^(a*j/p) = -1 := by
      rw [← pow_add, show a*(p-j)/p+a*j/p=2*(b-1)+1 by omega, pow_succ, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℤ (a*j/p) with hh | hh <;> simp [hh] at hpow ⊢ <;> omega
  have href : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*(p-j)/p) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ)^(a*j/p)) 1 (by omega)]
    congr 1
    ext j
    simp only [mem_Ico]
    omega
  have hneg := Finset.sum_congr (s₁:=Ico 1 p) (s₂:=Ico 1 p) rfl aux
  rw [Finset.sum_neg_distrib] at hneg
  change _ = -(∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) at hneg
  omega

lemma floor_gap (p a t : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (((((t+2)*p-1)/a : ℕ) : ℚ) - ((((t+1)*p-1)/a : ℕ) : ℚ)) ≤ (p : ℚ)/a+1 := by
  let x := (t+1)*p-1
  have hnext : (t+2)*p-1=x+p := by
    dsimp [x]
    have h : (t+2)*p=(t+1)*p+p := by ring
    have hh : 0 < (t+1)*p := by positivity
    omega
  rw [hnext]
  have hfirst : a*((x+p)/a) ≤ x+p := by simpa [Nat.mul_comm] using Nat.div_mul_le_self (x+p) a
  have hlast : x < a*(x/a)+a := by
    have h := Nat.div_add_mod x a
    have h' := Nat.mod_lt x ha
    omega
  have hF : (a:ℚ)*(((x+p)/a : ℕ):ℚ) ≤ (x:ℚ)+p := by exact_mod_cast hfirst
  have hL : (x:ℚ) < (a:ℚ)*((x/a : ℕ):ℚ)+a := by exact_mod_cast hlast
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  rw [div_add_one (by positivity : (a:ℚ) ≠ 0), le_div_iff₀ ha']
  nlinarith

lemma pair_bound (p a k : ℕ) (hp : 0<p) (ha : 0<a) :
    ((∑ m ∈ Ico 1 (2*k+1), (-1:ℤ)^m * ((m*p-1)/a : ℕ) : ℤ) : ℚ)
      ≤ (k:ℚ)*((p:ℚ)/a+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
    rw [show 2*k+1+1=2*(k+1) by omega,
      show (-1:ℤ)^(2*k+1) = -1 by rw [pow_succ,pow_mul]; norm_num,
      show (-1:ℤ)^(2*(k+1)) = 1 by rw [pow_mul]; norm_num]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, neg_one_mul, one_mul, Nat.cast_succ]
    have h := floor_gap p a (2*k) hp ha
    rw [show 2*k+2=2*(k+1) by omega] at h
    linarith only [ih,h]

lemma row_lower (p k : ℕ) (hp : 0<p) (ha : 2*k+1 < p) :
    (p:ℚ)/(2*k+1) - (2*k+1) ≤ ((∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*k+1)*j/p) : ℤ) : ℚ) := by
  have h := inner_eq p (2*k+1) hp (by omega) ha
  change (∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*k+1)*j/p)) = _ at h
  rw [show 2*k+1-1=2*k by omega, pow_mul] at h
  norm_num at h
  rw [h]
  push_cast
  have hb := pair_bound p (2*k+1) k hp (by omega)
  push_cast at hb
  have hdiv : ((p:ℚ)/(2*k+1))*(2*k+1)=p := div_mul_cancel₀ _ (by positivity)
  nlinarith

lemma split_rows {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ a ∈ Ico 1 (2*n+1), f a =
      (∑ k ∈ range n, f (2*k+1)) + ∑ k ∈ range n, f (2*k+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, sum_range_succ, sum_range_succ]
    ac_rfl

lemma odd_squares (L : ℕ) : ∑ k ∈ range L, ((2:ℚ)*k+1) = (L:ℚ)^2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih]; push_cast; ring
end OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1
end
-- STEP Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H1
example : OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1.H1 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H1
-- END Arxiv.2501.03234.conjecture_1_1.R1.H2.R1

-- BEGIN Arxiv.2501.03234.conjecture_4_1.R1
section

-- Reduction Arxiv.2501.03234.conjecture_4_1.R1 of Conjecture 4.1
-- Credit: @rickmanelius
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `S(p) > p` for primes `p > 5`

The target says `p < S p` for every prime `p > 5`.

Let `M(p) = p * (sum of 1 / a over odd a < p)`. The merged reduction
`Arxiv.2501.03234.conjecture_1_1.R1` isolates, as its hypothesis `H2`, the deep lower bound
`M(p) ≤ 2 S(p)` for every prime `p ≥ 100000` (there `S(p)` is written as an explicit floor sum).
The merged reduction `Arxiv.2501.03234.conjecture_4_3.R1` uses the same main term.

This file proves, with no hypothesis, that the odd harmonic sum `1 + 1/3 + ... + 1/23` already
exceeds `2`, so `M(p) > 2 p` for every odd `p ≥ 25`. Hence the target holds for every prime
`p ≥ 100000` with `M(p) ≤ 2 S(p)`.

What is left:

* `H1` (finite computation): the target for the primes `5 < p < 100000`;
* `H2`: the target for the primes `p ≥ 100000` with `2 S(p) < M(p)`. This is a special case of
  the target, and it holds vacuously under `H2` of `Arxiv.2501.03234.conjecture_1_1.R1`.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_1_R1

/-- Finite range: `p < S p` for every prime `5 < p < 100000`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p < 100000 → (p : ℤ) < Arxiv.«2501.03234».S p

/-- The target for the primes `p ≥ 100000` where `2 S(p)` is below the main term
`p * (sum of 1 / a over odd a < p)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    2 * ((Arxiv.«2501.03234».S p : ℤ) : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
      (p : ℤ) < Arxiv.«2501.03234».S p

/-- The odd numbers in `[1, 2 n]` are the `2 k + 1` with `k < n`. -/
lemma odd_filter_eq (n : ℕ) :
    (Ico 1 (2 * n + 1)).filter Odd = (range n).image (fun k => 2 * k + 1) := by
  ext a
  simp only [mem_filter, mem_Ico, mem_image, mem_range]
  constructor
  · rintro ⟨⟨-, ha⟩, ⟨k, rfl⟩⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩

/-- The main term `M(2 n + 1)` is `(2 n + 1)` times the odd harmonic sum with `n` terms. -/
lemma main_term (n : ℕ) :
    ∑ a ∈ (Ico 1 (2 * n + 1)).filter Odd, ((2 * n + 1 : ℕ) : ℚ) / a =
      ((2 * n + 1 : ℕ) : ℚ) * ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  rw [odd_filter_eq, sum_image (fun x _ y _ h => by omega), mul_sum]
  apply sum_congr rfl
  intro k _
  push_cast
  ring

/-- `1 + 1/3 + ... + 1/23 > 2`, so the odd harmonic sum with at least `12` terms exceeds `2`. -/
lemma odd_harmonic_gt_two (n : ℕ) (hn : 12 ≤ n) :
    (2 : ℚ) < ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  have h12 : (2 : ℚ) < ∑ k ∈ range 12, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
    norm_num [sum_range_succ]
  have hmono : ∑ k ∈ range 12, (1 : ℚ) / (2 * (k : ℚ) + 1) ≤
      ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun k _ _ => by positivity)
  linarith
end OMA.R_Arxiv_2501_03234_conjecture_4_1_R1
end
-- STEP Arxiv.2501.03234.conjecture_4_1.R1.H1
example : OMA.R_Arxiv_2501_03234_conjecture_4_1_R1.H1 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_4_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_4_1.R1.H1
-- END Arxiv.2501.03234.conjecture_4_1.R1

-- BEGIN Arxiv.2501.03234.conjecture_4_2.R1
section

-- Reduction Arxiv.2501.03234.conjecture_4_2.R1 of Conjecture 4.2
-- Credit: @rickmanelius
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `S(p) > 2 p` for primes `p > 233`

The target says `2 * p < S p` for every prime `p > 233`.

Let `M(p) = p * (sum of 1 / a over odd a < p)`. The merged reduction
`Arxiv.2501.03234.conjecture_1_1.R1` isolates, as its hypothesis `H2`, the deep lower bound
`M(p) ≤ 2 S(p)` for every prime `p ≥ 100000` (there `S(p)` is written as an explicit floor sum).
The merged reductions of Conjectures 4.1 and 4.3 use the same main term.

This file proves, with no hypothesis, that the odd harmonic sum
`1 + 1/3 + ... + 1/(2 n - 1)` exceeds `4` once `n ≥ 3 * 2 ^ 10`: the first three terms give
`23 / 15`, and each block of `m` consecutive terms starting at index `m` adds at least
`m * 1 / (4 m) = 1 / 4`, since every such term is at least `1 / (4 m)`. Hence `M(p) > 4 p` for
every odd `p ≥ 6145`, and the target holds for every prime `p ≥ 100000` with `M(p) ≤ 2 S(p)`.

What is left:

* `H1` (finite computation): the target for the primes `233 < p < 100000`;
* `H2`: the target for the primes `p ≥ 100000` with `2 S(p) < M(p)`. This is a special case of
  the target, and it holds vacuously under `H2` of `Arxiv.2501.03234.conjecture_1_1.R1`.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1

/-- Finite range: `2 p < S p` for every prime `233 < p < 100000`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 233 < p → p < 100000 → 2 * (p : ℤ) < Arxiv.«2501.03234».S p

/-- The target for the primes `p ≥ 100000` where `2 S(p)` is below the main term
`p * (sum of 1 / a over odd a < p)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    2 * ((Arxiv.«2501.03234».S p : ℤ) : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
      2 * (p : ℤ) < Arxiv.«2501.03234».S p

/-- The odd numbers in `[1, 2 n]` are the `2 k + 1` with `k < n`. -/
lemma odd_filter_eq (n : ℕ) :
    (Ico 1 (2 * n + 1)).filter Odd = (range n).image (fun k => 2 * k + 1) := by
  ext a
  simp only [mem_filter, mem_Ico, mem_image, mem_range]
  constructor
  · rintro ⟨⟨-, ha⟩, ⟨k, rfl⟩⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩

/-- The main term `M(2 n + 1)` is `(2 n + 1)` times the odd harmonic sum with `n` terms. -/
lemma main_term (n : ℕ) :
    ∑ a ∈ (Ico 1 (2 * n + 1)).filter Odd, ((2 * n + 1 : ℕ) : ℚ) / a =
      ((2 * n + 1 : ℕ) : ℚ) * ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  rw [odd_filter_eq, sum_image (fun x _ y _ h => by omega), mul_sum]
  apply sum_congr rfl
  intro k _
  push_cast
  ring

/-- A block of `m` consecutive terms of the odd harmonic sum, starting at index `m`, is at least
`1 / 4`: each term `1 / (2 (m + k) + 1)` with `k < m` is at least `1 / (4 m)`. -/
lemma block_ge_quarter (m : ℕ) (hm : 0 < m) :
    (1 : ℚ) / 4 ≤ ∑ k ∈ range m, (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hterm : ∀ k ∈ range m, (1 : ℚ) / (4 * m) ≤ (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
    intro k hk
    have hk' : (k : ℚ) + 1 ≤ m := by
      have := mem_range.mp hk
      exact_mod_cast this
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have h4 : (m : ℚ) * (1 / (4 * m)) = 1 / 4 := by
    field_simp
  linarith

/-- Doubling: the odd harmonic sum with `3 * 2 ^ j` terms is at least `23 / 15 + j / 4`. -/
lemma odd_harmonic_doubling (j : ℕ) :
    (23 : ℚ) / 15 + (j : ℚ) / 4 ≤ ∑ k ∈ range (3 * 2 ^ j), (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  induction j with
  | zero => norm_num [sum_range_succ]
  | succ j ih =>
    rw [show 3 * 2 ^ (j + 1) = 3 * 2 ^ j + 3 * 2 ^ j by ring, sum_range_add]
    have hb := block_ge_quarter (3 * 2 ^ j) (by positivity)
    have hc : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rw [hc]
    have hb' : (1 : ℚ) / 4 ≤ ∑ k ∈ range (3 * 2 ^ j),
        (1 : ℚ) / (2 * ((3 * 2 ^ j + k : ℕ) : ℚ) + 1) := hb
    simp only [Nat.cast_add] at hb'
    linarith

/-- The odd harmonic sum with at least `3 * 2 ^ 10 = 3072` terms exceeds `4`. -/
lemma odd_harmonic_gt_four (n : ℕ) (hn : 3 * 2 ^ 10 ≤ n) :
    (4 : ℚ) < ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  have h := odd_harmonic_doubling 10
  generalize hN : 3 * 2 ^ 10 = N at h hn
  have hmono : ∑ k ∈ range N, (1 : ℚ) / (2 * (k : ℚ) + 1) ≤
      ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun k _ _ => by positivity)
  have h4 : (4 : ℚ) < 23 / 15 + ((10 : ℕ) : ℚ) / 4 := by norm_num
  linarith
end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1
end
-- STEP Arxiv.2501.03234.conjecture_4_2.R1.H1
example : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.H1 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_4_2.R1.H1
-- END Arxiv.2501.03234.conjecture_4_2.R1

-- BEGIN Arxiv.2501.03234.conjecture_4_3.R1
section

-- Reduction Arxiv.2501.03234.conjecture_4_3.R1 of Conjecture 4.3 of arXiv 2501.03234
-- (B. C. Berndt, S. Bhat, J. L. Meyer, L. Xie, A. Zaharescu).
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `S(p) > 3p` for primes `p > 3119`

The target says `3 * p < S p` for every prime `p > 3119`.

Let `M(p) = p * (sum of 1 / a over odd a < p)`. This is the main term of `S(p)` in the merged
reduction `Arxiv.2501.03234.conjecture_1_1.R1`, whose hypothesis `H2` says `M(p) ≤ 2 * S(p)` for
every prime `p ≥ 100000` (there `S(p)` is written as the floor sum `T(p)`).

* `H1` (finite computation): the target for the primes `3119 < p < 100000`.
* `H2` (open): the target for the primes `p ≥ 100000` with `2 * S(p) < M(p)`. This is a special
  case of the target. It holds vacuously if `M(p) ≤ 2 * S(p)` for every prime `p ≥ 100000`, which
  is `H2` of `Arxiv.2501.03234.conjecture_1_1.R1`. That is the deep input.

`main` proves the remaining case, a prime `p = 2 * n + 1 ≥ 100000` with `M(p) ≤ 2 * S(p)`. There
`M(p) = p * (1 + 1 / 3 + ... + 1 / (2 * n - 1))` and the odd harmonic sum exceeds `6`. The proof
of that bound: the tangent line of `1 / x` at `x = 3 * m` gives
`1 / (2 * m + 1) + ... + 1 / (4 * m - 1) ≥ 1 / 3`, so fourteen doublings from `1 + 1 / 3 + 1 / 5`
give `23 / 15 + 14 / 3 > 6` at `n = 49152`.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_3_R1

/-- Finite range: `3 * p < S p` for every prime `3119 < p < 100000`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3119 < p → p < 100000 → 3 * (p : ℤ) < Arxiv.«2501.03234».S p

/-- The target for the primes `p ≥ 100000` where `S p` is below half of the main term
`p * (sum of 1 / a over odd a < p)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    2 * ((Arxiv.«2501.03234».S p : ℤ) : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
      3 * (p : ℤ) < Arxiv.«2501.03234».S p

/-- The tangent line of `1 / x` at `c` lies below the graph. -/
lemma tangent (x c : ℚ) (hx : 0 < x) (hc : 0 < c) : 2 / c - x / c ^ 2 ≤ 1 / x := by
  have h : 2 / c - x / c ^ 2 = (2 * c - x) / c ^ 2 := by
    field_simp
  rw [h, div_le_div_iff₀ (by positivity) hx]
  nlinarith [sq_nonneg (x - c)]

lemma lin_sum (c : ℚ) (n : ℕ) :
    ∑ k ∈ range n, (2 * (c + k) + 1) = 2 * c * n + (n : ℚ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- The odd harmonic sum over the block `m ≤ k < 2 * m` is at least `1 / 3`. -/
lemma block (m : ℕ) (hm : 0 < m) :
    (1 : ℚ) / 3 ≤ ∑ k ∈ range m, (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 : ∀ k ∈ range m,
      2 / (3 * (m : ℚ)) - (2 * ((m : ℚ) + k) + 1) / (3 * (m : ℚ)) ^ 2 ≤
        (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
    intro k _
    have h := tangent (2 * ((m : ℚ) + k) + 1) (3 * m) (by positivity) (by positivity)
    push_cast
    exact h
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← sum_div, ← sum_div, lin_sum, sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : (m : ℚ) * 2 / (3 * (m : ℚ)) - (2 * (m : ℚ) * m + (m : ℚ) ^ 2) / (3 * (m : ℚ)) ^ 2 =
      1 / 3 := by
    field_simp
    ring
  linarith

lemma harm_pow (j : ℕ) :
    (23 : ℚ) / 15 + (j : ℚ) / 3 ≤ ∑ k ∈ range (3 * 2 ^ j), (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  induction j with
  | zero => norm_num [sum_range_succ]
  | succ j ih =>
    rw [show 3 * 2 ^ (j + 1) = 3 * 2 ^ j + 3 * 2 ^ j by ring, sum_range_add]
    have hb := block (3 * 2 ^ j) (by positivity)
    have hc : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rw [hc]
    linarith

lemma harm_mono (N n : ℕ) (hn : N ≤ n) :
    ∑ k ∈ range N, (1 : ℚ) / (2 * (k : ℚ) + 1) ≤ ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) :=
  sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun k _ _ => by positivity)

/-- The odd harmonic sum with at least `49152` terms exceeds `6`. -/
lemma harm_big (n : ℕ) (hn : 3 * 2 ^ 14 ≤ n) :
    (6 : ℚ) < ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  have h := harm_pow 14
  generalize 3 * 2 ^ 14 = N at h hn
  have hmono := harm_mono N n hn
  have h6 : (6 : ℚ) < 23 / 15 + ((14 : ℕ) : ℚ) / 3 := by norm_num
  linarith

lemma split_rows (f : ℕ → ℚ) (n : ℕ) :
    ∑ a ∈ Ico 1 (2 * n + 1), f a =
      (∑ k ∈ range n, f (2 * k + 1)) + ∑ k ∈ range n, f (2 * k + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, sum_range_succ, sum_range_succ]
    ac_rfl

/-- The main term as a multiple of the odd harmonic sum. -/
lemma odd_sum (n : ℕ) :
    ∑ a ∈ (Ico 1 (2 * n + 1)).filter Odd, ((2 * n + 1 : ℕ) : ℚ) / a =
      ((2 * n + 1 : ℕ) : ℚ) * ∑ k ∈ range n, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  rw [sum_filter, split_rows]
  have odd1 (k : ℕ) : Odd (2 * k + 1) := ⟨k, rfl⟩
  have even2 (k : ℕ) : ¬ Odd (2 * k + 2) := by rintro ⟨t, ht⟩; omega
  simp only [odd1, even2, if_true, if_false, sum_const_zero, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  push_cast
  ring
end OMA.R_Arxiv_2501_03234_conjecture_4_3_R1
end
-- STEP Arxiv.2501.03234.conjecture_4_3.R1.H1
example : OMA.R_Arxiv_2501_03234_conjecture_4_3_R1.H1 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_4_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_4_3.R1.H1
-- END Arxiv.2501.03234.conjecture_4_3.R1

-- BEGIN Arxiv.2501.03234.conjecture_4_4.R1
section

/-!
Independent reduction of the theta-sum eventual-growth conjecture4.4. It does
not prove4.4 or4.3's explicit cutoff. H1 andH2 separate continuous growth and a
FIXED-depth grid limit; H3 is the remaining OPEN uniform arithmetic overshoot
estimate for a growing range t^2<=p. The hypotheses contain explicit recursors because reductions permit
only H definitions. No hypothesis uses an upstream unproved theorem.

Context: Berndt, Bhat, Meyer, Xie, Zaharescu, An Arithmetic Sum Associated with
the Classical Theta Function, Results in Mathematics81:25(2026),
DOI10.1007/s00025-025-02584-2 (refereed); Alessandro Lageler, Continued fractions
and Hardy sums, DOI10.1007/s12188-024-00283-3 (refereed). Related ECF-recurrence
site work: @sebastianbachmaier PR#6138. All proof code independently authored.
-/
namespace OMA.R_Arxiv_2501_03234_conjecture_4_4_R1
noncomputable section
open Filter Topology MeasureTheory

/-- The real signed even-CF prefixes have unbounded integral means. This is a
substantial analytic step, proved independently by a logarithmic cone subsolution. -/
def H1 : Prop :=
  let E : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun _ f x =>
    let r := x⁻¹-2*(⌊x⁻¹/2⌋₊ : ℕ)
    if x=0 then 0 else if r<1 then 1-f r else 1+f (2-r))
  ∀ B : ℝ, ∃ t : ℕ, B < ∫ x in (0 : ℝ)..1, E t x

/-- For each FIXED fuel, the normalized even-grid mean converges to half the
real integral. This provides no effective cutoff or growing-fuel uniformity. -/
def H2 : Prop :=
  let A : ℕ → ℕ → ℕ → ℤ := Nat.rec (fun _ _ => 0) (fun _ f a b =>
    if a=0 then 0 else 1-if b%(2*a)<a then f (b%(2*a)) a else -f (2*a-b%(2*a)) a)
  let E : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun _ f x =>
    let r := x⁻¹-2*(⌊x⁻¹/2⌋₊ : ℕ)
    if x=0 then 0 else if r<1 then 1-f r else 1+f (2-r))
  ∀ t : ℕ, Tendsto
    (fun m : ℕ => ((∑ a ∈ (Finset.Ico 1 (2*m+1)).filter Even, A t a (2*m+1) : ℤ) : ℝ)/((2*m+1 : ℕ) : ℝ))
    atTop (𝓝 ((1/2)*(∫ x in (0 : ℝ)..1, E t x)))

/-- OPEN uniform linear bound on prefix overshoot above the final prime sum.
A linear bound on total negative depth variation would suffice, but is unproved.
Only depths t^2<=p are required. This remains OPEN pointwise arithmetic;
the root stays open and no uniform total-negative-mass bound is assumed. -/
def H3 : Prop :=
  let A : ℕ → ℕ → ℕ → ℤ := Nat.rec (fun _ _ => 0) (fun _ f a b =>
    if a=0 then 0 else 1-if b%(2*a)<a then f (b%(2*a)) a else -f (2*a-b%(2*a)) a)
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → Odd p → ∀ t : ℕ, t*t ≤ p →
    ((∑ a ∈ (Finset.Ico 1 p).filter Even, A t a p : ℤ) : ℝ) ≤
      (Arxiv.«2501.03234».S p : ℝ)+C*(p : ℝ)
end OMA.R_Arxiv_2501_03234_conjecture_4_4_R1
end
-- STEP Arxiv.2501.03234.conjecture_4_4.R1.H1
example : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H1 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_4_4.R1.H1
-- STEP Arxiv.2501.03234.conjecture_4_4.R1.H2
example : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H2 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Arxiv.2501.03234.conjecture_4_4.R1.H2
-- END Arxiv.2501.03234.conjecture_4_4.R1
