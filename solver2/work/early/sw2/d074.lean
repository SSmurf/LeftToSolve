import Mathlib
import FormalConjectures.ErdosProblems.«1160»
import FormalConjectures.ErdosProblems.«1162»
import FormalConjectures.ErdosProblems.«1178»
import FormalConjectures.ErdosProblems.«1183»
import FormalConjectures.ErdosProblems.«1184»
import FormalConjectures.ErdosProblems.«1186»
import FormalConjectures.ErdosProblems.«1189»
import FormalConjectures.ErdosProblems.«118»
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Push
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup
set_option maxHeartbeats 40000

-- ANC R Erdos1160.erdos_1160.variants.sum.R3
section

/-!
Su and Xia, arXiv:2610.11092v1, Theorem 1.1 implies the sum variant
by taking x equal to 2^m. This reduction separates the two enumeration
estimates that enter their proof in section 8.7. For a cutoff r, orders
divisible by 2^k below 2^(k+r) have one of finitely many multipliers q.
We can therefore use a separate eventual bound for each fixed q.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3

/-- Uniform saving for orders with a large deficit in their 2-adic exponent.
For non-powers of two this is the large-deficit range in section 8.7.
For powers of two it follows from the estimates in Corollary 7.1. -/
def H1 : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico 1 (2 ^ (k + r)),
    ¬ 2 ^ k ∣ n → 2 ^ (k + r) * g n ≤ g (2 ^ (k + r))

/-- Saving at a fixed dyadic fraction q/2^r of the endpoint.
The odd part of q is fixed, as in the bounded-deficit range of section 8.7.
The threshold may depend on both q and r. -/
def H2 : Prop :=
  ∀ r q : ℕ, 0 < r → 0 < q → q < 2 ^ r → ∀ᶠ k : ℕ in atTop,
    2 ^ (k + r) * g (2 ^ k * q) ≤ g (2 ^ (k + r))

lemma sum_le_of_pointwise (a : ℕ → ℕ) (t : ℕ) (ht : 0 < t)
    (h : ∀ n ∈ Ico 1 t, t * a n ≤ a t) : ∑ n ∈ Ico 1 t, a n ≤ a t := by
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t * ∑ n ∈ Ico 1 t, a n = ∑ n ∈ Ico 1 t, t * a n := Finset.mul_sum ..
    _ ≤ ∑ _n ∈ Ico 1 t, a t := Finset.sum_le_sum h
    _ = (t - 1) * a t := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
    _ ≤ t * a t := Nat.mul_le_mul_right _ (Nat.sub_le t 1)
end OMA.R_Erdos1160_erdos_1160_variants_sum_R3
end

-- BEGIN Erdos1160.erdos_1160.variants.sum.R3.H2.R1
section

/-!
Fixed-cofactor enumeration via group extensions. Su and Xia, arXiv:2610.11092v1,
prove the fixed-outer-action bound in Lemma 8.8 and sum over Sylow cores and
outer actions in Proposition 8.9. A template below fixes the kernel, quotient
and representatives of an outer action. Its weight counts the possible central
factor sets. The group-theoretic estimate left in the second step concerns
the total weight of the templates needed, allowing duplicate templates.
-/

open CategoryTheory Filter Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1

/-- With kernel, quotient and outer action fixed, inequivalent extensions can
be encoded by central corrections to a reference factor set. -/
def H1 : Prop :=
  ∀ (N H : FiniteGrp.{0}) (I : Type 1) (D : I → FiniteGrp.{0})
    (S : ∀ i, GroupExtension N (D i) H) (action : H → MulAut N),
    (∀ i h, ∃ e : D i, ∃ n : N, (S i).rightHom e = h ∧
      MulAut.conj n * (S i).conjAct e = action h) →
    (∀ i j, Nonempty ((S i).Equiv (S j)) → i = j) →
    Nonempty (I ↪ (H × H → Subgroup.center N))

/-- Bound the total weight of a family of Sylow-core outer actions covering
the groups of the stipulated order. Keeping the kernel equal to the normal
core forces the quotient to have order dividing the factorial of the Sylow index. -/
def H2 : Prop :=
  ∀ r q : ℕ, 0 < r → 0 < q → q < 2 ^ r → ∀ᶠ k : ℕ in atTop,
    ∃ (B : ℕ) (N H : Fin B → FiniteGrp.{0}) (action : ∀ b, H b → MulAut (N b)),
      (∀ (G : FiniteGrp.{0}) (P : Sylow 2 G), Nat.card G = 2 ^ k * q →
        ∃ (b : Fin B) (S : GroupExtension (N b) G (H b)),
          S.inl.range = P.normalCore ∧ ∀ h, ∃ e : G, ∃ n : N b, S.rightHom e = h ∧
            MulAut.conj n * S.conjAct e = action b h) ∧
      2 ^ (k+r) * (∑ b, Nat.card (Subgroup.center (N b)) ^ (Nat.card (H b) ^ 2)) ≤ g (2 ^ (k+r))
end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1
end
-- STEP Erdos1160.erdos_1160.variants.sum.R3.H2.R1.H1
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R3.H2.R1.H1
-- END Erdos1160.erdos_1160.variants.sum.R3.H2.R1

-- BEGIN Erdos1160.erdos_1160.variants.sum.R3.H2.R2
section

/-!
Fixed-cofactor comparison from automorphism moments and Sylow-core templates.
Credit: @Pasx71, using Codex.

The moment estimate is a weakened form of Su--Xia, Proposition 8.5.
The structural estimate uses their Sylow-core argument, with the elementary
bound floor(log_2 |H|) on the number of generators of a finite quotient H.
For this target the strict inequality q < 2^r leaves an extra dyadic step,
so a saving from an odd first generator is unnecessary.

This file proves an implication. Its counting hypotheses remain separate
proof obligations; it is not an unconditional solution of the root problem.
-/

open Filter Finset CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2

/-- A coarse sharp bound for every fixed automorphism moment.
The sigma type counts each group class with weight |Aut(G)|^d. -/
def H1 : Prop :=
  let W := fun d a : ℕ => Nat.card
    ((c : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^a}) × (Fin d → MulAut c.property.choose))
  ∀ d : ℕ, ∃ C : ℕ, ∀ᶠ a : ℕ in atTop,
    W d a ^ 27 * 2^(9*a^2) ≤ 2^(2*a^3 + 6*d*a^2 + C*a)

/-- For fixed q, finitely many core indices and quotient types suffice.
Writing L = floor(log_2 q), a quotient indexed by d costs at most d
automorphism images, and the corresponding kernel has order 2^(k+L-d).
The fixed quotient counts and central factor sets cost only exponentially
many choices in k. -/
def H2 : Prop :=
  let W := fun d a : ℕ => Nat.card
    ((c : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^a}) × (Fin d → MulAut c.property.choose))
  ∀ q : ℕ, 0 < q → ∃ R E : ℕ, ∀ᶠ k : ℕ in atTop,
    g (2^k*q) ≤ 2^(E*(k+1)) *
      ∑ d ∈ Finset.range (R+1), W d (k + Nat.log 2 q - d)

/-- The previously formalized Higman lower bound, with quadratic slack. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2^(2*m^3) ≤ g (2^m)^27 * 2^(13*m^2)

lemma index_le_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp := Nat.two_pow_pos n
    omega

set_option maxHeartbeats 1000000 in
lemma exponent_budget (a d δ D C E R k m : ℕ)
    (hm : m = a+δ) (hd : d+1 ≤ δ) (hδ : δ ≤ D) (hk : k ≤ a+R)
    (ha : 26*D+C+27+27*E +
      (13*D^2+27*D+27*E*(R+1)+27*(R+1))+1 ≤ a) :
    2*a^3+6*d*a^2+C*a+27*(m+E*(k+1)+R+1)+13*m^2 ≤
      2*m^3+9*a^2 := by
  have hda := Nat.mul_le_mul_right (a^2) (Nat.mul_le_mul_left 6 hd)
  have hδa := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 26 hδ)
  have hδsq := Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hδ 2)
  have identity :
      2*m^3+9*a^2+26*δ*a+13*δ^2+4*a^2 =
        2*a^3+6*δ*a^2+6*a*δ^2+2*δ^3+13*m^2 := by
    rw [hm]
    ring
  have gap : 2*a^3+6*d*a^2+13*m^2+2*a^2 ≤
      2*m^3+9*a^2+26*D*a+13*D^2 := by
    nlinarith only [identity,hda,hδa,hδsq,Nat.zero_le (a*δ^2),Nat.zero_le (δ^3)]
  have hlinear : 26*D+C+27+27*E ≤ a := by omega
  have hquadratic := Nat.mul_le_mul_right a hlinear
  have hconstant : 13*D^2+27*D+27*E*(R+1)+27*(R+1) ≤ a := by omega
  have hself : a ≤ a^2 := by simpa only [pow_two] using Nat.le_mul_self a
  have hma : m ≤ a+D := by omega
  have hek := Nat.mul_le_mul_left E (show k+1 ≤ a+R+1 by omega)
  have budget : C*a+27*(m+E*(k+1)+R+1)+26*D*a+13*D^2 ≤ 2*a^2 := by
    nlinarith only [hquadratic,hconstant,hself,hma,hek]
  nlinarith only [gap,budget]

lemma compare_moment (N b a m d C z : ℕ)
    (hu : N^27*2^(9*a^2) ≤ 2^(2*a^3+6*d*a^2+C*a))
    (hl : 2^(2*m^3) ≤ b^27*2^(13*m^2))
    (he : 2*a^3+6*d*a^2+C*a+27*z+13*m^2 ≤ 2*m^3+9*a^2) :
    2^z*N ≤ b := by
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right (c := 2^(9*a^2+13*m^2)) _ (Nat.two_pow_pos _)
  calc
    (2^z*N)^27*2^(9*a^2+13*m^2) =
        (N^27*2^(9*a^2))*2^(27*z+13*m^2) := by
      rw [mul_pow,←pow_mul,Nat.mul_comm z 27]
      simp only [pow_add]
      ring
    _ ≤ 2^(2*a^3+6*d*a^2+C*a)*2^(27*z+13*m^2) :=
      Nat.mul_le_mul_right _ hu
    _ = 2^(2*a^3+6*d*a^2+C*a+27*z+13*m^2) := by
      rw [←pow_add]
      congr 1
      omega
    _ ≤ 2^(2*m^3+9*a^2) := Nat.pow_le_pow_right (by decide) he
    _ = 2^(2*m^3)*2^(9*a^2) := pow_add ..
    _ ≤ (b^27*2^(13*m^2))*2^(9*a^2) := Nat.mul_le_mul_right _ hl
    _ = b^27*2^(9*a^2+13*m^2) := by rw [pow_add]; ring

set_option maxHeartbeats 1000000 in
lemma comparison_from_templates (f : ℕ → ℕ) (W : ℕ → ℕ → ℕ)
    (moments : ∀ d : ℕ, ∃ C : ℕ, ∀ᶠ a : ℕ in atTop,
      W d a ^ 27 * 2^(9*a^2) ≤ 2^(2*a^3+6*d*a^2+C*a))
    (templates : ∀ q : ℕ, 0 < q → ∃ R E : ℕ, ∀ᶠ k : ℕ in atTop,
      f (2^k*q) ≤ 2^(E*(k+1)) *
        ∑ d ∈ Finset.range (R+1), W d (k+Nat.log 2 q-d))
    (lower : ∀ᶠ m : ℕ in atTop, 2^(2*m^3) ≤ f (2^m)^27*2^(13*m^2)) :
    ∀ r q : ℕ, 0 < r → 0 < q → q < 2^r → ∀ᶠ k : ℕ in atTop,
      2^(k+r)*f (2^k*q) ≤ f (2^(k+r)) := by
  classical
  intro r q hr hq hqr
  obtain ⟨R,E,ht⟩ := templates q hq
  obtain ⟨K0,hK0⟩ := eventually_atTop.mp ht
  obtain ⟨Klow,hKlow⟩ := eventually_atTop.mp lower
  have moments' : ∀ d : ℕ, ∃ C N : ℕ, ∀ a : ℕ, N ≤ a →
      W d a ^ 27 * 2^(9*a^2) ≤ 2^(2*a^3+6*d*a^2+C*a) := by
    intro d
    obtain ⟨C,hC⟩ := moments d
    obtain ⟨N,hN⟩ := eventually_atTop.mp hC
    exact ⟨C,N,hN⟩
  choose Cs Ns bounds using moments'
  let C := (Finset.range (R+1)).sup Cs
  let N0 := (Finset.range (R+1)).sup Ns
  let L := Nat.log 2 q
  let D := r+R
  let B := 26*D+C+27+27*E
  let T := 13*D^2+27*D+27*E*(R+1)+27*(R+1)
  have hL : L < r := Nat.log_lt_of_lt_pow hq.ne' hqr
  refine eventually_atTop.mpr ⟨K0+Klow+N0+R+B+T+1,fun k hk=>?_⟩
  have hcount := hK0 k (by omega)
  have hlower := hKlow (k+r) (by omega)
  obtain ⟨d,hd,hmax⟩ := (Finset.range (R+1)).exists_max_image
    (fun d=>W d (k+L-d)) (by exact ⟨0,by simp⟩)
  have hdR : d ≤ R := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hd
  let a := k+L-d
  let δ := r-L+d
  let m := k+r
  have had : a+d=k+L := Nat.sub_add_cancel (by omega)
  have hm : m=a+δ := by dsimp only [m,δ];omega
  have hδ : d+1 ≤ δ := by dsimp only [δ];omega
  have hδD : δ ≤ D := by dsimp only [δ,D];omega
  have hka : k ≤ a+R := by omega
  have ha : N0+B+T+1 ≤ a := by omega
  have hCd : Cs d ≤ C := Finset.le_sup hd
  have hNd : Ns d ≤ N0 := Finset.le_sup hd
  have hu : W d a ^ 27 * 2^(9*a^2) ≤ 2^(2*a^3+6*d*a^2+C*a) := by
    apply (bounds d a (by omega)).trans
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right a hCd) _
  have he : 2*a^3+6*d*a^2+C*a+27*(m+E*(k+1)+R+1)+13*m^2 ≤
      2*m^3+9*a^2 := by
    apply exponent_budget a d δ D C E R k m hm hδ hδD hka
    change B+T+1 ≤ a
    omega
  have hcompare := compare_moment (W d a) (f (2^m)) a m d C
    (m+E*(k+1)+R+1) hu hlower he
  have hsum : (∑ j ∈ Finset.range (R+1), W j (k+L-j)) ≤ (R+1)*W d a := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (R+1), W d a := Finset.sum_le_sum hmax
      _ = _ := by simp
  calc
    2^(k+r)*f (2^k*q) ≤ 2^m*(2^(E*(k+1))*((R+1)*W d a)) := by
      apply Nat.mul_le_mul_left _
      exact hcount.trans (Nat.mul_le_mul_left _ hsum)
    _ ≤ 2^m*(2^(E*(k+1))*(2^(R+1)*W d a)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (index_le_pow (R+1))))
    _ = 2^(m+E*(k+1)+R+1)*W d a := by simp only [pow_add];ring
    _ ≤ _ := hcompare
end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2
end
-- STEP Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H2
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2.H2 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H2
-- STEP Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3
example : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2.H3 := by
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3
-- END Erdos1160.erdos_1160.variants.sum.R3.H2.R2

-- BEGIN Erdos1162.erdos_1162.variants.pyber.R1
section

-- Reduction Erdos1162.erdos_1162.variants.pyber.R1 of Erdős Problem 1162 — pyber
-- Credit: @koolkao
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Pyber's theorem `log f(n) ≍ n²` splits into its two halves.

* `H1` (the lower bound, elementary): with `k = ⌊n/2⌋` disjoint transpositions, `S_n` contains an
  elementary abelian 2-group `(ℤ/2)^k`, and the graphs of the linear maps `𝔽₂^a → 𝔽₂^b`
  (`a = ⌊k/2⌋`, `b = k - a`) give `2^(a·b)` distinct subgroups of it.
* `H2` (the upper bound, the real content of [Py93]): `log f(n) = O(n²)`.

`main` only does the asymptotic bookkeeping.
-/

open Filter Asymptotics

namespace OMA.R_Erdos1162_erdos_1162_variants_pyber_R1

/-- Lower bound: `S_n` has at least `2^(a·b)` subgroups, where `a = ⌊⌊n/2⌋/2⌋` and
`b = ⌊n/2⌋ - a`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ ((n / 2 / 2) * (n / 2 - n / 2 / 2)) ≤ Erdos1162.f n

/-- Upper bound (Pyber 1993): `log f(n) ≤ C n²` for all large `n`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Real.log (Erdos1162.f n : ℝ) ≤ C * (n : ℝ) ^ 2

lemma log_f_nonneg (n : ℕ) : 0 ≤ Real.log (Erdos1162.f n : ℝ) :=
  Real.log_nonneg (by exact_mod_cast Erdos1162.f_pos n)

lemma sq_le_ab (n : ℕ) (hn : 8 ≤ n) : n ^ 2 ≤ 64 * ((n / 2 / 2) * (n / 2 - n / 2 / 2)) := by
  have h4 : n / 2 / 2 = n / 4 := by rw [Nat.div_div_eq_div_mul]
  have hb : n / 4 ≤ n / 2 - n / 4 := by omega
  have ha : n ≤ 8 * (n / 4) := by omega
  rw [h4]
  calc n ^ 2 = n * n := by ring
    _ ≤ (8 * (n / 4)) * (8 * (n / 4)) := Nat.mul_le_mul ha ha
    _ = 64 * ((n / 4) * (n / 4)) := by ring
    _ ≤ 64 * ((n / 4) * (n / 2 - n / 4)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
end OMA.R_Erdos1162_erdos_1162_variants_pyber_R1
end
-- STEP Erdos1162.erdos_1162.variants.pyber.R1.H1
example : OMA.R_Erdos1162_erdos_1162_variants_pyber_R1.H1 := by
  unfold OMA.R_Erdos1162_erdos_1162_variants_pyber_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1162.erdos_1162.variants.pyber.R1.H1
-- STEP Erdos1162.erdos_1162.variants.pyber.R1.H2
example : OMA.R_Erdos1162_erdos_1162_variants_pyber_R1.H2 := by
  unfold OMA.R_Erdos1162_erdos_1162_variants_pyber_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1162.erdos_1162.variants.pyber.R1.H2
-- END Erdos1162.erdos_1162.variants.pyber.R1

-- BEGIN Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1
section

-- Reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1 of Erdős Problem 1162 — roney dougal tracey
-- Credit: @koolkao
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The asymptotic `log₂ f(n) ∼ n²/16` of Roney-Dougal and Tracey splits into its two halves.

* `H1` (the lower bound, elementary): with `k = ⌊n/2⌋` disjoint transpositions, `S_n` contains an
  elementary abelian 2-group `(ℤ/2)^k`, and the graphs of the linear maps `𝔽₂^a → 𝔽₂^b`
  (`a = ⌊k/2⌋`, `b = k - a`) give `2^(a·b)` distinct subgroups of it; `a·b ≥ n²/16 - n/2`.
* `H2` (the upper bound, the real content of [RoTr25]): `log₂ f(n) ≤ (1/16 + ε) n²` for large `n`.

`main` only does the asymptotic bookkeeping.
-/

open Filter Asymptotics

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1

/-- Lower bound: `S_n` has at least `2^(a·b)` subgroups, where `a = ⌊⌊n/2⌋/2⌋` and
`b = ⌊n/2⌋ - a`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ ((n / 2 / 2) * (n / 2 - n / 2 / 2)) ≤ Erdos1162.f n

/-- Upper bound (Roney-Dougal and Tracey 2025): for every `ε > 0`,
`log₂ f(n) ≤ (1/16 + ε) n²` for all large `n`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    Real.logb 2 (Erdos1162.f n : ℝ) ≤ (1 / 16 + ε) * (n : ℝ) ^ 2

lemma sq_le_ab (n : ℕ) : n ^ 2 ≤ 16 * ((n / 2 / 2) * (n / 2 - n / 2 / 2)) + 8 * n := by
  have h4 : n / 2 / 2 = n / 4 := by rw [Nat.div_div_eq_div_mul]
  have hb : n / 4 ≤ n / 2 - n / 4 := by omega
  rw [h4]
  have hn : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hab : (n / 4) * (n / 4) ≤ (n / 4) * (n / 2 - n / 4) := Nat.mul_le_mul_left _ hb
  set q := n / 4
  set r := n % 4
  have hr2 : r * r ≤ 3 * r := Nat.mul_le_mul_right _ (by omega)
  have hqr : q * r ≤ 3 * q := by
    have : r ≤ 3 := by omega
    calc q * r ≤ q * 3 := Nat.mul_le_mul_left _ this
      _ = 3 * q := by ring
  have key : n ^ 2 ≤ 16 * (q * q) + 8 * n := by
    rw [hn]
    ring_nf
    nlinarith
  calc n ^ 2 ≤ 16 * (q * q) + 8 * n := key
    _ ≤ 16 * (q * (n / 2 - q)) + 8 * n := by
        have := Nat.mul_le_mul_left 16 hab
        omega
end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1
end
-- STEP Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H1
example : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1.H1 := by
  unfold OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H1
-- END Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1

-- BEGIN Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R1
section

-- Credit: @marcusbuffett
namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1
open Filter Real

/-- Passing from conjugacy representatives to all subgroups. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ R : Finset (Subgroup (Equiv.Perm (Fin n))),
    (∀ H : Subgroup (Equiv.Perm (Fin n)), ∃ K ∈ R, ∃ g : Equiv.Perm (Fin n),
      K.map (MulAut.conj g).toMonoidHom = H) →
    Erdos1162.f n ≤ R.card * n.factorial

/-- The permutation-group enumeration bound up to relabeling the underlying set. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ R : Finset (Subgroup (Equiv.Perm (Fin n))),
      (∀ H : Subgroup (Equiv.Perm (Fin n)), ∃ K ∈ R, ∃ g : Equiv.Perm (Fin n),
      K.map (MulAut.conj g).toMonoidHom = H) ∧
      logb 2 (R.card : ℝ) ≤ (1/16 + ε) * (n : ℝ)^2
end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1
end
-- STEP Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R1.H1
example : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R1.H1
-- END Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R1

-- BEGIN Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1
section

-- Reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1 of Erdős Problem 1162 — roney dougal tracey bounds
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is the two-sided bound of Roney-Dougal and Tracey on the number `f n` of subgroups
-- of the symmetric group: a lower bound with a linear-in-`n log n` exponent correction and an
-- upper bound with an `n ^ (3/2)` correction. The two sides are independent.

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1

open Erdos1162

/-- The lower bound: some `α > 0` with `2 ^ (n ^ 2 / 16 + α n log n) <= f n` for all `n > 1`
(logarithm to base `2`). -/
def H1 : Prop :=
  ∃ α > (0 : ℝ), ∀ n : ℕ, 1 < n →
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + α * n * Real.logb 2 n) ≤ f n

/-- The upper bound: some `β` with `f n <= 2 ^ (n ^ 2 / 16 + β n ^ (3/2))` for all `n > 1`
(logarithm to base `2`). -/
def H2 : Prop :=
  ∃ β : ℝ, ∀ n : ℕ, 1 < n →
    (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + β * (n : ℝ) ^ ((3 : ℝ) / 2))
end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1
end
-- STEP Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1.H1
example : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1.H1 := by
  unfold OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1.H1
-- END Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1

-- BEGIN Erdos1178.erdos_1178.R1
section

-- Reduction Erdos1178.erdos_1178.R1 of Erdős Problem 1178
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch: the target d_r(e) = (r-2)e+3 says that the infimum of the vertex counts v with
-- f_r(n, v, e) = o(n^2) (f_r = configurationExtremalNumber: no v vertices carry e edges)
-- is exactly (r-2)e+3. We split it into
--   H1: the lower bound, for all r, e ≥ 3: f_r(n, v, e) is not o(n^2) when v ≤ (r-2)e+2
--       (Brown-Erdős-Sós 1973 construction, together with monotonicity in v; known),
--   H2: the upper bound for e = 3: f_r(n, 3r-3, 3) = o(n^2) for all r ≥ 3
--       (Ruzsa-Szemerédi 1978 for r = 3, Erdős-Frankl-Rödl 1986 for all r; known),
--   H3: the upper bound for e ≥ 4: the Brown-Erdős-Sós conjecture (open).
-- main: le_antisymm on the infimum. No computer search was used.

namespace OMA.R_Erdos1178_erdos_1178_R1

open Filter Asymptotics

/-- Lower bound (Brown-Erdős-Sós 1973): below (r-2)e+3 vertices the extremal number is not
`o(n^2)`. -/
def H1 : Prop :=
  ∀ r e : ℕ, 3 ≤ r → 3 ≤ e → ∀ v : ℕ, v ≤ (r - 2) * e + 2 →
    ¬ (fun n ↦ (Hypergraph.configurationExtremalNumber n r v e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2)

/-- Upper bound for e = 3, i.e. 3r-3 vertices (Ruzsa-Szemerédi, Erdős-Frankl-Rödl). -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    (fun n ↦ (Hypergraph.configurationExtremalNumber n r ((r - 2) * 3 + 3) 3 : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2)

/-- Upper bound for e ≥ 4 (the open Brown-Erdős-Sós conjecture). -/
def H3 : Prop :=
  ∀ r e : ℕ, 3 ≤ r → 4 ≤ e →
    (fun n ↦ (Hypergraph.configurationExtremalNumber n r ((r - 2) * e + 3) e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2)
end OMA.R_Erdos1178_erdos_1178_R1
end
-- STEP Erdos1178.erdos_1178.R1.H1
example : OMA.R_Erdos1178_erdos_1178_R1.H1 := by
  unfold OMA.R_Erdos1178_erdos_1178_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1178.erdos_1178.R1.H1
-- STEP Erdos1178.erdos_1178.R1.H2
example : OMA.R_Erdos1178_erdos_1178_R1.H2 := by
  unfold OMA.R_Erdos1178_erdos_1178_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1178.erdos_1178.R1.H2
-- END Erdos1178.erdos_1178.R1

-- BEGIN Erdos118.erdos_118.R1
section

-- Reduction Erdos118.erdos_118.R1 of Erdős Problem 118
-- Credit: @expectfun
-- Larson's counterexample ω^{ω²}, split into the positive and negative relations.
-- The implication is the only part proved here.

namespace OMA.R_Erdos118_erdos_118_R1

/-- Larson (2000): $\omega^{\omega^2} \to (\omega^{\omega^2}, 3)^2$ at universe 0. -/
def H1 : Prop :=
  Erdos118.OrdinalRamsey.{0}
    (Ordinal.omega0.{0} ^ Ordinal.omega0.{0} ^ (2 : Ordinal.{0}))
    (Ordinal.omega0.{0} ^ Ordinal.omega0.{0} ^ (2 : Ordinal.{0}))
    (3 : Ordinal.{0})

/-- Larson (2000): $\omega^{\omega^2} \not\to (\omega^{\omega^2}, 5)^2$ at universe 0. -/
def H2 : Prop :=
  ¬ Erdos118.OrdinalRamsey.{0}
      (Ordinal.omega0.{0} ^ Ordinal.omega0.{0} ^ (2 : Ordinal.{0}))
      (Ordinal.omega0.{0} ^ Ordinal.omega0.{0} ^ (2 : Ordinal.{0}))
      (5 : Ordinal.{0})
end OMA.R_Erdos118_erdos_118_R1
end
-- STEP Erdos118.erdos_118.R1.H1
example : OMA.R_Erdos118_erdos_118_R1.H1 := by
  unfold OMA.R_Erdos118_erdos_118_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos118.erdos_118.R1.H1
-- STEP Erdos118.erdos_118.R1.H2
example : OMA.R_Erdos118_erdos_118_R1.H2 := by
  unfold OMA.R_Erdos118_erdos_118_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos118.erdos_118.R1.H2
-- END Erdos118.erdos_118.R1

-- BEGIN Erdos1183.erdos_1183.parts.iii.R1
section

-- Reduction Erdos1183.erdos_1183.parts.iii.R1 of Erdős Problem 1183, part iii.
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target sandwiches `F n` between `n ^ c` for every fixed `c` (a lower bound beating every
-- polynomial) and `(1 + eps) ^ n` (an exponential upper bound). The two sides are independent
-- estimates on the same function, so each is its own step.

namespace OMA.R_Erdos1183_erdos_1183_parts_iii_R1

/-- Lower bound: `F n` eventually beats `n ^ c` for every real `c`. -/
def H1 : Prop :=
  ∀ c : ℝ,
    Filter.Eventually (fun n : ℕ => (n : ℝ) ^ c < (Erdos1183.F n : ℝ)) Filter.atTop

/-- Upper bound: `F n` is eventually below every exponential `(1 + eps) ^ n`, `eps > 0`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Eventually (fun n : ℕ => (Erdos1183.F n : ℝ) < (1 + ε) ^ n) Filter.atTop
end OMA.R_Erdos1183_erdos_1183_parts_iii_R1
end
-- STEP Erdos1183.erdos_1183.parts.iii.R1.H1
example : OMA.R_Erdos1183_erdos_1183_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos1183_erdos_1183_parts_iii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1183.erdos_1183.parts.iii.R1.H1
-- STEP Erdos1183.erdos_1183.parts.iii.R1.H2
example : OMA.R_Erdos1183_erdos_1183_parts_iii_R1.H2 := by
  unfold OMA.R_Erdos1183_erdos_1183_parts_iii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1183.erdos_1183.parts.iii.R1.H2
-- END Erdos1183.erdos_1183.parts.iii.R1

-- BEGIN Erdos1184.erdos_1184.R1
section

-- Reduction Erdos1184.erdos_1184.R1 of Erdős Problem 1184
-- Credit: @Oceanswave

/-!
# Uniform `(δ, K)` Dickman-Density Reduction of Erdős Problem 1184

Reduces Erdős Problem 1184
(`∀ ρ, IsDickman ρ → ∀ α > 1, ∀ n : ℕ → ℕ, log (n k) / log k → α → (f (n k) k : ℝ) / k → 1 - ρ α`)
into two exact, lossless components:
1. `H1`: **Sequence-Specialization & Rational-Precision `Tendsto` Bridge** — specializes a uniform
   `(1 / d, K)` bound on `(Erdos1184.f n k : ℝ) / k` to any sequence `n : ℕ → ℕ` satisfying
   `log (n k) / log k → α`, lifting rational precision `1 / m` into full convergence
   `Tendsto (fun k => (Erdos1184.f (n k) k : ℝ) / k) atTop (𝓝 (1 - ρ α))`.
2. `H2`: **Sequence-Free Uniform `(d, K)` Dickman-Density Core** — eliminates the arbitrary
   function quantifier `∀ n : ℕ → ℕ` and both `Filter.Tendsto` statements completely: for every
   Dickman function `ρ`, every `α > 1`, and every `m ≥ 1`, there exist `d ≥ 1` and `K` such that
   whenever `k ≥ K` and `|log n / log k - α| < 1 / d`, we have `|f n k / k - (1 - ρ α)| ≤ 1 / m`.
-/

namespace OMA.R_Erdos1184_erdos_1184_R1

open Filter
open scoped Topology

/-- Sequence-specialization and rational-precision `Tendsto` bridge: the sequence-free uniform
`(1 / d, K)` Dickman-density bound implies `Erdos1184.erdos_1184`. -/
def H1 : Prop :=
  (∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ α : ℝ, 1 < α → ∀ m : ℕ, 1 ≤ m →
    ∃ d K : ℕ, 1 ≤ d ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |Real.log (n : ℝ) / Real.log (k : ℝ) - α| < 1 / (d : ℝ) →
      |(Erdos1184.f n k : ℝ) / (k : ℝ) - (1 - ρ α)| ≤ 1 / (m : ℝ)) →
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ α : ℝ, 1 < α → ∀ n : ℕ → ℕ,
    Tendsto (fun k : ℕ => Real.log (n k) / Real.log k) atTop (𝓝 α) →
      Tendsto (fun k : ℕ => (Erdos1184.f (n k) k : ℝ) / k) atTop (𝓝 (1 - ρ α))

/-- Sequence-free uniform `(d, K)` Dickman-density core: for every Dickman function `ρ`, every
`α > 1`, and every `m ≥ 1`, there exist `d ≥ 1` and `K` such that for all `k ≥ K` and `n : ℕ`
with `|Real.log n / Real.log k - α| < 1 / d`, we have `|(f n k : ℝ) / k - (1 - ρ α)| ≤ 1 / m`. -/
def H2 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ α : ℝ, 1 < α → ∀ m : ℕ, 1 ≤ m →
    ∃ d K : ℕ, 1 ≤ d ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |Real.log (n : ℝ) / Real.log (k : ℝ) - α| < 1 / (d : ℝ) →
      |(Erdos1184.f n k : ℝ) / (k : ℝ) - (1 - ρ α)| ≤ 1 / (m : ℝ)
end OMA.R_Erdos1184_erdos_1184_R1
end
-- STEP Erdos1184.erdos_1184.R1.H1
example : OMA.R_Erdos1184_erdos_1184_R1.H1 := by
  unfold OMA.R_Erdos1184_erdos_1184_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1184.erdos_1184.R1.H1
-- END Erdos1184.erdos_1184.R1

-- BEGIN Erdos1186.erdos_1186.variants.prs_bounds.R1
section

/-!
Use the twelve-block coloring for the upper bound and bound the mixed
pairs for the lower bound, as in Theorems 4 and 5 of Parrilo, Robertson,
and Saracino, arXiv:math/0609532. At sizes 1096q every coarse block has
even width. The lower estimate retains the errors of order n.
-/

-- Credit: @dk8827

open Finset Filter Erdos1186
open scoped BigOperators Classical

namespace OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1

/-- The finite count for the twelve-block coloring. -/
def H1 : Prop :=
  ∀ q : ℕ, 0 < q →
    let c := fun x : ℕ =>
      let b := (x - 1) / (2 * q)
      b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) ||
      (514 ≤ b && b < 520)
    monoCount 3 (1096 * q) c ≤ 64116 * q ^ 2

/-- The mixed-pair inequality from the 128-block certificate. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c : ℕ → Bool),
    let X := ((Icc 1 n ×ˢ Icc 1 n).filter
      (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)).card
    (X : ℝ) ≤ (4469 / 16384 : ℝ) * (n : ℝ) ^ 2 + C * n

/-- Count ordered progressions by their three mixed pairs, and bound
oppositely colored endpoints of equal parity. -/
def H3 : Prop :=
  ∀ (n : ℕ) (c : ℕ → Bool),
    let X := ((Icc 1 n ×ˢ Icc 1 n).filter
      (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)).card
    (n : ℝ) ^ 2 / 2 ≤
      2 * (monoCount 3 n c : ℝ) + n + X + ((n : ℝ) + 1) ^ 2 / 8

private theorem mono_le_sq (n k : ℕ) (c : ℕ → Bool) : monoCount k n c ≤ n ^ 2 := by
  unfold monoCount
  have h := card_filter_le (s := Icc 1 n ×ˢ Icc 1 n)
    (fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1)
  simpa only [card_product, Nat.card_Icc, Nat.add_sub_cancel, pow_two] using h
end OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1
end
-- STEP Erdos1186.erdos_1186.variants.prs_bounds.R1.H1
example : OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.H1 := by
  unfold OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1186.erdos_1186.variants.prs_bounds.R1.H1
-- STEP Erdos1186.erdos_1186.variants.prs_bounds.R1.H2
example : OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.H2 := by
  unfold OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1186.erdos_1186.variants.prs_bounds.R1.H2
-- STEP Erdos1186.erdos_1186.variants.prs_bounds.R1.H3
example : OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.H3 := by
  unfold OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1186.erdos_1186.variants.prs_bounds.R1.H3
-- END Erdos1186.erdos_1186.variants.prs_bounds.R1

-- BEGIN Erdos1189.erdos_1189.variants.bbmst.R1
section

namespace OMA.R_Erdos1189_erdos_1189_variants_bbmst_R1
open Finset Set Filter Erdos1189

/-- The upper bound of the BBMST enumeration theorem, counting all normalized minimal families. -/
def H1 : Prop :=
  let families := fun k : ℕ => {A : Finset (ℕ × ℤ) | ((∀ p ∈ A, 1 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < (p.1:ℤ)) ∧
  (∀ z : ℤ, ∃ p ∈ A, z ≡ p.2 [ZMOD p.1]) ∧
  ∀ p ∈ A, ∃ z : ℤ, z ≡ p.2 [ZMOD p.1] ∧
    ∀ q ∈ A, q ≠ p → ¬ z ≡ q.2 [ZMOD q.1]) ∧ A.card=k}
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ((families k).ncard : ℝ) ≤ Real.exp ((4 * Real.sqrt bbmstTau / 3 + ε) * ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log k)))

/-- There are only finitely many normalized minimal families with a fixed number of classes. -/
def H2 : Prop :=
  ∀ k : ℕ, ({A : Finset (ℕ × ℤ) | ((∀ p ∈ A, 1 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < (p.1:ℤ)) ∧
  (∀ z : ℤ, ∃ p ∈ A, z ≡ p.2 [ZMOD p.1]) ∧
  ∀ p ∈ A, ∃ z : ℤ, z ≡ p.2 [ZMOD p.1] ∧
    ∀ q ∈ A, q ≠ p → ¬ z ≡ q.2 [ZMOD q.1]) ∧ A.card=k}).Finite

theorem normalized_family {M : Finset ℕ} (irr : IsIrreducibleCoveringSet M) :
    ∃ A : Finset (ℕ × ℤ), ((∀ p ∈ A, 1 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < (p.1:ℤ)) ∧
  (∀ z : ℤ, ∃ p ∈ A, z ≡ p.2 [ZMOD p.1]) ∧
  ∀ p ∈ A, ∃ z : ℤ, z ≡ p.2 [ZMOD p.1] ∧
    ∀ q ∈ A, q ≠ p → ¬ z ≡ q.2 [ZMOD q.1]) ∧ A.card = M.card ∧ A.image Prod.fst = M := by
  obtain ⟨⟨mods,a,cover⟩,minimal⟩ := irr
  let f (m : ℕ) : ℕ × ℤ := (m, a m % (m:ℤ))
  have fi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  refine ⟨M.image f,⟨?_,?_,?_⟩,card_image_of_injective _ fi,?_⟩
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    have pos : 0 < (m:ℤ) := by exact_mod_cast (Nat.zero_lt_of_lt (mods m hm))
    exact ⟨mods m hm,Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  · intro z
    obtain ⟨m,hm,cong⟩ := cover z
    exact ⟨f m,mem_image_of_mem _ hm,cong.trans (Int.mod_modEq _ _).symm⟩
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    have missing : ¬ ∀ z : ℤ, ∃ j ∈ M.erase m, z ≡ a j [ZMOD j] := by
      intro h
      exact minimal _ (erase_ssubset hm) ⟨fun j hj => mods j (mem_of_mem_erase hj),a,h⟩
    obtain ⟨z,hz⟩ := Classical.not_forall.mp missing
    obtain ⟨j,hj,cong⟩ := cover z
    have jm : j=m := by
      by_contra ne
      exact hz ⟨j,mem_erase.mpr ⟨ne,hj⟩,cong⟩
    subst j
    refine ⟨z,cong.trans (Int.mod_modEq _ _).symm,?_⟩
    intro q hq nq matchq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact hz ⟨j,mem_erase.mpr ⟨fun h => nq (congrArg f h),hj⟩,matchq.trans (Int.mod_modEq _ _)⟩
  · ext m
    simp [Finset.image_image,f,Function.comp_def]

theorem count_transfer (k : ℕ) (fin : {A : Finset (ℕ × ℤ) | ((∀ p ∈ A, 1 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < (p.1:ℤ)) ∧
  (∀ z : ℤ, ∃ p ∈ A, z ≡ p.2 [ZMOD p.1]) ∧
  ∀ p ∈ A, ∃ z : ℤ, z ≡ p.2 [ZMOD p.1] ∧
    ∀ q ∈ A, q ≠ p → ¬ z ≡ q.2 [ZMOD q.1]) ∧ A.card=k}.Finite) :
    {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card=k}.ncard ≤
      {A : Finset (ℕ × ℤ) | ((∀ p ∈ A, 1 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < (p.1:ℤ)) ∧
  (∀ z : ℤ, ∃ p ∈ A, z ≡ p.2 [ZMOD p.1]) ∧
  ∀ p ∈ A, ∃ z : ℤ, z ≡ p.2 [ZMOD p.1] ∧
    ∀ q ∈ A, q ≠ p → ¬ z ≡ q.2 [ZMOD q.1]) ∧ A.card=k}.ncard := by
  let proj := fun A : Finset (ℕ × ℤ) => A.image Prod.fst
  apply le_trans _ (Set.ncard_image_le (f := proj) (s := _) fin)
  apply Set.ncard_le_ncard _ (fin.image proj)
  rintro M ⟨irr,sz⟩
  obtain ⟨A,h,card,eqn⟩ := normalized_family irr
  exact ⟨A,⟨h,card.trans sz⟩,eqn⟩
end OMA.R_Erdos1189_erdos_1189_variants_bbmst_R1
end
-- STEP Erdos1189.erdos_1189.variants.bbmst.R1.H2
example : OMA.R_Erdos1189_erdos_1189_variants_bbmst_R1.H2 := by
  unfold OMA.R_Erdos1189_erdos_1189_variants_bbmst_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1189.erdos_1189.variants.bbmst.R1.H2
-- END Erdos1189.erdos_1189.variants.bbmst.R1
