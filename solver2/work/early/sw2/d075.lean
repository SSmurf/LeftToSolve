import Mathlib
import FormalConjectures.ErdosProblems.«1190»
import FormalConjectures.ErdosProblems.«1191»
import FormalConjectures.ErdosProblems.«1192»
import FormalConjectures.ErdosProblems.«1201»
import FormalConjectures.ErdosProblems.«1204»
import FormalConjectures.ErdosProblems.«120»
import FormalConjectures.ErdosProblems.«12»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option maxHeartbeats 40000

-- BEGIN Erdos1190.erdos_1190.variants.upper_bound.R1
section

namespace OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1
open Filter Real Finset

private lemma shellSum {m : ℕ} (hm : 0 < m) (w : ℕ → ℝ) (a : ℕ → ℤ)
    (hcount : ∀ N ≥ m, ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ N) →
      (∀ n ∈ S, ∀ j ∈ S, n ≠ j →
        ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a j [ZMOD j]) →
      (S.card : ℝ) ≤ N * w N)
    (K : ℕ) (S : Finset ℕ) (hb : ∀ n ∈ S, m < n ∧ n ≤ 2 ^ K * m)
    (hd : ∀ n ∈ S, ∀ j ∈ S, n ≠ j →
      ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a j [ZMOD j]) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ ∑ k ∈ range K, 2 * w (2 ^ (k+1) * m) := by
  classical
  induction K generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.2 fun n hn => by
      have := hb n hn
      simp at this
      omega
    simp [he]
  | succ k ih =>
    let A := 2 ^ k * m
    have hA : 0 < A := Nat.mul_pos (pow_pos (by decide) k) hm
    have hmA : m ≤ A := Nat.le_mul_of_pos_left _ (pow_pos (by decide) k)
    have hEnd : 2 ^ (k + 1) * m = 2 * A := by dsimp [A]; ring
    let L := S.filter (fun n => n ≤ A)
    let U := S.filter (fun n => ¬n ≤ A)
    have hL : L ⊆ S := filter_subset _ _
    have hU : U ⊆ S := filter_subset _ _
    have hl := ih L (fun n hn => ⟨(hb n (hL hn)).1, (mem_filter.1 hn).2⟩)
      (fun n hn j hj => hd n (hL hn) j (hL hj))
    have hc := hcount (2*A) (by omega) U
      (fun n hn => ⟨by have := (hb n (hU hn)).1; omega, hEnd ▸ (hb n (hU hn)).2⟩)
      (fun n hn j hj => hd n (hU hn) j (hU hj))
    have hpos : 0 < (A : ℝ) := by exact_mod_cast hA
    have hu : (∑ n ∈ U, (n : ℝ)⁻¹) ≤ 2 * w (2 * A) := by
      calc
        _ ≤ ∑ _n ∈ U, (A : ℝ)⁻¹ := by
          apply sum_le_sum
          intro n hn
          have h : A < n := Nat.lt_of_not_ge (mem_filter.1 hn).2
          exact inv_anti₀ hpos (by exact_mod_cast h.le)
        _ = (U.card : ℝ) / A := by simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply (div_le_iff₀ hpos).2
          push_cast at hc
          linarith only [hc]
    rw [← sum_filter_add_sum_filter_not S (fun n => n ≤ A), sum_range_succ, hEnd]
    exact add_le_add hl hu

/-- The BFV upper count for finite systems below a common cutoff. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (a : ℕ → ℤ),
    (∀ n ∈ S, 0 < n ∧ n ≤ N) →
    (∀ n ∈ S, ∀ j ∈ S, n ≠ j →
      ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a j [ZMOD j]) →
    (S.card : ℝ) ≤ N * scaleL N ^ (-(sqrt 3 / 2) + δ)

/-- The scale absorbs the dyadic summation after an arbitrarily small loss. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ᶠ m : ℕ in atTop, ∃ B : ℝ,
    B < scaleL m ^ (-(sqrt 3 / 2) + δ) ∧ ∀ K : ℕ,
      (∑ k ∈ range K, 2 * scaleL (2 ^ (k + 1) * m) ^ (-(sqrt 3 / 2) + δ / 2)) ≤ B
end OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1
end
-- STEP Erdos1190.erdos_1190.variants.upper_bound.R1.H2
example : OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1.H2 := by
  unfold OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1190.erdos_1190.variants.upper_bound.R1.H2
-- END Erdos1190.erdos_1190.variants.upper_bound.R1

-- BEGIN Erdos1190.erdos_1190.variants.upper_bound.R1.H1.R1
section

/-! The regularity conditions follow the pruning argument of de la Bretèche, Ford and
Vandehey and the presentation of Pawan Sasanka Ammanamanchi and collaborators in
Erdos/P202/Proof.lean, Shashi456/erdos-formalizations, commit 286f856. -/

namespace OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1_H1_R1
open Real Finset Filter

/-- A system above the critical size has a large subfamily with a fixed number
of prime factors, controlled factorization exponents and distinct radicals. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (a : ℕ → ℤ),
    (∀ n ∈ S, 0 < n ∧ n ≤ N) →
    (∀ n ∈ S, ∀ j ∈ S, n ≠ j →
      ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a j [ZMOD j]) →
    N * scaleL N ^ (-1 : ℝ) ≤ (S.card : ℝ) →
    ∃ (T : Finset ℕ) (K : ℕ), T ⊆ S ∧
      (S.card : ℝ) * scaleL N ^ (-ε) ≤ (T.card : ℝ) ∧
      1 ≤ K ∧ (K : ℝ) ≤ 3 * sqrt (log N / log (log N)) ∧
      (∀ q ∈ T, N * scaleL N ^ (-2 : ℝ) ≤ (q : ℝ) ∧
        ((∏ p ∈ q.primeFactors, q.factorization p : ℕ) : ℝ) ≤ exp (sqrt (log N)) ∧
        q.primeFactors.card = K) ∧
      (∀ q ∈ T, ∀ r ∈ T, (∏ p ∈ q.primeFactors, p) = (∏ p ∈ r.primeFactors, p) → q = r)

/-- Counting bound restricted to the regular families produced by pruning. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (T : Finset ℕ) (a : ℕ → ℤ) (K : ℕ),
    (∀ n ∈ T, 0 < n ∧ n ≤ N) →
    (∀ n ∈ T, ∀ j ∈ T, n ≠ j →
      ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a j [ZMOD j]) →
    (1 ≤ K ∧ (K : ℝ) ≤ 3 * sqrt (log N / log (log N)) ∧
      (∀ q ∈ T, N * scaleL N ^ (-2 : ℝ) ≤ (q : ℝ) ∧
        ((∏ p ∈ q.primeFactors, q.factorization p : ℕ) : ℝ) ≤ exp (sqrt (log N)) ∧
        q.primeFactors.card = K) ∧
      (∀ q ∈ T, ∀ r ∈ T, (∏ p ∈ q.primeFactors, p) = (∏ p ∈ r.primeFactors, p) → q = r)) →
    (T.card : ℝ) ≤ N * scaleL N ^ (-(sqrt 3 / 2) + ε)
end OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1_H1_R1
end
-- STEP Erdos1190.erdos_1190.variants.upper_bound.R1.H1.R1.H1
example : OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1190.erdos_1190.variants.upper_bound.R1.H1.R1.H1
-- STEP Erdos1190.erdos_1190.variants.upper_bound.R1.H1.R1.H2
example : OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1190_erdos_1190_variants_upper_bound_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1190.erdos_1190.variants.upper_bound.R1.H1.R1.H2
-- END Erdos1190.erdos_1190.variants.upper_bound.R1.H1.R1

-- BEGIN Erdos1191.erdos_1191.parts.i.R3
section

-- Reduction Erdos1191.erdos_1191.parts.i.R3 of Erdős Problem 1191 — i
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A threshold-doubling (density decrement) reduction of Erdős Problem 1191 (i)

Write `c_j(S) = |S ∩ [1, 2^j]|` for a finite Sidon set `S`, and say that the threshold
`a` is *attainable* if for every `J` there is a horizon `K ≥ J` such that every Sidon
`S ⊆ [1, 2^K]` has a scale `j ∈ [J, K]` with `a * c_j ^ 2 * j ≤ 512 * 2 ^ j`.

* `H1` (base, the classical Erdős block bound in finite dyadic form): in every exponent
  window `[R, 2R]` with `R ≥ 16` some scale has `c_k ^ 2 * k ≤ 512 * 2 ^ k`. This makes
  the threshold `1` attainable.
* `H2` (decrement step): attainable thresholds are closed under doubling.

Iterating `H2` makes every threshold `2 ^ n` attainable; together with the finite-to-infinite
transfer below this gives liminf zero. Both hypotheses are consequences of the target.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R3

open Filter
open Set

theorem liminf_ofReal_zero_of_frequently {u : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ x in atTop, u x ≤ ε) :
    liminf (fun x ↦ ENNReal.ofReal (u x)) atTop = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  apply Filter.liminf_le_of_frequently_le'
  refine (h ε (by exact_mod_cast hε)).mono fun x hx => ?_
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using hx)

theorem normalised_le_of_sq_le {n x : ℕ} {ε : ℝ} (hε : 0 < ε) (hx : 1 ≤ x)
    (h : (n : ℝ) ^ 2 * Real.log x ≤ ε ^ 2 * x) :
    (n : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ) ≤ ε := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_mul_eq_mul_div,
    div_le_iff₀ (Real.sqrt_pos.2 hx0)]
  have h1 : (n : ℝ) * Real.sqrt (Real.log x) = Real.sqrt ((n : ℝ) ^ 2 * Real.log x) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
  have h2 : ε * Real.sqrt x = Real.sqrt (ε ^ 2 * x) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le]
  rw [h1, h2]
  exact Real.sqrt_le_sqrt h

theorem prefix_filter_card (S : Finset ℕ) (hS : ∀ a ∈ S, 1 ≤ a) (x : ℕ) :
    (S.filter (· ≤ x)).card = ((S : Set ℕ) ∩ Icc 1 x).ncard := by
  have h : (↑(S.filter (· ≤ x)) : Set ℕ) = (S : Set ℕ) ∩ Icc 1 x := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_Icc]
    exact ⟨fun ha => ⟨ha.1, hS a ha.1, ha.2⟩, fun ha => ⟨ha.1, ha.2.2⟩⟩
  rw [← h, ncard_coe_finset]

/-- The finite dyadic obstruction suffices for the squared critical density bound. -/
theorem core_sq_from_finite_obstruction
    (h : ∀ d J : ℕ, 0 < d → ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
        ∃ j ∈ Finset.Icc J K, d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ 2 ^ j)
    (A : Set ℕ) (hS : IsSidon A) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ x : ℕ, N ≤ x ∧ 1 ≤ x ∧
      ((A ∩ Icc 1 x).ncard : ℝ) ^ 2 * Real.log x ≤ ε ^ 2 * x := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hεsq : 0 < ε ^ 2 := by positivity
  obtain ⟨d, hd⟩ := exists_nat_ge (Real.log 2 / ε ^ 2)
  have hdpos : 0 < d := by
    exact_mod_cast (div_pos hlog hεsq).trans_le hd
  have hdlog : Real.log 2 ≤ (d : ℝ) * ε ^ 2 := (div_le_iff₀ hεsq).mp hd
  obtain ⟨K, _, hK⟩ := h d N hdpos
  have hfin : (A ∩ Icc 1 (2 ^ K)).Finite :=
    (finite_Icc _ _).subset inter_subset_right
  let S := hfin.toFinset
  have hcoe : (S : Set ℕ) = A ∩ Icc 1 (2 ^ K) := hfin.coe_toFinset
  have hsub : (S : Set ℕ) ⊆ Icc 1 (2 ^ K) := hcoe ▸ inter_subset_right
  have hsid : IsSidon (S : Set ℕ) := by
    rw [hcoe]
    intro a ha b hb c hc e he heq
    exact hS a ha.1 b hb.1 c hc.1 e he.1 heq
  obtain ⟨j, hj, hjcount⟩ := hK S hsub hsid
  obtain ⟨hNj, hjK⟩ := Finset.mem_Icc.mp hj
  have hpow : (2 : ℕ) ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hjK
  rw [prefix_filter_card S (fun a ha => (hsub ha).1), hcoe, inter_assoc,
    inter_eq_right.mpr (Icc_subset_Icc_right hpow)] at hjcount
  let m : ℝ := (A ∩ Icc 1 (2 ^ j)).ncard
  have hcount : (d : ℝ) * m ^ 2 * (j : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
    dsimp [m]
    exact_mod_cast hjcount
  refine ⟨2 ^ j, hNj.trans Nat.lt_two_pow_self.le, Nat.succ_le_of_lt (by positivity), ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  change m ^ 2 * ((j : ℝ) * Real.log 2) ≤ ε ^ 2 * (2 : ℝ) ^ j
  calc
    _ ≤ m ^ 2 * ((j : ℝ) * ((d : ℝ) * ε ^ 2)) := by gcongr
    _ = ε ^ 2 * ((d : ℝ) * m ^ 2 * (j : ℝ)) := by ring
    _ ≤ ε ^ 2 * (2 : ℝ) ^ j := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) hεsq.le

/-- Base: the Erdős block bound in finite dyadic form. -/
def H1 : Prop :=
  ∀ (R : ℕ) (S : Finset ℕ), 16 ≤ R → (↑S : Set ℕ) ⊆ Set.Icc 1 (2 ^ (2 * R)) →
    IsSidon (↑S : Set ℕ) →
      ∃ k ∈ Set.Icc R (2 * R), (S.filter (· ≤ 2 ^ k)).card ^ 2 * k ≤ 512 * 2 ^ k

/-- Decrement step: if the dyadic threshold `a` is attainable at arbitrarily late scales
uniformly over finite Sidon sets, then so is `2 * a`. -/
def H2 : Prop :=
  ∀ a : ℕ,
    (∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
        ∃ j ∈ Finset.Icc J K, a * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ 512 * 2 ^ j) →
    (∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
        ∃ j ∈ Finset.Icc J K, (2 * a) * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ 512 * 2 ^ j)
end OMA.R_Erdos1191_erdos_1191_parts_i_R3
end
-- STEP Erdos1191.erdos_1191.parts.i.R3.H1
example : OMA.R_Erdos1191_erdos_1191_parts_i_R3.H1 := by
  unfold OMA.R_Erdos1191_erdos_1191_parts_i_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1191.erdos_1191.parts.i.R3.H1
-- END Erdos1191.erdos_1191.parts.i.R3

-- BEGIN Erdos1191.erdos_1191.parts.i.R3.H2.R2
section

-- Reduction Erdos1191.erdos_1191.parts.i.R3.H2.R2 of the threshold-doubling step.
-- Credit: @ellisjr
--
-- At H = 2^(4*n), take the fixed early window (2^(5*n),2^(6*n)].
-- Classify positive short pairs by the lower mark's dyadic band.  M/(n*H)
-- is the normalized sum with per-band cap 1/n. An extra singleton band at
-- the upper endpoint can never own a positive pair.
--
-- The first step is a local geometric estimate. The second asks for a low
-- capped count, with a lower density assumption only at multiples of four.
-- arithmetic_of_doubling proves that the exact parent implies the second
-- step. Hence its fixed-window conclusion introduces no stronger conjecture.

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2

/-- A Sidon prefix above the critical lower bound on the early window
forces short-pair mass in a positive proportion of its lower bands. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ∃ t N : ℕ, 0 < t ∧ 0 < N ∧
    ∀ n : ℕ, N ≤ n → ∀ S : Finset ℕ, IsSidon (S : Set ℕ) →
    (∀ j ∈ Finset.Icc (5*n) (6*n),
      512*2^j < (2*a)*(S.filter (· ≤ 2^j)).card^2*j) →
      let h := 2^(4*n)
      let W := S.filter (fun a => 2^(5*n) < a ∧ a ≤ 2^(6*n))
      let M := ∑ r ∈ Finset.range n, min h (n *
        ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 < p.1+h ∧
          2^(5*n+r) ≤ p.1 ∧ p.1 < 2^(5*n+r+1))).card)
      n*h < t*M

/-- For an attainable threshold, a Sidon prefix remaining large on the
four-exponent grid has a late early window with small capped pair mass. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a →
    (∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2^K) → IsSidon (S : Set ℕ) →
      ∃ j ∈ Finset.Icc J K, a*(S.filter (· ≤ 2^j)).card^2*j ≤ 512*2^j) →
    ∀ t J N : ℕ, 0 < t → ∃ K ≥ J, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2^K) → IsSidon (S : Set ℕ) →
    (∀ r : ℕ, J ≤ 4*r → 4*r ≤ K →
      512*2^(4*r) < (2*a)*(S.filter (· ≤ 2^(4*r))).card^2*(4*r)) →
    ∃ n : ℕ, N ≤ n ∧ J ≤ 5*n ∧ 6*n ≤ K ∧
      let h := 2^(4*n)
      let W := S.filter (fun a => 2^(5*n) < a ∧ a ≤ 2^(6*n))
      let M := ∑ r ∈ Finset.range n, min h (n *
        ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 < p.1+h ∧
          2^(5*n+r) ≤ p.1 ∧ p.1 < 2^(5*n+r+1))).card)
      t*M ≤ n*h
end OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2
end
-- STEP Erdos1191.erdos_1191.parts.i.R3.H2.R2.H1
example : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1191.erdos_1191.parts.i.R3.H2.R2.H1
-- END Erdos1191.erdos_1191.parts.i.R3.H2.R2

-- BEGIN Erdos1192.erdos_1192.R1
section

-- Reduction Erdos1192.erdos_1192.R1 of Erdős Problem 1192
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch: split by the order r of the basis. Different r are unrelated (a basis of order 2 with
-- a small second moment says nothing about order 3, and conversely), so the split is genuine.
--   H1: r = 2. Known: Ruzsa (1990); stated exactly as upstream variants.ruzsa.
--   H2: every r ≥ 3. This is the open part.
-- main: case split on r = 2 or r ≥ 3. No computer search was used.

namespace OMA.R_Erdos1192_erdos_1192_R1

open Erdos1192 Filter Finset

def H1 : Prop :=
  ∃ A : Set ℕ,
    (∀ᶠ n in atTop, f_r A 2 n > 0) ∧
    (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A 2 n : ℝ) ^ 2) =O[atTop]
      (fun (x : ℕ) ↦ (x : ℝ))

def H2 : Prop :=
  ∀ r ≥ 3, ∃ A : Set ℕ,
    (∀ᶠ n in atTop, f_r A r n > 0) ∧
    (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
      (fun (x : ℕ) ↦ (x : ℝ))
end OMA.R_Erdos1192_erdos_1192_R1
end
-- STEP Erdos1192.erdos_1192.R1.H1
example : OMA.R_Erdos1192_erdos_1192_R1.H1 := by
  unfold OMA.R_Erdos1192_erdos_1192_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1192.erdos_1192.R1.H1
-- END Erdos1192.erdos_1192.R1

-- BEGIN Erdos12.erdos_12.parts.iii.R1
section

-- Reduction Erdos12.erdos_12.parts.iii.R1 of Erdős Problem 12 (part iii)
-- Credit: @Oceanswave

/-!
# Dyadic-Shell Reciprocal Summability Reduction of Erdős Problem 12 (part iii)

Reduces Erdős Problem 12 (part iii) (every infinite set `A` with no `a ∣ b + c`, `a < b < c` has
`∑_{n ∈ A} 1 / n < ∞`) into its exact dyadic-shell summability criterion:
1. `H1`: **Dyadic-Shell Reciprocal Summability Criterion** — for any `A : Set ℕ`, summability of
   `k ↦ |A ∩ [2^k, 2^(k+1))| / 2^k` implies `Summable (fun n : A => (1 / n : ℝ))`.
2. `H2`: **Dyadic-Shell Decay for Good Sets** — every `Erdos12.IsGood A` satisfies
   `Summable (fun k => |A ∩ [2^k, 2^(k+1))| / 2^k)`.
-/

namespace OMA.R_Erdos12_erdos_12_parts_iii_R1

open scoped Classical

/-- Dyadic-shell reciprocal summability criterion: summability of `|A ∩ [2^k, 2^(k+1))| / 2^k`
over `k : ℕ` implies `Summable (fun n : A => (1 / n : ℝ))`. -/
def H1 : Prop :=
  ∀ A : Set ℕ,
    Summable (fun k : ℕ =>
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ)) →
    Summable (fun n : A => (1 / (n : ℝ)))

/-- Dyadic-shell decay for good sets: every infinite `A` with no distinct `a < b, c` in `A`
satisfying `a ∣ b + c` has summable dyadic densities `|A ∩ [2^k, 2^(k+1))| / 2^k`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, Erdos12.IsGood A →
    Summable (fun k : ℕ =>
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ))
end OMA.R_Erdos12_erdos_12_parts_iii_R1
end
-- STEP Erdos12.erdos_12.parts.iii.R1.H1
example : OMA.R_Erdos12_erdos_12_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos12_erdos_12_parts_iii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos12.erdos_12.parts.iii.R1.H1
-- END Erdos12.erdos_12.parts.iii.R1

-- BEGIN Erdos120.erdos_120.R1
section

/-!
Reduction Erdos120.erdos_120.R1 of Erdős Problem 120 (Erdős similarity problem).
Credit: @sntntHb

Sketch. Every infinite set reduces to a strictly decreasing positive null sequence
(the standard reduction stated on erdosproblems.com/120; @bmountain also formalized it
locally in site notes 26631 and 28298 without submitting it; this file is written independently):
* the property is monotone (a superset of a good set is good) and invariant under
  nonconstant affine maps;
* an unbounded set is good with E = [0,1] (an affine copy of an unbounded set is unbounded);
* a bounded infinite set contains a strictly monotone sequence (exists_increasing_or_nonincreasing_subseq),
  which converges to its sup or inf; after x ↦ ±(x − L) it becomes a strictly decreasing
  positive null sequence.
The null sequences are then split by the consecutive ratio a(n+1)/a(n):
* H1: ratio → 1, the known theorem of Falconer (1984), also Eigen (1985); not in Mathlib;
* H2: ratio does not tend to 1. Open in general (geometric sequences such as 2^(-n) were
  reported settled in 2026, but arbitrary fast-decaying sequences remain open).
No computer search was used.
-/

open Filter Topology MeasureTheory Erdos120

namespace OMA.R_Erdos120_erdos_120_R1

/-- Falconer 1984: slowly decaying null sequences are not universal. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) → Erdos120For (Set.range a)

/-- The open core: null sequences whose consecutive ratio does not tend to 1. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) → Erdos120For (Set.range a)

lemma good_mono {A B : Set ℝ} (h : B ⊆ A) (hB : Erdos120For B) : Erdos120For A := by
  obtain ⟨E, hE, hv, hno⟩ := hB
  exact ⟨E, hE, hv, fun a b ha hsub => hno a b ha ((Set.image_mono h).trans hsub)⟩

lemma good_affine {A : Set ℝ} (c d : ℝ) (hc : c ≠ 0) (hA : Erdos120For A) :
    Erdos120For ((fun x => c * x + d) '' A) := by
  obtain ⟨E, hE, hv, hno⟩ := hA
  refine ⟨E, hE, hv, fun a b ha hsub => ?_⟩
  apply hno (a * c) (a * d + b) (mul_ne_zero ha hc)
  have : (fun x => (a * c) * x + (a * d + b)) '' A =
      (fun x => a * x + b) '' ((fun x => c * x + d) '' A) := by
    rw [Set.image_image]; congr 1; funext x; ring
  rw [this]; exact hsub

lemma good_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) : Erdos120For A := by
  refine ⟨Set.Icc 0 1, measurableSet_Icc, by simp [Real.volume_Icc], fun a b ha hsub => hA ?_⟩
  have hK : IsCompact ((fun y => (y - b) / a) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (by fun_prop)
  refine hK.isBounded.subset ?_
  intro x hx
  refine ⟨a * x + b, hsub ⟨x, hx, rfl⟩, ?_⟩
  field_simp
  ring

lemma good_null (h1 : H1) (h2 : H2) (a : ℕ → ℝ) (ha : StrictAnti a) (hpos : ∀ n, 0 < a n)
    (hlim : Tendsto a atTop (𝓝 0)) : Erdos120For (Set.range a) := by
  by_cases hr : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1)
  · exact h1 a ha hpos hlim hr
  · exact h2 a ha hpos hlim hr
end OMA.R_Erdos120_erdos_120_R1
end
-- STEP Erdos120.erdos_120.R1.H1
example : OMA.R_Erdos120_erdos_120_R1.H1 := by
  unfold OMA.R_Erdos120_erdos_120_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos120.erdos_120.R1.H1
-- END Erdos120.erdos_120.R1

-- BEGIN Erdos120.erdos_120.R2
section

-- Reduction Erdos120.erdos_120.R2 of Erdős Problem 120
-- Credit: @volskew90
-- H1 is the 2026 Jiang--Xi adjacent-ratios-bounded-below case.
-- H2 is the remaining superlacunary case.

open Filter Topology MeasureTheory Erdos120

namespace OMA.R_Erdos120_erdos_120_R2

def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ a (n + 1) / a n) →
      Erdos120For (Set.range a)

def H2 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 0) → Erdos120For (Set.range a)

lemma good_mono {A B : Set ℝ} (h : B ⊆ A) (hB : Erdos120For B) : Erdos120For A := by
  obtain ⟨E, hE, hv, hno⟩ := hB
  exact ⟨E, hE, hv, fun a b ha hsub => hno a b ha ((Set.image_mono h).trans hsub)⟩

lemma good_affine {A : Set ℝ} (c d : ℝ) (hc : c ≠ 0) (hA : Erdos120For A) :
    Erdos120For ((fun x => c * x + d) '' A) := by
  obtain ⟨E, hE, hv, hno⟩ := hA
  refine ⟨E, hE, hv, fun a b ha hsub => ?_⟩
  apply hno (a * c) (a * d + b) (mul_ne_zero ha hc)
  have himage : (fun x => (a * c) * x + (a * d + b)) '' A =
      (fun x => a * x + b) '' ((fun x => c * x + d) '' A) := by
    rw [Set.image_image]
    congr 1
    funext x
    ring
  rw [himage]
  exact hsub

lemma good_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) : Erdos120For A := by
  refine ⟨Set.Icc 0 1, measurableSet_Icc, by simp [Real.volume_Icc], fun a b ha hsub => hA ?_⟩
  have hK : IsCompact ((fun y => (y - b) / a) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (by fun_prop)
  refine hK.isBounded.subset ?_
  intro x hx
  refine ⟨a * x + b, hsub ⟨x, hx, rfl⟩, ?_⟩
  field_simp
  ring

lemma good_of_no_eventual_lower_ratio (hsuper : H2) (a : ℕ → ℝ) (ha : StrictAnti a)
    (hpos : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0))
    (hbelow : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ a (n + 1) / a n) :
    Erdos120For (Set.range a) := by
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, a (n + 1) / a n < ε := by
    intro ε hε N
    by_contra h
    push_neg at h
    exact hbelow ⟨ε, hε, eventually_atTop.2 ⟨N, h⟩⟩
  choose f hf using fun (k N : ℕ) => hsmall ((1 / 2 : ℝ) ^ k) (by positivity) N
  let n : ℕ → ℕ := fun k => Nat.rec (f 0 0) (fun j prev => f (j + 1) (prev + 1)) k
  have hn_succ (k : ℕ) : n (k + 1) = f (k + 1) (n k + 1) := rfl
  have hnstep (k : ℕ) : n k + 1 ≤ n (k + 1) := by
    rw [hn_succ]
    exact (hf (k + 1) (n k + 1)).1
  have hnmono : StrictMono n :=
    strictMono_nat_of_lt_succ fun k => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnstep k)
  have hnratio (k : ℕ) : a (n k + 1) / a (n k) < (1 / 2 : ℝ) ^ k := by
    cases k with
    | zero => exact (hf 0 0).2
    | succ k =>
      rw [hn_succ]
      exact (hf (k + 1) (n k + 1)).2
  let b : ℕ → ℝ := fun k => a (n k)
  have hbanti : StrictAnti b := fun i j hij => ha (hnmono hij)
  have hbpos : ∀ k, 0 < b k := fun k => hpos (n k)
  have hblim : Tendsto b atTop (𝓝 0) := hlim.comp hnmono.tendsto_atTop
  have hbratio (k : ℕ) : b (k + 1) / b k < (1 / 2 : ℝ) ^ k := by
    have hnum : b (k + 1) ≤ a (n k + 1) := ha.antitone (hnstep k)
    have hden : 0 < b k := hbpos k
    exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hden).2 hnum) (hnratio k)
  have hbrlim : Tendsto (fun k => b (k + 1) / b k) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => div_nonneg (hbpos (k + 1)).le (hbpos k).le)
      (fun k => (hbratio k).le)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply good_mono (A := Set.range a) (B := Set.range b)
  · rintro x ⟨k, rfl⟩
    exact ⟨n k, rfl⟩
  · exact hsuper b hbanti hbpos hblim hbrlim

lemma good_null (hlow : H1) (hsuper : H2) (a : ℕ → ℝ) (ha : StrictAnti a)
    (hpos : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0)) : Erdos120For (Set.range a) := by
  by_cases hbelow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ a (n + 1) / a n
  · exact hlow a ha hpos hlim hbelow
  · exact good_of_no_eventual_lower_ratio hsuper a ha hpos hlim hbelow
end OMA.R_Erdos120_erdos_120_R2
end
-- STEP Erdos120.erdos_120.R2.H1
example : OMA.R_Erdos120_erdos_120_R2.H1 := by
  unfold OMA.R_Erdos120_erdos_120_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos120.erdos_120.R2.H1
-- END Erdos120.erdos_120.R2

-- BEGIN Erdos1201.erdos_1201.R1
section
/-! Erdős 1201 split at exponent one half.

Erdős proved the statement for `ε = 1 / 2`, and the set `Erdos1201Set ε k` only grows with `ε`,
so every `ε ≥ 1 / 2` follows (H1). The open part of the problem is the range `0 < ε < 1 / 2` (H2).
This is a classical case, not progress on the conjecture. -/
namespace OMA.R_Erdos1201_erdos_1201_R1
open Filter Erdos1201 Nat

open scoped Classical in
/-- Erdős's range: the statement for every `ε ≥ 1 / 2`. -/
def H1 : Prop := ∀ ε : ℝ, 1 / 2 ≤ ε → ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal)

open scoped Classical in
/-- The open range `0 < ε < 1 / 2`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal)
end OMA.R_Erdos1201_erdos_1201_R1
end
-- STEP Erdos1201.erdos_1201.R1.H1
example : OMA.R_Erdos1201_erdos_1201_R1.H1 := by
  unfold OMA.R_Erdos1201_erdos_1201_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1201.erdos_1201.R1.H1
-- END Erdos1201.erdos_1201.R1

-- BEGIN Erdos1204.erdos_1204.parts.i.R1
section

/-! The admissible prime construction is adapted from laughingbear/erdos-1204-lean
at 89bf18e8bc33, under Apache-2.0. The common translation by the Chinese
remainder theorem is from this repository’s accepted A_lower proof at
dc8eacecf739faca4d4030407ac9507d5b873c2d. The sharp interval sieve
condition and asymptotic equivalence bridge are new. -/
open Erdos1204 Finset Filter
open scoped Topology Classical

/-- Choose a common translate avoiding zero at every small prime. -/
private theorem translate_avoiding (S : Finset ℕ) (hS : IsAdmissible S) (N : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ a ∈ S, ∀ p : ℕ, p.Prime → p ≤ N → ¬p ∣ t + a := by
  classical
  let P := (range (N+1)).filter Nat.Prime
  let r (p : ℕ) : ZMod p := if h : p.Prime then (hS p h).choose else 0
  let b (p : ℕ) : ℕ := (-r p - 1).val
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset b id P
    (fun p hp => (mem_filter.mp hp).2.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).2 hpq)
  refine ⟨u + 1, by omega, ?_⟩
  intro a ha p hp hpN hd
  have : Fact p.Prime := ⟨hp⟩
  have hu' : (u : ZMod p) = -r p - 1 := by
    have h := (ZMod.natCast_eq_natCast_iff u (b p) p).2 (hu p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩))
    simpa [b] using h
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  rw [hu'] at hz
  have ha' : (a : ZMod p) = r p := by linear_combination hz
  exact (hS p hp).choose_spec a ha (by simpa [r, hp] using ha')

namespace OMA.R_Erdos1204_erdos_1204_parts_i_R1

/-- Uniform sharp upper sieve on intervals shorter than (1−ε)k log k. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ m t : ℕ,
    (m : ℝ) < (1-ε) * k * Real.log k →
      ((Icc 0 m).filter (fun a => ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ t+a)).card < k

/-- There are enough primes just above k for the upper bound construction. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    k ≤ ((Ioc k ⌊(1+ε) * k * Real.log k⌋₊).filter Nat.Prime).card

private lemma prime_packet_admissible {S : Finset ℕ} {k : ℕ} (hc : S.card = k)
    (hS : ∀ a ∈ S, k < a ∧ a.Prime) : IsAdmissible S := by
  intro q hq
  by_cases hqk : q ≤ k
  · refine ⟨0, fun a ha h0 => ?_⟩
    have he := (Nat.prime_dvd_prime_iff_eq hq (hS a ha).2).1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    have := (hS a ha).1
    omega
  · letI : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨r,hr⟩ : ∃ r : ZMod q, r ∉ S.image (fun a : ℕ => (a : ZMod q)) := by
      by_contra! hall
      have hsub : (univ : Finset (ZMod q)) ⊆ S.image (fun a : ℕ => (a : ZMod q)) := fun r _ => hall r
      have h := (card_le_card hsub).trans card_image_le
      rw [card_univ, ZMod.card, hc] at h
      omega
    exact ⟨r, fun a ha he => hr (mem_image.mpr ⟨a,ha,he⟩)⟩
end OMA.R_Erdos1204_erdos_1204_parts_i_R1
end
-- STEP Erdos1204.erdos_1204.parts.i.R1.H2
example : OMA.R_Erdos1204_erdos_1204_parts_i_R1.H2 := by
  unfold OMA.R_Erdos1204_erdos_1204_parts_i_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1204.erdos_1204.parts.i.R1.H2
-- END Erdos1204.erdos_1204.parts.i.R1

-- BEGIN Erdos1204.erdos_1204.variants.A_lower.R1
section

/-!
The finite Selberg sieve inequality and a lower bound for its denominator
give Elliott's asymptotic lower bound for admissible tuples.
-/

open Erdos1204 Filter Asymptotics
open scoped Classical BigOperators

namespace OMA.R_Erdos1204_erdos_1204_variants_A_lower_R1

/-- The finite upper-bound sieve with cutoff z, applied to admissible residues. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (N z : ℕ), IsAdmissible S → S ⊆ Finset.range N → 1 ≤ z →
    (S.card : ℝ) ≤
      (N : ℝ) / (∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / d.totient) + (z : ℝ)^2

/-- The Selberg denominator dominates a harmonic sum through z. -/
def H2 : Prop :=
  ∀ z : ℕ, 1 ≤ z →
    Real.log ((z : ℝ) + 1) ≤
      ∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / d.totient

lemma admissible_large_primes {S : Finset ℕ} {k : ℕ} (hc : S.card = k)
    (hS : ∀ q ∈ S, k < q ∧ q.Prime) : IsAdmissible S := by
  intro p hp
  by_cases hpk : p ≤ k
  · refine ⟨0, fun q hq h0 => ?_⟩
    have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have heq : p = q := (Nat.dvd_prime_two_le (hS q hq).2 hp.two_le).mp hpq
    have hnq := (hS q hq).1
    omega
  · let : NeZero p := ⟨hp.ne_zero⟩
    let T : Finset (ZMod p) := S.image Nat.cast
    have ht : T.card ≤ S.card := Finset.card_image_le
    have hu : T.card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      omega
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
    exact ⟨r, fun q hq heq => hr (Finset.mem_image.mpr ⟨q, hq, heq⟩)⟩

lemma minimum_attained (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ IsAdmissible S ∧ S ⊆ Finset.range (A k + 1) := by
  let p : ℕ → ℕ := fun j => Nat.nth Nat.Prime (k + 1 + j)
  let e : ℕ ↪ ℕ := ⟨p, fun i j h =>
    Nat.add_left_cancel ((Nat.nth_injective Nat.infinite_setOfPred_prime) h)⟩
  let S := (Finset.range k).map e
  have hc : S.card = k := by simp [S]
  have hprime : ∀ q ∈ S, k < q ∧ q.Prime := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    change k < p j ∧ (p j).Prime
    have h : k + 1 + j ≤ p j :=
      Nat.le_nth fun hfin => (Nat.infinite_setOfPred_prime.not_finite hfin).elim
    exact ⟨by omega,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  have hex : {m : ℕ | ∃ T : Finset ℕ, T.card = k ∧ IsAdmissible T ∧
      ∀ a ∈ T, a ≤ m}.Nonempty :=
    ⟨S.sup id, S, hc, admissible_large_primes hc hprime, fun a ha => Finset.le_sup (f := id) ha⟩
  obtain ⟨T, hT, hadm, hmax⟩ := Nat.sInf_mem hex
  exact ⟨T, hT, hadm, fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax a ha))⟩
end OMA.R_Erdos1204_erdos_1204_variants_A_lower_R1
end
-- STEP Erdos1204.erdos_1204.variants.A_lower.R1.H1
example : OMA.R_Erdos1204_erdos_1204_variants_A_lower_R1.H1 := by
  unfold OMA.R_Erdos1204_erdos_1204_variants_A_lower_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1204.erdos_1204.variants.A_lower.R1.H1
-- STEP Erdos1204.erdos_1204.variants.A_lower.R1.H2
example : OMA.R_Erdos1204_erdos_1204_variants_A_lower_R1.H2 := by
  unfold OMA.R_Erdos1204_erdos_1204_variants_A_lower_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1204.erdos_1204.variants.A_lower.R1.H2
-- END Erdos1204.erdos_1204.variants.A_lower.R1

-- BEGIN Erdos1204.erdos_1204.variants.A_upper.R1
section

-- Reduction Erdos1204.erdos_1204.variants.A_upper.R1 of Erdős Problem 1204 — A upper
-- Credit: @hyprspacecoyote
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Where `A(k) ≤ (1 + o(1)) k log k` comes from

Take the `k` smallest primes larger than `k`. They form an admissible set: modulo a prime `p ≤ k`
none of them is `0`, and modulo a prime `p > k` there are only `k < p` of them, so some class is
missed. They are the primes with indices `π(k), …, π(k) + k - 1`, so all of them are at most
`p_{π(k) + k}`. Two analytic inputs then give the bound:

* `H1`, the prime number theorem in the form `p_n ≤ (1 + ε) n log n` for large `n`
  (`p_n = Nat.nth Nat.Prime n`, indexed from `0`);
* `H2`, the Chebyshev-type estimate `π(k) = o(k)`.

With `N = π(k) + k ≤ (1 + δ) k`, `p_N ≤ (1 + δ) N log N ≤ (1 + δ)^3 k log k` for large `k`.
Everything except `H1` and `H2` is proved here.
-/

namespace OMA.R_Erdos1204_erdos_1204_variants_A_upper_R1

open Filter Topology

/-- The prime number theorem, upper half, for the `n`-th prime: `p_n ≤ (1 + ε) n log n`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤ (1 + ε) * n * Real.log n

/-- Chebyshev-type density zero of the primes: `π(k) ≤ δ k` for large `k`. -/
def H2 : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (Nat.primeCounting k : ℝ) ≤ δ * k

/-- The `k` primes `p_{π(k)}, …, p_{π(k)+k-1}` form an admissible set bounded by `p_{π(k)+k}`. -/
lemma A_le_nth (k : ℕ) : Erdos1204.A k ≤ Nat.nth Nat.Prime (Nat.primeCounting k + k) := by
  set m := Nat.primeCounting k with hm
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  have hbig : k < Nat.nth Nat.Prime m := by
    have h3 : k + 1 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (k + 1)) :=
      Nat.le_nth_count hinf (k + 1)
    exact h3
  set S : Finset ℕ := (Finset.range k).image (fun j => Nat.nth Nat.Prime (m + j)) with hS
  have hcard : S.card = k := by
    rw [hS, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := hmono.injective hab
      omega
  have hmemS : ∀ a ∈ S, a.Prime ∧ k < a ∧ a ≤ Nat.nth Nat.Prime (m + k) := by
    intro a ha
    rw [hS, Finset.mem_image] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [Finset.mem_range] at hj
    refine ⟨Nat.prime_nth_prime _, ?_, ?_⟩
    · exact lt_of_lt_of_le hbig (hmono.monotone (by omega))
    · exact hmono.monotone (by omega)
  apply Erdos1204.A_le hcard
  · intro p hp
    by_cases hpk : p ≤ k
    · refine ⟨0, fun a ha h0 => ?_⟩
      obtain ⟨hap, hka, -⟩ := hmemS a ha
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := (Nat.prime_dvd_prime_iff_eq hp hap).1 h0
      omega
    · push_neg at hpk
      have : Fact p.Prime := ⟨hp⟩
      have hlt : (S.image (fun a : ℕ => (a : ZMod p))).card < (Finset.univ : Finset (ZMod p)).card := by
        calc (S.image (fun a : ℕ => (a : ZMod p))).card ≤ S.card := Finset.card_image_le
          _ = k := hcard
          _ < p := hpk
          _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card]
      obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨r, fun a ha har => hr ?_⟩
      exact Finset.mem_image.2 ⟨a, ha, har⟩
  · intro a ha
    exact (hmemS a ha).2.2
end OMA.R_Erdos1204_erdos_1204_variants_A_upper_R1
end
-- STEP Erdos1204.erdos_1204.variants.A_upper.R1.H1
example : OMA.R_Erdos1204_erdos_1204_variants_A_upper_R1.H1 := by
  unfold OMA.R_Erdos1204_erdos_1204_variants_A_upper_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1204.erdos_1204.variants.A_upper.R1.H1
-- STEP Erdos1204.erdos_1204.variants.A_upper.R1.H2
example : OMA.R_Erdos1204_erdos_1204_variants_A_upper_R1.H2 := by
  unfold OMA.R_Erdos1204_erdos_1204_variants_A_upper_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1204.erdos_1204.variants.A_upper.R1.H2
-- END Erdos1204.erdos_1204.variants.A_upper.R1
