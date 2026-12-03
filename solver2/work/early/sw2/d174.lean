import Mathlib
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
set_option maxHeartbeats 40000

-- ANC S oeis-a085495
section

/-!
# OEIS A085495: finite subgroups of `GL(n, ℚ)` versus `SL(n, ℚ)`

Source: https://oeis.org/A085495
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the maximal order of a finite subgroup of `GL(n, ℚ)`. Conjecture (Song, 2021):
`a(n)/2` is the maximal order of a finite subgroup of `SL(n, ℚ)`.

Conventions:
* `n ≥ 1`. The maximal orders exist (finite subgroups of `GL(n, ℚ)` have bounded order, by
  Minkowski); they are written as `sSup` of the orders `Nat.card H` of finite subgroups `H`.
  `main` states `2 · max_SL = max_GL`.
-/

namespace OMA.S_oeis_a085495

/-- Maximal order of a finite subgroup of `GL(n, ℚ)`. -/
noncomputable def maxGL (n : ℕ) : ℕ :=
  sSup {k | ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}

/-- Maximal order of a finite subgroup of `SL(n, ℚ)`. -/
noncomputable def maxSL (n : ℕ) : ℕ :=
  sSup {k | ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}

/-- `a(n)/2` is the maximal order of a finite subgroup of `SL(n, ℚ)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 2 * maxSL n = maxGL n := by
  sorry

end OMA.S_oeis_a085495


end

-- ANC R oeis-a085495.R1
section

-- Reduction oeis-a085495.R1 of A085495: Maximal order of a finite subgroup of the group GL(n,Q).
-- Credit: @notswizz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here unconditionally: every odd n (2 * maxSL n = maxGL n). A finite H in SL(n,Q) gives
-- the subgroup H x {I, -I} of GL(n,Q) of order 2|H| (det(-I) = -1 for odd n), and a finite G in
-- GL(n,Q) meets SL(n,Q) in a subgroup of index at most 2 (its determinants are roots of unity in
-- Q, so +1 or -1). No Minkowski bound is needed: if the orders are unbounded both sSup are 0.
-- What remains is even n. H1: the small even n (2, 4, 6, 8, 10), where the maximal finite
-- subgroups are exceptional (Nebe-Plesken tables). H2: even n >= 12, the generic range where
-- Feit's theorem (resting on Weisfeiler and the classification of finite simple groups) says the
-- maximal order 2^n n! is attained only by the signed permutation matrices.
-- Thanks to @MartinFoxy, whose note suggested this odd/even split.

open Matrix OMA.S_oeis_a085495

namespace OMA.R_oeis_a085495_R1

def H1 : Prop := ∀ n : ℕ, Even n → 2 ≤ n → n ≤ 10 → 2 * maxSL n = maxGL n

def H2 : Prop := ∀ n : ℕ, Even n → 12 ≤ n → 2 * maxSL n = maxGL n

variable {n : ℕ}


theorem sc_comm (g : GL (Fin n) ℚ) (u : ℤˣ) :
    Commute g (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom u) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

theorem det_sc_neg (hn : Odd n) : GeneralLinearGroup.det
    (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom (-1)) = -1 := by
  ext
  simp [Matrix.det_neg, hn.neg_one_pow]

theorem double (hn : Odd n) (H : Subgroup (SpecialLinearGroup (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ Nat.card K = 2 * Nat.card H := by
  set f : H × ℤˣ →* GL (Fin n) ℚ :=
    (SpecialLinearGroup.toGL.comp H.subtype).noncommCoprod
      (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom)
      (fun _ _ => sc_comm _ _) with hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨h, u⟩ hh
    simp only [hf, MonoidHom.noncommCoprod_apply, MonoidHom.comp_apply] at hh
    have hd := congrArg GeneralLinearGroup.det hh
    rw [map_mul, map_one] at hd
    have h1 : GeneralLinearGroup.det (SpecialLinearGroup.toGL (H.subtype h)) = 1 := by
      ext; simp
    rw [h1, one_mul] at hd
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one, mul_one] at hh
      have : H.subtype h = 1 := SpecialLinearGroup.toGL_injective (by simpa using hh)
      ext1
      · exact Subtype.ext (by simpa using this)
      · rfl
    · rw [det_sc_neg hn] at hd
      exact absurd hd (by decide)
  refine ⟨f.range, ?_, ?_⟩
  · exact Set.finite_range _ |>.to_subtype
  · have : Nat.card f.range = Nat.card (H × ℤˣ) := Nat.card_range_of_injective hinj
    rw [this, Nat.card_prod, mul_comm]
    congr
    simp [Nat.card_eq_fintype_card]

theorem units_rat_torsion (x : ℚˣ) (m : ℕ) (hm : m ≠ 0) (hx : x ^ m = 1) : x = 1 ∨ x = -1 := by
  have h1 : ((x : ℚ)) ^ m = 1 := by
    have := congrArg Units.val hx; simpa using this
  have h2 : |(x : ℚ)| ^ m = 1 := by rw [← abs_pow, h1, abs_one]
  have h3 : |(x : ℚ)| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm).mp h2
  rcases abs_eq (zero_le_one) |>.mp h3 with h | h
  · left; ext; simpa using h
  · right; ext; simpa using h

theorem halve (H : Subgroup (GL (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite K ∧ Nat.card H ≤ 2 * Nat.card K := by
  set d : H →* ℚˣ := GeneralLinearGroup.det.comp H.subtype with hd
  have hr : Nat.card d.range ≤ 2 := by
    have hsub : (d.range : Set ℚˣ) ⊆ {1, -1} := by
      rintro _ ⟨h, rfl⟩
      have hm : Nat.card H ≠ 0 := Nat.card_pos.ne'
      have : (d h) ^ Nat.card H = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      rcases units_rat_torsion _ _ hm this with h1 | h1 <;> simp [h1]
    calc Nat.card d.range = (d.range : Set ℚˣ).ncard := (Nat.card_coe_set_eq _)
      _ ≤ ({1, -1} : Set ℚˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_pair (by decide)]
  have e : d.ker ≃ H.comap SpecialLinearGroup.toGL :=
    { toFun := fun h => ⟨⟨h.1.1.1, by
          have := h.2
          rw [MonoidHom.mem_ker] at this
          have := congrArg Units.val this
          simpa [hd] using this⟩, by
          show SpecialLinearGroup.toGL _ ∈ H
          convert h.1.2 using 1
          exact Units.ext rfl⟩
      invFun := fun s => ⟨⟨SpecialLinearGroup.toGL s.1, s.2⟩, by
          rw [MonoidHom.mem_ker]; ext; simp [hd]⟩
      left_inv := fun h => Subtype.ext (Subtype.ext (Units.ext rfl))
      right_inv := fun s => Subtype.ext (Subtype.ext rfl) }
  refine ⟨H.comap SpecialLinearGroup.toGL, ?_, ?_⟩
  · exact Finite.of_equiv _ e
  · rw [← Nat.card_congr e, Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange d).toEquiv]
    exact Nat.mul_le_mul_right _ hr

theorem odd_case (hn : Odd n) : 2 * maxSL n = maxGL n := by
  set A := {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} with hAdef
  set B := {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
    with hBdef
  have hBA : ∀ k ∈ B, 2 * k ∈ A := by
    rintro _ ⟨H, hH, rfl⟩
    exact double hn H
  have hAB : ∀ k ∈ A, ∃ j ∈ B, k ≤ 2 * j := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨K, hK, hle⟩ := halve H
    exact ⟨_, ⟨K, hK, rfl⟩, hle⟩
  have hA1 : A.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  have hB1 : B.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  show 2 * sSup B = sSup A
  by_cases hBb : BddAbove B
  · obtain ⟨b, hb⟩ := hBb
    have hAb : BddAbove A := by
      refine ⟨2 * b, fun k hk => ?_⟩
      obtain ⟨j, hj, hkj⟩ := hAB k hk
      exact hkj.trans (Nat.mul_le_mul_left 2 (hb hj))
    have hBb' : BddAbove B := ⟨b, hb⟩
    apply le_antisymm
    · exact le_csSup hAb (hBA _ (Nat.sSup_mem hB1 hBb'))
    · obtain ⟨j, hj, hkj⟩ := hAB _ (Nat.sSup_mem hA1 hAb)
      exact hkj.trans (Nat.mul_le_mul_left 2 (le_csSup hBb' hj))
  · have hAb : ¬ BddAbove A := by
      rintro ⟨a, ha⟩
      exact hBb ⟨a, fun k hk => (show k ≤ 2 * k by omega).trans (ha (hBA k hk))⟩
    rw [csSup_of_not_bddAbove hBb, csSup_of_not_bddAbove hAb, csSup_empty]
    simp
end OMA.R_oeis_a085495_R1
end

-- BEGIN oeis-a085495.R1.H1.R1
section

-- Credit: @AlfredMelson
/-!
In the five small even dimensions, separate the construction of the large rational
matrix groups from the upper bounds for determinant-one groups. The GL orders
are the entries of OEIS A085495. The existing determinant-kernel lemma supplies
both the missing SL witnesses and the upper bounds for GL.
-/

namespace OMA.R_oeis_a085495_R1_H1_R1

open Matrix OMA.S_oeis_a085495

/-- Construct a rational matrix group of the tabulated order in each dimension. -/
def H1 : Prop := ∀ n b : ℕ, (n,b) ∈ [(2,6), (4,576), (6,51840), (8,348364800), (10,4180377600)] →
  ∃ G : Subgroup (GL (Fin n) ℚ), Finite G ∧ Nat.card G = 2 * b

/-- Bound every finite rational determinant-one group in the five dimensions. -/
def H2 : Prop := ∀ n b : ℕ, (n,b) ∈ [(2,6), (4,576), (6,51840), (8,348364800), (10,4180377600)] →
  ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H → Nat.card H ≤ b
end OMA.R_oeis_a085495_R1_H1_R1
end
-- STEP oeis-a085495.R1.H1.R1.H1
example : OMA.R_oeis_a085495_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a085495_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a085495.R1.H1.R1.H1
-- END oeis-a085495.R1.H1.R1

-- ANC S oeis-a087664
section

/-!
# A087664: Steps to reach an integer in the approximate-squaring recurrence from n/4

Source: https://oeis.org/A087664

Conjecture (J. C. Lagarias and N. J. A. Sloane):
Consider the recurrence `b(0) = n / 4`, `b(k + 1) = b(k) * floor(b(k))`.
An integer is always eventually reached whenever the initial value `n / 4` is at least `2`
(i.e., `n ≥ 8`).

Conventions:
- Offset: `8` (corresponding to `n / 4 ≥ 2`).
- We work in `ℚ` and express integrality of `b n k` as `∃ m : ℤ, b n k = (m : ℚ)`.
-/

namespace OMA.S_oeis_a087664

/-- The rational sequence `b n k` defined by `b n 0 = n / 4` and
`b n (k + 1) = b n k * ⌊b n k⌋`. -/
def b (n : ℕ) : ℕ → ℚ
  | 0 => (n : ℚ) / 4
  | k + 1 => b n k * (Int.floor (b n k) : ℚ)

/-- Conjecture (Lagarias–Sloane): for every `n ≥ 8`, the recurrence `b n` eventually
reaches an integer. -/
theorem main :
    ∀ n : ℕ, 8 ≤ n → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  sorry

end OMA.S_oeis_a087664


end

-- BEGIN oeis-a087664.R1
section

/-! A087664 split by the parity of `n`.

For even `n` the start `n / 4` is an integer or a half-integer `l / 2` with `l` odd, and
Lagarias and Sloane proved (Approximate squaring, Experimental Math. 13 (2004), Theorem 1)
that a half-integer start above `3 / 2` always reaches an integer: writing `l = 2 t + 1`,
one step sends `t` to `(2 t - 1)(t + 1) / 2` and lowers the 2-adic valuation of `t - 1`
by one. That is `H1`, a classical case, not progress on the conjecture.

`H2` is the genuinely open part: starts `n / 4` with `n` odd, the quarter-integer case.
-/

namespace OMA.R_oeis_a087664_R1

open OMA.S_oeis_a087664

/-- Even starts: integers and half-integers `n / 4 ≥ 2` (Lagarias and Sloane). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → Even n → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Odd starts: the open quarter-integer case. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → Odd n → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
end OMA.R_oeis_a087664_R1
end
-- STEP oeis-a087664.R1.H1
example : OMA.R_oeis_a087664_R1.H1 := by
  unfold OMA.R_oeis_a087664_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a087664.R1.H1
-- END oeis-a087664.R1

-- ANC S oeis-a087707
section

/-!
# A087707: Number of steps for iteration of map x -> (5/3)*ceiling(x) to reach an integer > n when started at n, or -1 if no such integer is ever reached.

Source: https://oeis.org/A087707
Credit: @keiichisince1986-bot

A087707 is the sequence `a(n)` named in the title. The entry states:
It is conjectured that an integer is always reached.

Conventions:
- The offset is `1`, so `n ≥ 1`. The conjecture says that some iterate is an integer greater than `n`.
  A rational number is an integer exactly when its reduced denominator `den` is `1`.
-/

namespace OMA.S_oeis_a087707

/-- The map `x ↦ (5/3) ⌈x⌉` on `ℚ`. -/
def f (x : ℚ) : ℚ := 5 / 3 * ⌈x⌉

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n := by
  sorry

end OMA.S_oeis_a087707


end

-- ANC R oeis-a087707.R1
section

-- Reduction oeis-a087707.R1 (iterating x to 5/3 ceil(x) reaches an integer above n)
-- Credit: @PieLord757

/-!
# Reduction oeis-a087707.R1

Write g(k) = (5k + 2) / 3 (natural division), the ceiling of 5k/3. Proved here:
* for a natural number n, the (j+1)-th iterate of f at n is 5/3 * g^j(n), so f^(j+1)(n) is an
  integer above n as soon as 3 divides g^j(n);
* g^j(729 q + r) = 5^j 3^(6-j) q + g^j(r) for j at most 6, so whether 3 divides g^j(n) for
  j < 6 depends only on n mod 729;
* a kernel check over the 729 residues: for every residue outside the 64 listed below some
  g^j(r) with j < 6 is divisible by 3, so the conjecture holds for 665 of the 729 classes.
What is left: the 64 classes mod 729 where none of g^0(n), ..., g^5(n) is divisible by 3,
split by n mod 3 (H1: n = 1 mod 3, H2: n = 2 mod 3). Checked by computer for n < 20000
(at most 21 steps are needed there).
-/

namespace OMA.R_oeis_a087707_R1

/-- The 32 open classes mod 729 with n = 1 mod 3. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364,
    373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- The 32 open classes mod 729 with n = 2 mod 3. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
    404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

theorem ceil_g (k : ℕ) : ⌈(5 / 3 : ℚ) * (k : ℚ)⌉ = (((5 * k + 2) / 3 : ℕ) : ℤ) := by
  have h1 : 5 * k ≤ 3 * ((5 * k + 2) / 3) := by omega
  have h2 : 3 * ((5 * k + 2) / 3) < 5 * k + 3 := by omega
  have h1' : (5 : ℚ) * k ≤ 3 * (((5 * k + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : (3 : ℚ) * (((5 * k + 2) / 3 : ℕ) : ℚ) < 5 * k + 3 := by exact_mod_cast h2
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor <;> linarith

theorem iter_f (n : ℕ) : ∀ m : ℕ,
    OMA.S_oeis_a087707.f^[m + 1] (n : ℚ) =
      5 / 3 * (((fun k : ℕ => (5 * k + 2) / 3)^[m] n : ℕ) : ℚ) := by
  intro m
  induction m with
  | zero => simp [OMA.S_oeis_a087707.f]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [OMA.S_oeis_a087707.f, ceil_g, Int.cast_natCast]

theorem iter_ge (n : ℕ) : ∀ j : ℕ, n ≤ (fun k : ℕ => (5 * k + 2) / 3)^[j] n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    omega

theorem iter_periodic (q r : ℕ) : ∀ j : ℕ, j ≤ 6 →
    (fun k : ℕ => (5 * k + 2) / 3)^[j] (729 * q + r) =
      5 ^ j * 3 ^ (6 - j) * q + (fun k : ℕ => (5 * k + 2) / 3)^[j] r := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have key1 : 5 ^ j * 3 ^ (6 - j) * q = 3 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      have e : 6 - j = (6 - (j + 1)) + 1 := by omega
      rw [e, pow_succ]
      ring
    have key2 : 5 ^ (j + 1) * 3 ^ (6 - (j + 1)) * q = 5 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      ring
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply', key1, key2]
    generalize 5 ^ j * 3 ^ (6 - (j + 1)) * q = A
    generalize (fun k : ℕ => (5 * k + 2) / 3)^[j] r = B
    omega

theorem check :
    ∀ r < 729,
      r ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364,
        373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} :
          Finset ℕ) ∨
      r ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
        404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} :
          Finset ℕ) ∨
      ∃ j < 6, (fun k : ℕ => (5 * k + 2) / 3)^[j] r % 3 = 0 := by
  decide +kernel
end OMA.R_oeis_a087707_R1
end

-- BEGIN oeis-a087707.R1.H1.R2
section

/-!
# A087707 (`x ↦ (5/3) ⌈x⌉`), step `oeis-a087707.R1.H1`: classes sorted by hitting time

Write `c₀ = n` and `c_(i+1) = ⌈5 c_i / 3⌉`; then `f^[i+1] n = (5/3) c_i`, an integer exactly when
`3 ∣ c_i`, and then it exceeds `n`. For `n = 3^j q + r` and `i < j`, `c_i = 5^i 3^(j-i) q + d_i`
with `d_i` depending only on `r` (each ceiling adds `2` or `4` to `5 c / 3` by `c mod 3`), so the
first `i` with `3 ∣ c_i` is a function of the class. The 32 classes modulo `729` lift to:

* `H1`: 32 classes modulo `2187` that hit at `i = 6`;
* `H2`: 64 classes modulo `6561` that hit at `i = 7`;
* `H3`: 128 classes modulo `19683` that hit at `i = 8`;
* `H4`: all other `n`, the open core (`1/3` of the classes hit at each further level).
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a087707_R1_H1_R2

/-- First integral iterate at `m = 7`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 2187 ∈ ([49, 121, 130, 163, 175, 184, 256, 364, 373, 445, 499, 688, 1279, 1468, 1522, 1594, 1603, 1711, 1783, 1792, 1804, 1837, 1846, 1918, 1993, 2026, 2035, 2047, 2107, 2119, 2128, 2161] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- First integral iterate at `m = 8`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 6561 ∈ ([388, 550, 577, 703, 739, 865, 892, 913, 1054, 1075, 1102, 1228, 1264, 1390, 1417, 1579, 2008, 2197, 2323, 2512, 2533, 2722, 2848, 2980, 3037, 3061, 3169, 3250, 3295, 3376, 3484, 3505, 3565, 3586, 3694, 3775, 3820, 3901, 4009, 4090, 4438, 4519, 4627, 4708, 4753, 4834, 4942, 4963, 5023, 5044, 5152, 5233, 5278, 5359, 5467, 5491, 5548, 5680, 5806, 5995, 6016, 6205, 6331, 6520] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- First integral iterate at `m = 9`. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 19683 ∈ ([145, 334, 346, 460, 535, 649, 661, 850, 1117, 1306, 1318, 1432, 1507, 1621, 1633, 1822, 2575, 2737, 2764, 2776, 2890, 2926, 2965, 3052, 3079, 3091, 3241, 3280, 4195, 4384, 4510, 4699, 5167, 5356, 5482, 5671, 5773, 5962, 6088, 6277, 6625, 6814, 6940, 7129, 7231, 7420, 7435, 7546, 7624, 7735, 7750, 7939, 8203, 8392, 8518, 8707, 8893, 9082, 9208, 9397, 9661, 9823, 9850, 9865, 9976, 10012, 10054, 10138, 10165, 10180, 10327, 10369, 11281, 11323, 11470, 11485, 11512, 11596, 11638, 11674, 11785, 11800, 11827, 11989, 12253, 12442, 12568, 12757, 12943, 13132, 13258, 13447, 13711, 13900, 13915, 14026, 14104, 14215, 14230, 14419, 14521, 14710, 14836, 15025, 15373, 15562, 15688, 15877, 15979, 16168, 16294, 16483, 16951, 17140, 17266, 17455, 18370, 18409, 18559, 18571, 18598, 18685, 18724, 18760, 18874, 18886, 18913, 19075] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- No integral iterate up to `m = 9`. -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 2187 ∉ ([49, 121, 130, 163, 175, 184, 256, 364, 373, 445, 499, 688, 1279, 1468, 1522, 1594, 1603, 1711, 1783, 1792, 1804, 1837, 1846, 1918, 1993, 2026, 2035, 2047, 2107, 2119, 2128, 2161] : List ℕ) →
    n % 6561 ∉ ([388, 550, 577, 703, 739, 865, 892, 913, 1054, 1075, 1102, 1228, 1264, 1390, 1417, 1579, 2008, 2197, 2323, 2512, 2533, 2722, 2848, 2980, 3037, 3061, 3169, 3250, 3295, 3376, 3484, 3505, 3565, 3586, 3694, 3775, 3820, 3901, 4009, 4090, 4438, 4519, 4627, 4708, 4753, 4834, 4942, 4963, 5023, 5044, 5152, 5233, 5278, 5359, 5467, 5491, 5548, 5680, 5806, 5995, 6016, 6205, 6331, 6520] : List ℕ) →
    n % 19683 ∉ ([145, 334, 346, 460, 535, 649, 661, 850, 1117, 1306, 1318, 1432, 1507, 1621, 1633, 1822, 2575, 2737, 2764, 2776, 2890, 2926, 2965, 3052, 3079, 3091, 3241, 3280, 4195, 4384, 4510, 4699, 5167, 5356, 5482, 5671, 5773, 5962, 6088, 6277, 6625, 6814, 6940, 7129, 7231, 7420, 7435, 7546, 7624, 7735, 7750, 7939, 8203, 8392, 8518, 8707, 8893, 9082, 9208, 9397, 9661, 9823, 9850, 9865, 9976, 10012, 10054, 10138, 10165, 10180, 10327, 10369, 11281, 11323, 11470, 11485, 11512, 11596, 11638, 11674, 11785, 11800, 11827, 11989, 12253, 12442, 12568, 12757, 12943, 13132, 13258, 13447, 13711, 13900, 13915, 14026, 14104, 14215, 14230, 14419, 14521, 14710, 14836, 15025, 15373, 15562, 15688, 15877, 15979, 16168, 16294, 16483, 16951, 17140, 17266, 17455, 18370, 18409, 18559, 18571, 18598, 18685, 18724, 18760, 18874, 18886, 18913, 19075] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n
end OMA.R_oeis_a087707_R1_H1_R2
end
-- STEP oeis-a087707.R1.H1.R2.H3
example : OMA.R_oeis_a087707_R1_H1_R2.H3 := by
  unfold OMA.R_oeis_a087707_R1_H1_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a087707.R1.H1.R2.H3
-- END oeis-a087707.R1.H1.R2

-- ANC S oeis-a091323
section

/-!
# OEIS A091323: transversals in Latin squares of odd order (Ryser's conjecture)

Source: https://oeis.org/A091323
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the minimum number of transversals in a Latin square of order `2n + 1`. Ryser
conjectured that `a(n) ≥ 1` for all `n`: every Latin square of odd order has a transversal.

Conventions:
* A Latin square of order `m` is `L : Fin m → Fin m → Fin m` with every row and every column a
  bijection. A transversal is a permutation `σ` of the rows such that the cells `(i, σ i)` carry
  pairwise distinct symbols.
-/

namespace OMA.S_oeis_a091323

/-- `L` is a Latin square. -/
def IsLatin {m : ℕ} (L : Fin m → Fin m → Fin m) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective fun i => L i j

/-- Every Latin square of odd order has a transversal. -/
theorem main : ∀ (n : ℕ) (L : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1)), IsLatin L →
    ∃ σ : Equiv.Perm (Fin (2 * n + 1)), Function.Injective fun i => L i (σ i) := by
  sorry

end OMA.S_oeis_a091323


end

-- BEGIN oeis-a091323.R1
section

/-! Ryser's conjecture: every Latin square of odd order has a transversal. The classical case
is that of squares isotopic to the Cayley table of a group (Euler for cyclic groups, and the
easy direction of the Hall-Paige theorem for all groups of odd order): if
L(i, j) = γ(α(i) β(j)) with bijections α, β, γ onto a group G of odd order 2n + 1, then
x = (x^2)^(n+1) in G, so squaring is injective and σ = β⁻¹ ∘ α gives the transversal
i -> γ(α(i)^2). H1 is this case. H2, the Latin squares of odd order that are not isotopic to
any group table (almost all of them, as the order grows), is the open part. -/

namespace OMA.R_oeis_a091323_R1

/-- A Latin square of odd order isotopic to the Cayley table of a group has a transversal. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1)),
    OMA.S_oeis_a091323.IsLatin L →
    (∃ (G : Type) (_ : Group G) (α β : Fin (2 * n + 1) ≃ G) (γ : G ≃ Fin (2 * n + 1)),
      ∀ i j, L i j = γ (α i * β j)) →
    ∃ σ : Equiv.Perm (Fin (2 * n + 1)), Function.Injective fun i => L i (σ i)

/-- The open part: Latin squares of odd order not isotopic to a group table. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1)),
    OMA.S_oeis_a091323.IsLatin L →
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin (2 * n + 1) ≃ G) (γ : G ≃ Fin (2 * n + 1)),
      ∀ i j, L i j = γ (α i * β j)) →
    ∃ σ : Equiv.Perm (Fin (2 * n + 1)), Function.Injective fun i => L i (σ i)
end OMA.R_oeis_a091323_R1
end
-- STEP oeis-a091323.R1.H1
example : OMA.R_oeis_a091323_R1.H1 := by
  unfold OMA.R_oeis_a091323_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a091323.R1.H1
-- END oeis-a091323.R1

-- ANC S oeis-a094913
section

/-!
# A094913: Maximal number of distinct nonempty substrings of any binary string of length n.

Source: https://oeis.org/A094913
Credit: @mscheuern

Conjecture (Vladeta Jovovic, Sep 19 2005; restated by M. F. Hasler, Dec 17 2007):
`a(n) = A006697(n) - 1`, where A006697(n) is the number of subwords (factors) of length `n` of
the infinite word generated by `a ↦ aab`, `b ↦ b`. The OEIS notes that all computed values
confirm it. Both sequences have offset 0:
`A094913 = 0, 1, 3, 5, 8, 12, 16, 21, 27, 34, 42, 50, 59, …` and
`A006697 = 1, 2, 4, 6, 9, 13, 17, 22, 28, 35, 43, 51, 60, …`.
`main` states it in the subtraction-free form `a n + 1 = A006697 n` for every `n`.

Formalization notes:
* A binary string of length `n` is `u : Fin n → Bool`, read as the list `List.ofFn u`.
  A substring is a contiguous factor: `v <:+: List.ofFn u` (`List.IsInfix`). Only nonempty
  substrings are counted, as in the OEIS name, and equal substrings at different positions
  count once (a set of lists). `a n` is the maximum of this count over all `2^n` strings,
  written as `Finset.sup` over `Finset.univ`. For `n = 0` the only string is empty and
  `a 0 = 0`.
* A006697 uses the conventions of the merged statement `statements/oeis-a006697.lean`
  (copied here, since statements do not import each other): letters `a = true`, `b = false`,
  `σ` is the substitution, `w i = (σ^(i+1)(a))[i]` is the infinite fixed point, and
  `A006697 n` is the number of distinct length-`n` factors of `w`, with `A006697 0 = 1`
  (the empty factor).
* Checked numerically before writing: brute force over all strings gives
  `a 0, …, a 14 = 0, 1, 3, 5, 8, 12, 16, 21, 27, 34, 42, 50, 59, 69, 80`, and counting factors
  of a 2,097,151-letter prefix of `w` gives `A006697 n - 1` equal to these values (and to the
  OEIS data through `n = 18`).
-/

namespace OMA.S_oeis_a094913

/-- A094913: the maximal number of distinct nonempty substrings of a binary string of
length `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup fun u =>
    Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: List.ofFn u}

/-- The substitution `a ↦ aab`, `b ↦ b` on words over `Bool` (`a = true`). -/
def σ (l : List Bool) : List Bool := l.flatMap fun c => if c then [true, true, false] else [false]

/-- The infinite fixed point of `σ` starting with `a`. -/
def w (i : ℕ) : Bool := ((σ^[i + 1] [true]).getD i false)

/-- A006697: the number of distinct factors of length `n` of `w`. -/
noncomputable def A006697 (n : ℕ) : ℕ :=
  Set.ncard {u : Fin n → Bool | ∃ i : ℕ, ∀ j : Fin n, w (i + j) = u j}

/-- Jovovic's conjecture: `A094913(n) = A006697(n) - 1` for every `n`. -/
theorem main : ∀ n : ℕ, a n + 1 = A006697 n := by
  sorry

end OMA.S_oeis_a094913


end

-- BEGIN oeis-a094913.R1
section

/-! Reduction of A094913 = A006697 - 1 (Jovovic) to its two independent halves.

Write F n = sum over k in [1, n] of min (2^k, n - k + 1).
Proved here: every binary word of length n has at most F n distinct nonempty factors
(at most 2^k and at most n - k + 1 of each length k), so a n <= F n.
H1 (construction): some binary word of length n attains F n distinct nonempty factors
(Flaxman, Harrow and Sorkin, Strings with maximally many distinct subsequences and substrings).
H2 (factor complexity): the fixed point of a -> aab, b -> b has exactly F n + 1 factors
of length n. Numerically both hold for every n checked (n <= 15 for H1 by exhaustive search,
n <= 16 for H2 on a prefix of 8 million letters). -/

namespace OMA.A094913aux

theorem ncard_le_finset {s : Set (List Bool)} {t : Finset (List Bool)} (h : s ⊆ ↑t) :
    s.ncard ≤ t.card :=
  (Set.ncard_le_ncard h t.finite_toSet).trans_eq (Set.ncard_coe_finset t)

theorem infix_eq_take_drop {L v : List Bool} (h : v <:+: L) :
    ∃ i, i + v.length ≤ L.length ∧ v = (L.drop i).take v.length := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, by simp, ?_⟩
  simp

theorem card_len_le (L : List Bool) (k : ℕ) :
    Set.ncard {v : List Bool | v.length = k ∧ v <:+: L} ≤ min (2 ^ k) (L.length - k + 1) := by
  apply le_min
  · calc Set.ncard {v : List Bool | v.length = k ∧ v <:+: L}
        ≤ ((Finset.univ : Finset (Fin k → Bool)).image List.ofFn).card := by
          apply ncard_le_finset
          rintro v ⟨hv, -⟩
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
          refine ⟨fun i => v.get ⟨i, by omega⟩, ?_⟩
          apply List.ext_get <;> simp [hv]
      _ ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_image_le
      _ = 2 ^ k := by simp
  · calc Set.ncard {v : List Bool | v.length = k ∧ v <:+: L}
        ≤ ((Finset.range (L.length - k + 1)).image (fun i => (L.drop i).take k)).card := by
          apply ncard_le_finset
          rintro v ⟨hv, hinf⟩
          obtain ⟨i, hi, he⟩ := infix_eq_take_drop hinf
          simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
          exact ⟨i, by omega, by rw [he, hv]⟩
      _ ≤ (Finset.range (L.length - k + 1)).card := Finset.card_image_le
      _ = L.length - k + 1 := by simp

theorem ub (L : List Bool) :
    Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: L} ≤
      ∑ k ∈ Finset.Icc 1 L.length, min (2 ^ k) (L.length - k + 1) := by
  have hsub : {v : List Bool | v ≠ [] ∧ v <:+: L} ⊆
      ⋃ k ∈ Finset.Icc 1 L.length, {v : List Bool | v.length = k ∧ v <:+: L} := by
    rintro v ⟨hne, hinf⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
    refine ⟨v.length, ⟨?_, hinf.length_le⟩, rfl, hinf⟩
    exact List.length_pos_iff.mpr hne
  have hfin : (⋃ k ∈ Finset.Icc 1 L.length, {v : List Bool | v.length = k ∧ v <:+: L}).Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet _)
    intro k _
    apply Set.Finite.subset ((Finset.range (L.length + 1)).image (fun i => (L.drop i).take k)).finite_toSet
    rintro v ⟨hv, hinf⟩
    obtain ⟨i, hi, he⟩ := infix_eq_take_drop hinf
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, by omega, by rw [he, hv]⟩
  calc Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: L}
      ≤ Set.ncard (⋃ k ∈ Finset.Icc 1 L.length, {v : List Bool | v.length = k ∧ v <:+: L}) :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ k ∈ Finset.Icc 1 L.length, Set.ncard {v : List Bool | v.length = k ∧ v <:+: L} :=
        Finset.set_ncard_biUnion_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun k _ => card_len_le L k)

end OMA.A094913aux

namespace OMA.R_oeis_a094913_R1

def H1 : Prop :=
  ∀ n : ℕ, ∃ u : Fin n → Bool,
    (∑ k ∈ Finset.Icc 1 n, min (2 ^ k) (n - k + 1)) ≤
      Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: List.ofFn u}

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a094913.A006697 n = (∑ k ∈ Finset.Icc 1 n, min (2 ^ k) (n - k + 1)) + 1
end OMA.R_oeis_a094913_R1
end
-- STEP oeis-a094913.R1.H1
example : OMA.R_oeis_a094913_R1.H1 := by
  unfold OMA.R_oeis_a094913_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a094913.R1.H1
-- STEP oeis-a094913.R1.H2
example : OMA.R_oeis_a094913_R1.H2 := by
  unfold OMA.R_oeis_a094913_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a094913.R1.H2
-- END oeis-a094913.R1

-- ANC S oeis-a099251
section

/-!
# A099251: Integral representation for the bisection of Riordan numbers (Motzkin sums)

Source: https://oeis.org/A099251
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Title: A099251: Bisection of Motzkin sums (A005043).

Statement:
Conjecture: a(n) = (2/Pi)*Integral_{t=0..1} sqrt((1 - t)/t)*(1 - 8*t + 16*t^2)^n dt.

Conventions:
- The Riordan numbers (Motzkin sums `A005043`) satisfy `R(0) = 1`, `R(1) = 0`, and
  `(m + 3) * R(m + 2) = (m + 1) * (2 * R(m + 1) + 3 * R(m))` for `m >= 0`.
- `A099251(n) = R(2 * n)`.
-/

namespace OMA.S_oeis_a099251

/-- The Riordan numbers (Motzkin sums `A005043`). -/
def riordan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | m + 2 => (m + 1) * (2 * riordan (m + 1) + 3 * riordan m) / (m + 3)

theorem main :
    ∀ n : ℕ,
      (riordan (2 * n) : ℝ) =
        (2 / Real.pi) *
          ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (1 - 8 * t + 16 * t ^ 2) ^ n := by
  sorry

end OMA.S_oeis_a099251


end

-- BEGIN oeis-a099251.R1
section

/-!
# Irwin's integral for A099251

Sela Fried, *Proof of a conjecture stated in A099251* (2026),
https://oeis.org/A099251/a099251_1.pdf, expands the squared linear factor,
evaluates beta moments, and identifies the signed Catalan transform with the
Riordan number. The last identification is attributed to Kruchinin.
Here the finite moment expansion, including endpoint integrability, is proved.
-/
-- Credit: @Aryan-Poonacha

namespace OMA.R_oeis_a099251_R1

open MeasureTheory OMA.S_oeis_a099251

private lemma weight_integrable : IntervalIntegrable (fun t : ℝ => Real.sqrt ((1-t)/t)) volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1/2:ℝ)) (by norm_num)
  have hc : Continuous (fun t : ℝ => Real.sqrt (1-t)) := by fun_prop
  apply (h.mul_continuousOn hc.continuousOn).congr_uIoo
  intro t ht
  rw [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  change t ^ (-(1/2:ℝ)) * Real.sqrt (1-t) = Real.sqrt ((1-t)/t)
  rw [Real.sqrt_div (by linarith [ht.2]), Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  ring

private lemma expand (m : ℕ) (t : ℝ) :
    Real.sqrt ((1-t)/t) * (1 - 4*t)^m =
      ∑ j ∈ Finset.range (m+1), ((-1:ℝ)^j * m.choose j) * (Real.sqrt ((1-t)/t) * (4*t)^j) := by
  rw [show 1-4*t = (-1)*(4*t)+1 by ring, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,one_pow]
  ring

/-- Binomial expansion under the improper endpoint for every exponent. -/
private lemma transform (m : ℕ) :
    (∫ t in (0:ℝ)..1, Real.sqrt ((1-t)/t) * (1-4*t)^m) =
      ∑ j ∈ Finset.range (m+1), ((-1:ℝ)^j * m.choose j) *
        ∫ t in (0:ℝ)..1, Real.sqrt ((1-t)/t) * (4*t)^j := by
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact intervalIntegral.integral_const_mul _ _
  · intro j _
    apply IntervalIntegrable.const_mul
    apply weight_integrable.mul_continuousOn
    fun_prop

/-- The beta moment, scaled to the Catalan integer. -/
def H1 : Prop := ∀ j : ℕ,
  (2 / Real.pi) * (∫ t in (0:ℝ)..1, Real.sqrt ((1-t)/t) * (4*t)^j) = catalan j

/-- The signed binomial transform at even indices, as an integer identity. -/
def H2 : Prop := ∀ n : ℕ, (riordan (2*n) : ℤ) =
  ∑ j ∈ Finset.range (2*n+1), (-1:ℤ)^j * (2*n).choose j * catalan j
end OMA.R_oeis_a099251_R1
end
-- STEP oeis-a099251.R1.H1
example : OMA.R_oeis_a099251_R1.H1 := by
  unfold OMA.R_oeis_a099251_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a099251.R1.H1
-- STEP oeis-a099251.R1.H2
example : OMA.R_oeis_a099251_R1.H2 := by
  unfold OMA.R_oeis_a099251_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a099251.R1.H2
-- END oeis-a099251.R1

-- ANC S oeis-a099940
section

/-!
# A099940: a(n) = 2 * A056855(n) / (phi(n) * n)

Source: https://oeis.org/A099940

Conjecture (OEIS A099940):
For every `n ≥ 1`, `a(n) = 2 * A056855(n) / (φ(n) * n)` is an integer, where
`A056855(n) = (∏_{k} k) * (∑_{k} 1/k)` with `k` ranging over the integers in `1..n`
coprime to `n`.

Conventions:
- Offset: `1`; first terms: `2, 1, 1, 1, 5, 1, 84, 11, 184, 15, 193248, 23, ...`.
- Writing `T(n) = {k ∈ [1, n] | gcd(k, n) = 1}`, we have the exact integer identity
  `A056855(n) = ∑ k ∈ T(n), ∏ j ∈ (T(n)).erase k, j`, so integrality of `a(n)` is
  equivalent to `(Nat.totient n * n) ∣ (2 * a056855 n)`.
-/

namespace OMA.S_oeis_a099940

/-- The finite set of positive integers `≤ n` coprime to `n`. -/
def totatives (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n)

/-- Numerator `(∏_{k ∈ T(n)} k) * (∑_{k ∈ T(n)} 1 / k)` expressed as an exact integer
(OEIS A056855). -/
def a056855 (n : ℕ) : ℕ :=
  ∑ k ∈ totatives n, ∏ j ∈ (totatives n).erase k, j

/-- Conjecture: `2 * A056855(n) / (φ(n) * n)` is an integer for every `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → (Nat.totient n * n) ∣ (2 * a056855 n) := by
  sorry

end OMA.S_oeis_a099940


end

-- BEGIN oeis-a099940.R1
section

-- Reduction oeis-a099940.R1 of A099940: phi(n) * n divides 2 * A056855(n).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: pairing each totative k with n - k gives, for n >= 3,
--   2 * A056855(n) = n * R(n),   R(n) = sum over totatives k of the product of the totatives other than k and n - k,
-- so the factor n is automatic and the conjecture is equivalent to phi(n) | R(n). The cases n = 1, 2 are direct.
-- What is left is phi(n) | R(n), split prime by prime: H1 for primes q not dividing n (q is then a totative and the
-- products are rich in factors q), H2 for primes q dividing n (a Leudesdorf-type congruence). Checked for n < 3000.

namespace OMA.R_oeis_a099940_R1

open OMA.S_oeis_a099940

-- phi(n) | R(n) at primes not dividing n.
def H1 : Prop :=
  ∀ n q k : ℕ, 3 ≤ n → q.Prime → ¬ q ∣ n → q ^ k ∣ Nat.totient n →
    q ^ k ∣ ∑ i ∈ totatives n, ∏ j ∈ ((totatives n).erase i).erase (n - i), j

-- phi(n) | R(n) at primes dividing n.
def H2 : Prop :=
  ∀ n q k : ℕ, 3 ≤ n → q.Prime → q ∣ n → q ^ k ∣ Nat.totient n →
    q ^ k ∣ ∑ i ∈ totatives n, ∏ j ∈ ((totatives n).erase i).erase (n - i), j

lemma mem_tot {n k : ℕ} : k ∈ totatives n ↔ 1 ≤ k ∧ k ≤ n ∧ Nat.Coprime k n := by
  unfold totatives
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc]

lemma lt_of_mem_tot {n k : ℕ} (hn : 2 ≤ n) (hk : k ∈ totatives n) : k < n := by
  obtain ⟨h1, h2, h3⟩ := mem_tot.mp hk
  rcases Nat.lt_or_ge k n with h | h
  · exact h
  · exfalso
    have hkn : k = n := le_antisymm h2 h
    subst hkn
    rw [Nat.coprime_self] at h3
    omega

lemma sub_mem_tot {n k : ℕ} (hn : 2 ≤ n) (hk : k ∈ totatives n) : n - k ∈ totatives n := by
  have hlt := lt_of_mem_tot hn hk
  obtain ⟨h1, h2, h3⟩ := mem_tot.mp hk
  refine mem_tot.mpr ⟨by omega, by omega, ?_⟩
  have : Nat.gcd (n - k) n = Nat.gcd k n := by
    rw [Nat.gcd_comm (n - k) n, Nat.gcd_comm k n, Nat.gcd_self_sub_right (by omega)]
  unfold Nat.Coprime
  rw [this]
  exact h3

lemma ne_sub_of_mem_tot {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ totatives n) : k ≠ n - k := by
  intro h
  obtain ⟨h1, h2, h3⟩ := mem_tot.mp hk
  have hn2 : n = 2 * k := by omega
  rw [hn2] at h3
  have : Nat.gcd k (2 * k) = k := Nat.gcd_eq_left (Dvd.intro_left 2 rfl)
  unfold Nat.Coprime at h3
  rw [this] at h3
  omega

lemma two_mul_a056855 (n : ℕ) (hn : 3 ≤ n) :
    2 * a056855 n = n * ∑ i ∈ totatives n, ∏ j ∈ ((totatives n).erase i).erase (n - i), j := by
  set T := totatives n with hT
  -- reindex k ↦ n - k
  have hre : ∑ i ∈ T, ∏ j ∈ T.erase i, j = ∑ i ∈ T, ∏ j ∈ T.erase (n - i), j := by
    apply Finset.sum_nbij' (fun i => n - i) (fun i => n - i)
    · intro i hi; exact sub_mem_tot (by omega) hi
    · intro i hi; exact sub_mem_tot (by omega) hi
    · intro i hi
      have := lt_of_mem_tot (by omega) hi
      show n - (n - i) = i
      omega
    · intro i hi
      have := lt_of_mem_tot (by omega) hi
      show n - (n - i) = i
      omega
    · intro i hi
      have := lt_of_mem_tot (by omega) hi
      show ∏ j ∈ T.erase i, j = ∏ j ∈ T.erase (n - (n - i)), j
      rw [show n - (n - i) = i by omega]
  unfold a056855
  rw [← hT, two_mul]
  nth_rewrite 2 [hre]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt := lt_of_mem_tot (by omega) hi
  have hne := ne_sub_of_mem_tot hn hi
  have hsub := sub_mem_tot (by omega) hi
  have h1 : n - i ∈ T.erase i := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hsub⟩
  have h2 : i ∈ T.erase (n - i) := Finset.mem_erase.mpr ⟨hne, hi⟩
  rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2, Finset.erase_right_comm]
  rw [← add_mul]
  congr 1
  omega
end OMA.R_oeis_a099940_R1
end
-- STEP oeis-a099940.R1.H1
example : OMA.R_oeis_a099940_R1.H1 := by
  unfold OMA.R_oeis_a099940_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a099940.R1.H1
-- STEP oeis-a099940.R1.H2
example : OMA.R_oeis_a099940_R1.H2 := by
  unfold OMA.R_oeis_a099940_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a099940.R1.H2
-- END oeis-a099940.R1

-- ANC S oeis-a105402
section

/-!
# A105402: Positive integers k such that the prime factors of sigma(k) are a subset of the prime factors of k.

Source: https://oeis.org/A105402
Credit: @gblacher2

Conjecture (comment section of A105402, Antti Karttunen, Nov 04 2026):
"Pomerance has conjectured that all terms are even after the initial 1, see page 6 of
"Prime-Perfect Numbers" paper."

The paper is P. Pollack and C. Pomerance, Prime-perfect numbers, Integers 12A (2012),
Art. A14. Its Conjecture 6 (page 6) reads "Each prime-perfect number n > 1 is even", where n
is prime-perfect when n and sigma(n) have the same set of distinct prime factors. The terms
of A105402 are the numbers the same paper calls prime-deficient (every prime dividing sigma(n)
divides n), a larger set. The statement below is the conjecture as the OEIS comment states it,
for every term of A105402; it implies Conjecture 6 of the paper.

The sequence has offset 1: 1, 6, 28, 30, 42, 66, 84, 102, 120, ...

Modelling choices:
* `sigma k` is the sum of the divisors of `k`, `ArithmeticFunction.sigma 1 k`.
* "The prime factors of sigma(k) are a subset of the prime factors of k" is
  `(sigma 1 k).primeFactors ⊆ k.primeFactors`, as in the PARI program of the entry (every
  prime factor of sigma(n) divides n). The sequence lists positive integers only, so `0 < k`
  is part of the definition.
* "All terms are even after the initial 1" is stated for every term `k ≠ 1`, which does not
  depend on how the terms are indexed.
-/

namespace OMA.S_oeis_a105402

open ArithmeticFunction

/-- `k` is a term of A105402: `k` is positive and every prime factor of `sigma(k)` is a prime
factor of `k`. -/
def IsTerm (k : ℕ) : Prop := 0 < k ∧ (sigma 1 k).primeFactors ⊆ k.primeFactors

/-- Pomerance's conjecture, as stated in A105402: every term other than 1 is even. -/
theorem main : ∀ k : ℕ, IsTerm k → k ≠ 1 → Even k := by
  sorry

end OMA.S_oeis_a105402


end

-- BEGIN oeis-a105402.R1
section

/-!
# Reduction of A105402 (Pomerance: terms other than 1 are even)

Let `k > 1` be an odd term. If some prime `p` occurs in `k` to an odd power `e`, then
`σ(p^e) = 1 + p + ... + p^e` is a sum of `e + 1` (an even number of) odd terms, hence even,
and by multiplicativity `2 ∣ σ(k)`; then `2` is a prime factor of `σ(k)` but not of `k`.
So every exponent of an odd term is even. The odd terms with all exponents even are split
into prime powers and the rest.
-/

namespace OMA.R_oeis_a105402_R1

open OMA.S_oeis_a105402 ArithmeticFunction Finset

/-- No odd prime power with even exponent is a term. -/
def H1 : Prop := ∀ k : ℕ, IsTerm k → Odd k → 1 < k → (∀ p, Even (k.factorization p)) →
    IsPrimePow k → False

/-- No odd non-prime-power with all exponents even is a term. -/
def H2 : Prop := ∀ k : ℕ, IsTerm k → Odd k → 1 < k → (∀ p, Even (k.factorization p)) →
    ¬ IsPrimePow k → False

theorem geom_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih]
    have : p ^ n % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [this]; omega
end OMA.R_oeis_a105402_R1
end
-- STEP oeis-a105402.R1.H1
example : OMA.R_oeis_a105402_R1.H1 := by
  unfold OMA.R_oeis_a105402_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a105402.R1.H1
-- END oeis-a105402.R1

-- ANC S oeis-a105403
section

/-!
# A105403: Numbers n such that prime(n)-1 and prime(n+1)-1 have the same largest prime factor.

Source: https://oeis.org/A105403
Credit: @divmxnd0x

Conjecture (Jon E. Schoenfield, Jul 25 2015): the sequence is full, i.e. its known terms
2, 30, 53, 217 are all of its terms (no more terms below 10^8).

Formalization notes:
* `prime(n)` is the `n`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`; the index
  `n` ranges over `n ≥ 1` (offset 1).
* `gpf m` is the largest prime factor of `m`, with the convention `gpf 1 = 0`; this convention only
  enters for `n = 1`, where `prime(1) - 1 = 1` and `prime(2) - 1 = 2` differ anyway.
* With these definitions the indices `1 ≤ n < 290` with equal largest prime factors are exactly
  2, 30, 53, 217.
-/

namespace OMA.S_oeis_a105403

/-- The largest prime factor of `m` (`0` for `m ≤ 1`). -/
def gpf (m : ℕ) : ℕ :=
  m.primeFactors.sup id

/-- The `n`-th prime, `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Schoenfield's conjecture: 2, 30, 53, 217 are the only `n ≥ 1` such that `prime(n) - 1` and
`prime(n+1) - 1` have the same largest prime factor. -/
theorem main : {n : ℕ | 1 ≤ n ∧ gpf (prime n - 1) = gpf (prime (n + 1) - 1)} = {2, 30, 53, 217} := by
  sorry

end OMA.S_oeis_a105403


end

-- BEGIN oeis-a105403.R1
section

-- Reduction oeis-a105403.R1 of A105403: Numbers n such that prime(n)-1 and prime(n+1)-1 have the same largest prime factor.
-- Credit: @sobrien032
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Jon E. Schoenfield conjectured (OEIS A105403, July 25, 2015) that 2, 30, 53 and 217 are the only
indices n ≥ 1 for which prime(n) - 1 and prime(n + 1) - 1 have the same largest prime factor.
The statement is an equality of sets, so it splits into its two inclusions.
`H1` is the finite check that the four known terms have the property. It needs the primes
prime(2), prime(3), prime(30), prime(31), prime(53), prime(54), prime(217) and prime(218), which
are 3, 5, 113, 127, 241, 251, 1327 and 1361, and the largest prime factors of 2, 4, 112, 126,
240, 250, 1326 and 1360.
`H2` is the open part: no other index has the property.
-/

namespace OMA.R_oeis_a105403_R1

open OMA.S_oeis_a105403

def H1 : Prop :=
  ({2, 30, 53, 217} : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ gpf (prime n - 1) = gpf (prime (n + 1) - 1)}

def H2 : Prop :=
  {n : ℕ | 1 ≤ n ∧ gpf (prime n - 1) = gpf (prime (n + 1) - 1)} ⊆ ({2, 30, 53, 217} : Set ℕ)
end OMA.R_oeis_a105403_R1
end
-- STEP oeis-a105403.R1.H1
example : OMA.R_oeis_a105403_R1.H1 := by
  unfold OMA.R_oeis_a105403_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a105403.R1.H1
-- END oeis-a105403.R1

-- ANC S oeis-a106303
section

/-!
# A106303: Period of the Fibonacci 5-step sequence A001591 mod n.

Source: https://oeis.org/A106303
Credit: @prasledi

Conjectures (Chai Wah Wu, Feb 25 2022, in the FORMULA section of A106303):
a(5^k) = 781*5^(k-1) for k > 0. If a(p) != a(p^2) for p prime, then a(p^k) = p^(k-1)*a(p)
for k > 0.

Formalization notes:
* A001591 (pentanacci numbers): f(0) = f(1) = f(2) = f(3) = 0, f(4) = 1,
  f(n) = f(n-1) + f(n-2) + f(n-3) + f(n-4) + f(n-5).
* a(n) (offset 1) is the period of f modulo n: the least P > 0 such that
  f(m + P) ≡ f(m) (mod n) for every m >= 0. Such a P exists for every n >= 1 (the recurrence is
  invertible, so f is purely periodic modulo n); `sInf` of the set of such P is that least one.
  For example a(1) = 1, a(2) = 6, a(5) = 781.
* Both conjectures are stated as one conjunction, with k ranging over the natural numbers k > 0
  and p over all primes (including p = 2, as in the source, which does not exclude it).
-/

namespace OMA.S_oeis_a106303

/-- The pentanacci numbers A001591. -/
def f : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | (n + 5) => f n + f (n + 1) + f (n + 2) + f (n + 3) + f (n + 4)

/-- `a n`: the period of the pentanacci numbers modulo `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {P : ℕ | 0 < P ∧ ∀ m : ℕ, f (m + P) ≡ f m [MOD n]}

/-- The two conjectures of A106303. -/
theorem main :
    (∀ k : ℕ, 0 < k → a (5 ^ k) = 781 * 5 ^ (k - 1)) ∧
    (∀ p : ℕ, p.Prime → a p ≠ a (p ^ 2) → ∀ k : ℕ, 0 < k → a (p ^ k) = p ^ (k - 1) * a p) := by
  sorry

end OMA.S_oeis_a106303


end

-- BEGIN oeis-a106303.R1
section

-- Reduction oeis-a106303.R1 of oeis-a106303: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_oeis_a106303_R1

open OMA.S_oeis_a106303

/-- Step H1 of the reduction. -/
def H1 : Prop := (∀ k : ℕ, 0 < k → a (5 ^ k) = 781 * 5 ^ (k - 1))

/-- Step H2 of the reduction. -/
def H2 : Prop := (∀ p : ℕ, p.Prime → a p ≠ a (p ^ 2) → ∀ k : ℕ, 0 < k → a (p ^ k) = p ^ (k - 1) * a p)
end OMA.R_oeis_a106303_R1
end
-- STEP oeis-a106303.R1.H1
example : OMA.R_oeis_a106303_R1.H1 := by
  unfold OMA.R_oeis_a106303_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a106303.R1.H1
-- STEP oeis-a106303.R1.H2
example : OMA.R_oeis_a106303_R1.H2 := by
  unfold OMA.R_oeis_a106303_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a106303.R1.H2
-- END oeis-a106303.R1

-- ANC S oeis-a109799
section

/-!
# OEIS A109799: Mersenne–Chen primes

Source: https://oeis.org/A109799
Primes `p` such that `2^p - 1` is a Chen prime (a prime `q` such that `q + 2` is prime or a
semiprime). Conjecture: `2^127 - 1` is the largest Mersenne–Chen prime, i.e. `p ≤ 127` for every
such `p`.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a109799

/-- `q` is a Chen prime. -/
def IsChenPrime (q : ℕ) : Prop := q.Prime ∧ ((q + 2).Prime ∨ (q + 2).primeFactorsList.length = 2)

theorem main : ∀ p : ℕ, p.Prime → IsChenPrime (2 ^ p - 1) → p ≤ 127 := by
  sorry

end OMA.S_oeis_a109799


end

-- BEGIN oeis-a109799.R1
section

/-! A109799 restated as a question about Mersenne primes that are also Wagstaff exponents.

For an odd prime `p`, `2^p - 1 + 2 = 2^p + 1` is divisible by `3`, so it is never prime, and it
is a semiprime exactly when the Wagstaff number `(2^p + 1) / 3` is prime (`Ω(3 m) = 1 + Ω(m)`).
So `2^p - 1` is a Chen prime exactly when `2^p - 1` is a Mersenne prime and `(2^p + 1) / 3` is
a Wagstaff prime. That is `H1`, a structural equivalence for every odd prime `p`, not progress
on the conjecture.

`H2` is the open rest: no odd prime `p > 127` makes both `2^p - 1` and `(2^p + 1) / 3` prime
(the case of the New Mersenne Conjecture with both numbers prime). `p = 2` gives `3`, a Chen
prime, and `2 ≤ 127`.
-/

namespace OMA.R_oeis_a109799_R1

open OMA.S_oeis_a109799

/-- For odd primes `p`: `2^p - 1` is a Chen prime iff it is prime and `(2^p + 1) / 3` is prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p →
  (IsChenPrime (2 ^ p - 1) ↔ (2 ^ p - 1).Prime ∧ ((2 ^ p + 1) / 3).Prime)

/-- The open rest: Mersenne and Wagstaff primes with the same odd prime exponent stop at 127. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p → (2 ^ p - 1).Prime → ((2 ^ p + 1) / 3).Prime →
  p ≤ 127
end OMA.R_oeis_a109799_R1
end
-- STEP oeis-a109799.R1.H1
example : OMA.R_oeis_a109799_R1.H1 := by
  unfold OMA.R_oeis_a109799_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a109799.R1.H1
-- END oeis-a109799.R1

-- ANC S oeis-a121571
section

/-!
# OEIS A121571: sums of fourth powers of distinct primes

Source: https://oeis.org/A121571
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the largest number that is not a sum of `n`-th powers of distinct primes. Conjecture
(Noe): `a(4) = 340250525752`, and exactly `31332338304` positive numbers cannot be written as a
sum of fourth powers of distinct primes.

Conventions:
* A sum of fourth powers of distinct primes is `∑_{p ∈ s} p⁴` for a finite set `s` of primes
  (the empty sum `0` is excluded from 'positive numbers').
-/

namespace OMA.S_oeis_a121571

/-- `m` is a sum of fourth powers of distinct primes. -/
def Rep (m : ℕ) : Prop := ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p ^ 4

/-- Noe's conjecture on fourth powers. -/
theorem main : ¬ Rep 340250525752 ∧ (∀ m : ℕ, 340250525752 < m → Rep m) ∧
    {m : ℕ | 0 < m ∧ ¬ Rep m}.ncard = 31332338304 := by
  sorry

end OMA.S_oeis_a121571


end

-- BEGIN oeis-a121571.R1
section

namespace OMA.R_oeis_a121571_R1

open OMA.S_oeis_a121571 (Rep)

def H1 : Prop := ¬ Rep 340250525752

def H2 : Prop := ∀ m : ℕ, 340250525752 < m → Rep m

def H3 : Prop :=
  {m : ℕ | 0 < m ∧ m ≤ 340250525752 ∧ ¬ Rep m}.ncard = 31332338304
end OMA.R_oeis_a121571_R1
end
-- STEP oeis-a121571.R1.H1
example : OMA.R_oeis_a121571_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a121571.R1.H1
-- END oeis-a121571.R1
