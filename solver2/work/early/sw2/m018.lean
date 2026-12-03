import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 40000

-- ANC S oeis-a387991
section

/-!
# A387991: Number of ways to write n as i*prime(i) + j*prime(j) + k*prime(k) + m*prime(m) with 1 <= i <= j <= k <= m.

Source: https://oeis.org/A387991
Credit: @divmxnd0x

Conjecture (Zhi-Wei Sun, stated in A387991): `a(n) > 0` for all `n ≥ 3070`. In other words, any
integer `n ≥ 3070` is a sum of four terms of A033286 (the numbers `i prime(i)`, `i ≥ 1`). This has
been verified for `n ≤ 2*10^5`.

Formalization notes:
* `prime(i)` is the `i`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (i - 1)`.
* The order condition `i ≤ j ≤ k ≤ m` of the counting function does not affect existence; it is
  kept as in the source.
* With this definition `a(1), ..., a(50)` agree with the data of A387991, `a(3069) = 0`, and
  `a(n) > 0` for `3070 ≤ n < 6970`.
-/

namespace OMA.S_oeis_a387991

/-- The `i`-th prime, `prime 1 = 2`. -/
noncomputable def prime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i - 1)

/-- Sun's conjecture: every `n ≥ 3070` is `i prime(i) + j prime(j) + k prime(k) + m prime(m)` with
`1 ≤ i ≤ j ≤ k ≤ m`. -/
theorem main : ∀ n : ℕ, 3070 ≤ n → ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
    n = i * prime i + j * prime j + k * prime k + m * prime m := by
  sorry

end OMA.S_oeis_a387991


end

-- BEGIN oeis-a387991.R1
section

namespace OMA.R_oeis_a387991_R1

open OMA.S_oeis_a387991

/-- Ordered four-term representations throughout the range verified in A387991. -/
def H1 : Prop :=
  ∀ n : ℕ, 3070 ≤ n → n ≤ 200000 → ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
    n = i * prime i + j * prime j + k * prime k + m * prime m

/-- Ordered four-term representations above the published verification range. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000 < n → ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
    n = i * prime i + j * prime j + k * prime k + m * prime m
end OMA.R_oeis_a387991_R1
end
-- STEP oeis-a387991.R1.H1
example : OMA.R_oeis_a387991_R1.H1 := by
  unfold OMA.R_oeis_a387991_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a387991.R1.H1
-- END oeis-a387991.R1

-- ANC S oeis-a389525
section

/-!
# A389525: Number of ways to write 2*n + 1 as prime(i^2) + prime(j^2) + prime(k^2) + 2*prime(m^2) with i >= j >= k >= m >= 1.

Source: https://oeis.org/A389525
Credit: @divmxnd0x

Conjecture (Zhi-Wei Sun, stated in A389525): `a(n) > 0` for `n > 3200`, i.e. every odd number
`2n + 1` with `n > 3200` is `prime(i^2) + prime(j^2) + prime(k^2) + 2 prime(m^2)` for some
`i, j, k, m ≥ 1`. (Verified for `n ≤ 250000`.)

Formalization notes:
* `prime(t)` is the `t`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (t - 1)`.
* The order condition `i ≥ j ≥ k ≥ m ≥ 1` of the counting function is kept as in the source.
* With this definition `a(0), ..., a(39)` agree with the data of A389525, and `a(n) > 0` for
  `3201 ≤ n < 5901`.
-/

namespace OMA.S_oeis_a389525

/-- The `t`-th prime, `prime 1 = 2`. -/
noncomputable def prime (t : ℕ) : ℕ :=
  Nat.nth Nat.Prime (t - 1)

/-- Sun's conjecture of A389525. -/
theorem main : ∀ n : ℕ, 3200 < n → ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2) := by
  sorry

end OMA.S_oeis_a389525


end

-- BEGIN oeis-a389525.R1
section

namespace OMA.R_oeis_a389525_R1

open OMA.S_oeis_a389525

/-- Ordered representations through the updated verification bound in A389525. -/
def H1 : Prop :=
  ∀ n : ℕ, 3200 < n → n ≤ 7700000 → ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2*n+1 = prime (i^2) + prime (j^2) + prime (k^2) + 2*prime (m^2)

/-- Ordered representations above the published verification bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 7700000 < n → ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2*n+1 = prime (i^2) + prime (j^2) + prime (k^2) + 2*prime (m^2)
end OMA.R_oeis_a389525_R1
end
-- STEP oeis-a389525.R1.H1
example : OMA.R_oeis_a389525_R1.H1 := by
  unfold OMA.R_oeis_a389525_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a389525.R1.H1
-- END oeis-a389525.R1

-- ANC S oeis-a394432
section

/-!
# Least modulus meeting the AKS order threshold

Source: Jianing Song, OEIS A394432, https://oeis.org/A394432 (CC BY-SA 4.0).
Credit: @jatin6

The entry starts at n = 2, where the PARI convention gives a(2) = 1.
The first assertion records this listed exception explicitly. Above it,
the proposed prime powers have positive exponent. The second assertion
asks for an occurrence other than the specific high-exponent occurrences
listed in the entry. The third is the separate strict-threshold conjecture.
-/

namespace OMA.S_oeis_a394432

noncomputable def threshold (n : ℕ) : ℝ := (Real.logb 2 (n : ℝ)) ^ 2

def IsTerm (n r : ℕ) : Prop :=
  IsLeast {s : ℕ | 0 < s ∧ n.Coprime s ∧
    threshold n ≤ (orderOf (n : ZMod s) : ℝ)} r

def OddPrimePowers : Prop :=
  IsTerm 2 1 ∧ ∀ n : ℕ, 3 ≤ n → ∃ r p k : ℕ,
    IsTerm n r ∧ p.Prime ∧ Odd p ∧ 0 < k ∧ r = p ^ k

def Listed (n r : ℕ) : Prop :=
  (r = 81 ∧ n ∈ ([110, 119] : List ℕ)) ∨
  (r = 625 ∧ n ∈ ([3961388, 4132533, 4466762, 4610283, 4629398, 4961877,
    4966163, 5006623, 5054222, 5063527, 5276203, 5314622, 5338663] : List ℕ))

def FurtherPower : Prop := ∃ n r p k : ℕ, 2 ≤ n ∧ IsTerm n r ∧ p.Prime ∧
  3 < k ∧ r = p ^ k ∧ ¬ Listed n r

def StrictAtPowersOfTwo : Prop := ∀ e : ℕ, 1 < e → ∃ r : ℕ,
  IsTerm (2 ^ e) r ∧
  orderOf ((2 ^ e : ℕ) : ZMod r) = orderOf (2 : ZMod r) / Nat.gcd (orderOf (2 : ZMod r)) e ∧
  e ^ 2 < orderOf ((2 ^ e : ℕ) : ZMod r)

theorem main : OddPrimePowers ∧ FurtherPower ∧ StrictAtPowersOfTwo := by
  sorry

end OMA.S_oeis_a394432


end

-- BEGIN oeis-a394432.R1
section

/-!
Jianing Song, OEIS A394432. The entry asks three independent questions.
The fourth-power witness and the strictness argument each settle one of them.
Credit: @jatin6
-/

namespace OMA.R_oeis_a394432_R1

def H1 : Prop := OMA.S_oeis_a394432.OddPrimePowers
def H2 : Prop := OMA.S_oeis_a394432.FurtherPower
def H3 : Prop := OMA.S_oeis_a394432.StrictAtPowersOfTwo
end OMA.R_oeis_a394432_R1
end
-- STEP oeis-a394432.R1.H2
example : OMA.R_oeis_a394432_R1.H2 := by
  unfold OMA.R_oeis_a394432_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a394432.R1.H2
-- STEP oeis-a394432.R1.H3
example : OMA.R_oeis_a394432_R1.H3 := by
  unfold OMA.R_oeis_a394432_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a394432.R1.H3
-- END oeis-a394432.R1

-- ANC S oeis-a394957
section

/-!
# A394957: rows of Pascal's triangle whose pairwise sumset is not maximal

Source: https://oeis.org/A394957
Credit: @jagraj28

For a row `n` of Pascal's triangle, the distinct binomial coefficients are `C(n, i)` for
`0 ≤ i ≤ ⌊n/2⌋`. Their pairwise sumset `{C(n, i) + C(n, j) : 0 ≤ i ≤ j ≤ ⌊n/2⌋}` has at most
`C(⌊n/2⌋ + 2, 2)` elements (the number of pairs `i ≤ j`); it is *maximal* when it has exactly that
many elements. A394957 lists the `n` for which the sumset is not maximal
(`6, 7, 12, 13, 14, 19, 21, 22, 23, 32, …`) and records:

  Conjecture: the sequence is `{6, 7, 19, 52} ∪ {d² - 4, d² - 3, d² - 2 : d ≥ 4}`.

(The comments of the entry give the defect formula with `0 ≤ i ≤ j ≤ ⌊n/2⌋`, so the sumset
includes the doubles `2 C(n, i)`.) A computation for all `n ≤ 400` confirms the conjecture; the
entry reports a search up to `n ≤ 1000`.

Conventions.
* `n` ranges over all natural numbers (the entry's terms start at `6`; small rows are maximal).
* `sumset n` is the `Finset` image of the pairs `(i, j)` with `i ≤ j ≤ n / 2` under
  `C(n, i) + C(n, j)`; non-maximal means `(sumset n).card < C(n / 2 + 2, 2)`.
-/

namespace OMA.S_oeis_a394957

/-- The pairwise sumset `{C(n, i) + C(n, j) : 0 ≤ i ≤ j ≤ ⌊n/2⌋}`. -/
def sumset (n : ℕ) : Finset ℕ :=
  (((Finset.range (n / 2 + 1)) ×ˢ (Finset.range (n / 2 + 1))).filter fun ij => ij.1 ≤ ij.2).image
    fun ij => n.choose ij.1 + n.choose ij.2

/-- Conjecture in OEIS A394957: the pairwise sumset of row `n` is not maximal exactly for
`n ∈ {6, 7, 19, 52}` and `n = d² - 4, d² - 3, d² - 2` with `d ≥ 4`. -/
theorem main : ∀ n : ℕ, (sumset n).card < (n / 2 + 2).choose 2 ↔
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2)) := by
  sorry

end OMA.S_oeis_a394957


end

-- ANC R oeis-a394957.R1
section

namespace OMA.R_oeis_a394957_R1

/-- The direction of the conjecture saying that every non-maximal row is listed, for rows up to 400
(checked by computer). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 400 → (OMA.S_oeis_a394957.sumset n).card < (n / 2 + 2).choose 2 →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

/-- The same direction for rows above 400. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → (OMA.S_oeis_a394957.sumset n).card < (n / 2 + 2).choose 2 →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

lemma dom_card (m : ℕ) :
    (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter fun ij : ℕ × ℕ => ij.1 ≤ ij.2).card
      = (m + 2).choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hs : (((Finset.range (m + 1 + 1)) ×ˢ (Finset.range (m + 1 + 1))).filter
          fun ij : ℕ × ℕ => ij.1 ≤ ij.2)
        = (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
          fun ij : ℕ × ℕ => ij.1 ≤ ij.2) ∪
          (Finset.range (m + 2)).image (fun i => (i, m + 1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        by_cases hj' : j < m + 1
        · left; exact ⟨⟨by omega, hj'⟩, hij⟩
        · right; exact ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨k, hk, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hij⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hd : Disjoint (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
          fun ij : ℕ × ℕ => ij.1 ≤ ij.2) ((Finset.range (m + 2)).image (fun i => (i, m + 1))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq] at h1 h2
      obtain ⟨k, -, -, hk⟩ := h2
      omega
    rw [hs, Finset.card_union_of_disjoint hd, ih,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
    have key : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 := Nat.choose_succ_succ (m + 2) 1
    rw [Nat.choose_one_right] at key
    rw [show m + 1 + 2 = m + 3 by ring, key]
    ring

lemma card_lt_of_collide {s : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ} {p q : ℕ × ℕ} (hp : p ∈ s)
    (hq : q ∈ s) (hne : p ≠ q) (hf : f p = f q) : (s.image f).card < s.card := by
  apply lt_of_le_of_ne Finset.card_image_le
  intro h
  rw [Finset.card_image_iff] at h
  exact hne (h hp hq hf)

lemma of_pair (n i j k l : ℕ) (hij : i ≤ j) (hj : j ≤ n / 2) (hkl : k ≤ l) (hl : l ≤ n / 2)
    (hne : (i, j) ≠ (k, l)) (h : n.choose i + n.choose j = n.choose k + n.choose l) :
    (OMA.S_oeis_a394957.sumset n).card < (n / 2 + 2).choose 2 := by
  rw [← dom_card (n / 2)]
  unfold OMA.S_oeis_a394957.sumset
  exact card_lt_of_collide (p := (i, j)) (q := (k, l))
    (by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega) hne h

lemma step (n k : ℕ) (hk : k ≤ n) :
    ((n.choose (k + 1) : ℕ) : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq n k
  have h' : ((n.choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n : ℚ) - k) := by
    rw [← Nat.cast_sub hk]; exact_mod_cast h
  rw [eq_div_iff (by positivity)]
  exact h'

lemma F4 (a d : ℕ) (h : d ^ 2 = 2 * a + d + 8) :
    (2 * a + 4 + d).choose a + (2 * a + 4 + d).choose (a + 4)
      = 2 * (2 * a + 4 + d).choose (a + 2) := by
  have e1 : ((2 * a + 4 + d).choose (a + 1) : ℚ) = ((2 * a + 4 + d).choose a : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a : ℕ)) / (((a : ℕ) : ℚ) + 1) := step _ a (by omega)
  have e2 : ((2 * a + 4 + d).choose (a + 2) : ℚ) = ((2 * a + 4 + d).choose (a + 1) : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a + 1 : ℕ)) / (((a + 1 : ℕ) : ℚ) + 1) := step _ (a + 1) (by omega)
  have e3 : ((2 * a + 4 + d).choose (a + 3) : ℚ) = ((2 * a + 4 + d).choose (a + 2) : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a + 2 : ℕ)) / (((a + 2 : ℕ) : ℚ) + 1) := step _ (a + 2) (by omega)
  have e4 : ((2 * a + 4 + d).choose (a + 4) : ℚ) = ((2 * a + 4 + d).choose (a + 3) : ℚ) *
      (((2 * a + 4 + d : ℕ) : ℚ) - (a + 3 : ℕ)) / (((a + 3 : ℕ) : ℚ) + 1) := step _ (a + 3) (by omega)
  have hq : ((d : ℚ)) ^ 2 = 2 * a + d + 8 := by exact_mod_cast h
  have ha : (a : ℚ) = ((d : ℚ) ^ 2 - d - 8) / 2 := by linarith
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [e4, e3, e2, e1]
  push_cast
  generalize ((2 * a + 4 + d).choose a : ℚ) = c
  field_simp
  rw [ha]
  ring


lemma F2 (a d : ℕ) (h : d ^ 2 = 2 * a + d + 4) :
    (2 * a + 2 + d).choose a + (2 * a + 2 + d).choose (a + 2)
      = 2 * (2 * a + 2 + d).choose (a + 1) := by
  have e1 : ((2 * a + 2 + d).choose (a + 1) : ℚ) = ((2 * a + 2 + d).choose a : ℚ) *
      (((2 * a + 2 + d : ℕ) : ℚ) - (a : ℕ)) / (((a : ℕ) : ℚ) + 1) := step _ a (by omega)
  have e2 : ((2 * a + 2 + d).choose (a + 2) : ℚ) = ((2 * a + 2 + d).choose (a + 1) : ℚ) *
      (((2 * a + 2 + d : ℕ) : ℚ) - (a + 1 : ℕ)) / (((a + 1 : ℕ) : ℚ) + 1) := step _ (a + 1) (by omega)
  have hq : ((d : ℚ)) ^ 2 = 2 * a + d + 4 := by exact_mod_cast h
  have ha : (a : ℚ) = ((d : ℚ) ^ 2 - d - 4) / 2 := by linarith
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [e2, e1]
  push_cast
  generalize ((2 * a + 2 + d).choose a : ℚ) = c
  field_simp
  rw [ha]
  ring

lemma F3 (a d : ℕ) (h : d ^ 2 = 2 * a + d + 6) :
    (2 * a + 3 + d).choose a + (2 * a + 3 + d).choose (a + 3)
      = (2 * a + 3 + d).choose (a + 1) + (2 * a + 3 + d).choose (a + 2) := by
  have e1 : ((2 * a + 3 + d).choose (a + 1) : ℚ) = ((2 * a + 3 + d).choose a : ℚ) *
      (((2 * a + 3 + d : ℕ) : ℚ) - (a : ℕ)) / (((a : ℕ) : ℚ) + 1) := step _ a (by omega)
  have e2 : ((2 * a + 3 + d).choose (a + 2) : ℚ) = ((2 * a + 3 + d).choose (a + 1) : ℚ) *
      (((2 * a + 3 + d : ℕ) : ℚ) - (a + 1 : ℕ)) / (((a + 1 : ℕ) : ℚ) + 1) := step _ (a + 1) (by omega)
  have e3 : ((2 * a + 3 + d).choose (a + 3) : ℚ) = ((2 * a + 3 + d).choose (a + 2) : ℚ) *
      (((2 * a + 3 + d : ℕ) : ℚ) - (a + 2 : ℕ)) / (((a + 2 : ℕ) : ℚ) + 1) := step _ (a + 2) (by omega)
  have hq : ((d : ℚ)) ^ 2 = 2 * a + d + 6 := by exact_mod_cast h
  have ha : (a : ℚ) = ((d : ℚ) ^ 2 - d - 6) / 2 := by linarith
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [e3, e2, e1]
  push_cast
  generalize ((2 * a + 3 + d).choose a : ℚ) = c
  field_simp
  rw [ha]
  ring

lemma sq_split (d : ℕ) (hd : 4 ≤ d) : ∃ e : ℕ, 6 ≤ e ∧ d ^ 2 = e + e + d := by
  obtain ⟨e, he⟩ := Nat.even_mul_pred_self d
  have h12 : 4 * 3 ≤ d * (d - 1) := Nat.mul_le_mul hd (by omega)
  have hsq : d ^ 2 = d * (d - 1) + d := by
    rcases d with _ | d
    · omega
    · rw [Nat.add_sub_cancel]; ring
  exact ⟨e, by omega, by omega⟩

lemma ch (n k : ℕ) (hk : k ≤ n) : n.choose k = n.factorial / (k.factorial * (n - k).factorial) :=
  Nat.choose_eq_factorial_div_factorial hk
end OMA.R_oeis_a394957_R1
end

-- BEGIN oeis-a394957.R1.H1.R1
section

-- Credit: @Haruzame0

namespace OMA.R_oeis_a394957_R1_H1_R1

open OMA.S_oeis_a394957

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem firstRows (i : Fin 21) :
    i.val = 6 ∨ i.val = 7 ∨ i.val = 19 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      (i.val / 2 + 2).choose 2 ≤ (sumset i.val).card := by
  fin_cases i <;> decide +kernel

/-- First remaining interval of Pascal rows. -/
def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 280 → (sumset n).card < (n / 2 + 2).choose 2 →
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2)

/-- Middle interval, shortened to balance the number of pair sums. -/
def H2 : Prop :=
  ∀ n : ℕ, 280 < n → n ≤ 350 → (sumset n).card < (n / 2 + 2).choose 2 →
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2)

/-- Last and most expensive rows of the bounded target. -/
def H3 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 400 → (sumset n).card < (n / 2 + 2).choose 2 →
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2)
end OMA.R_oeis_a394957_R1_H1_R1
end
-- STEP oeis-a394957.R1.H1.R1.H1
example : OMA.R_oeis_a394957_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a394957_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a394957.R1.H1.R1.H1
-- STEP oeis-a394957.R1.H1.R1.H2
example : OMA.R_oeis_a394957_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a394957_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a394957.R1.H1.R1.H2
-- STEP oeis-a394957.R1.H1.R1.H3
example : OMA.R_oeis_a394957_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a394957_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a394957.R1.H1.R1.H3
-- END oeis-a394957.R1.H1.R1

-- ANC S oeis-a395008
section

/-!
# OEIS A395008: records for the minimum spread of three squares

Source: https://oeis.org/A395008, conjecture of Nenad Micic.
Credit: @gblacher2
-/

namespace OMA.S_oeis_a395008

/-- The least `x - z` among representations as `x² + y² + z²` with `x ≥ y ≥ z`. -/
def spread (n : ℕ) : Option ℕ := Id.run do
  let mut best := none
  for z in [0:n.sqrt + 1] do
    let remaining := n - z ^ 2
    for y in [z:(remaining / 2).sqrt + 1] do
      let last := remaining - y ^ 2
      let x := last.sqrt
      if y ≤ x ∧ x ^ 2 = last then
        best := some (min (best.getD (x - z)) (x - z))
  return best

/-- The positive record locations up to `bound`, in increasing order. -/
def recordsThrough (bound : ℕ) : Array ℕ := Id.run do
  let mut largest := 0
  let mut records := #[]
  for k in [1:bound + 1] do
    if let some s := spread k then
      if largest < s then
        largest := s
        records := records.push k
  return records

noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun k => k ∈ recordsThrough k) (n - 1)

theorem main :
    (List.range 12).map (fun i => a (i + 1)) = [1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] ∧
      ∀ n : ℕ, 13 ≤ n → a n = 4 * a (n - 5) := by
  sorry

end OMA.S_oeis_a395008


end

-- BEGIN oeis-a395008.R1
section

/-!
Reduction for the record locations of the minimum spread of three squares.
The finite hypothesis certifies every input through 445. The tail hypothesis
states that the records above 445 are precisely the scaled earlier records.
-/

namespace OMA.R_oeis_a395008_R1

open OMA.S_oeis_a395008 Finset

def H1 : Prop :=
  ∀ k ≤ 445, k ∈ recordsThrough k ↔
    k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ)

def H2 : Prop :=
  ∀ k, 445 < k → (k ∈ recordsThrough k ↔
    ∃ m, 112 ≤ m ∧ m ∈ recordsThrough m ∧ k = 4 * m)

section

private theorem count_congr_below {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {n : ℕ} (h : ∀ k < n, p k ↔ q k) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (h k)

private theorem first_entry (h : H1) {i k : ℕ} (hk : k ≤ 445)
    (hmem : k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
    (hc : Nat.count (fun j =>
      j ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ)) k = i) :
    a (i + 1) = k := by
  have heq := count_congr_below (n := k) (fun j hj => h j (by omega))
  simpa [a, heq, hc] using
    Nat.nth_count (p := fun j => j ∈ recordsThrough j) ((h k hk).mpr hmem)

private theorem count_scaled {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ k, 445 < k → (p k ↔ ∃ j, 112 ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : 112 ≤ m) :
    Nat.count p (4 * m) + Nat.count p 112 = Nat.count p m + Nat.count p 446 := by
  let mid := (range m).filter fun j => 112 ≤ j ∧ p j
  let f := fun j : ℕ => 4 * j
  have split_scaled : (range (4 * m)).filter p = (range 446).filter p ∪ mid.image f := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_image, mid, f, and_assoc]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases small : k < 446
      · exact Or.inl ⟨small, hp⟩
      · obtain ⟨j, hj, hjp, rfl⟩ := (h k (by omega)).mp hp
        exact Or.inr ⟨j, by omega, hj, hjp, rfl⟩
    · rintro (⟨hlt, hp⟩ | ⟨j, hjlt, hj, hjp, rfl⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, (h (4 * j) (by omega)).mpr ⟨j, hj, hjp, rfl⟩⟩
  have split_unscaled : (range m).filter p = (range 112).filter p ∪ mid := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mid, and_assoc]
    by_cases hk : p k <;> simp [hk] <;> omega
  have hd1 : Disjoint ((range 446).filter p) (mid.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range] at hk₁
    simp only [mem_image, mem_filter, mem_range, mid, f] at hk₂
    obtain ⟨j, ⟨_, hj, _⟩, rfl⟩ := hk₂
    omega
  have hd2 : Disjoint ((range 112).filter p) mid := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range, mid] at hk₁ hk₂
    omega
  have scaledCount : Nat.count p (4 * m) = Nat.count p 446 + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_scaled,
      card_union_of_disjoint hd1]
    rw [card_image_of_injective mid (show Function.Injective f from fun x y hxy => by
      dsimp [f] at hxy
      omega)]
  have baseCount : Nat.count p m = Nat.count p 112 + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_unscaled,
      card_union_of_disjoint hd2]
  omega
end 
end OMA.R_oeis_a395008_R1
end
-- STEP oeis-a395008.R1.H1
example : OMA.R_oeis_a395008_R1.H1 := by
  unfold OMA.R_oeis_a395008_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a395008.R1.H1
-- END oeis-a395008.R1

-- ANC S oeis-a395522
section

/-!
# Eventual constancy of the periods of iterated Fibonacci functions

In OEIS A395522 (Jianing Song), the entry in row m and column k is the
least positive input period of the m-fold Fibonacci function modulo k.
Both row and column numbering begin at one, and the input runs over the
nonnegative integers, starting with F(0) = 0 and F(1) = 1.
The conjecture asks for a single least period for every sufficiently late
row of each fixed column.

Source: https://oeis.org/A395522
-/

namespace OMA.S_oeis_a395522

/-- Apply the Fibonacci function m times to the input x. -/
def iterFib : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => Nat.fib (iterFib m x)

/-- Shifting the input by t leaves every value unchanged modulo k. -/
def isPeriod (m k t : ℕ) : Prop :=
  ∀ x : ℕ, iterFib m (x + t) % k = iterFib m x % k

theorem main : ∀ k : ℕ, 0 < k → ∃ N t : ℕ, 0 < N ∧ 0 < t ∧
    ∀ m : ℕ, N ≤ m → isPeriod m k t ∧
      ∀ s : ℕ, 0 < s → isPeriod m k s → t ≤ s := by
  sorry

end OMA.S_oeis_a395522


end

-- BEGIN oeis-a395522.R1
section

/-!
# Input periods of the iterated Fibonacci function

The hypotheses concern the ordinary Pisano chain, a divisibility bound on
periods, the fixed endpoint, and a comparison in rows four and five. This
file proves how to transport those two rows to every later row.

The period is taken in the input of the Fibonacci function.
Source: https://oeis.org/A395522
-/

namespace OMA.R_oeis_a395522_R1

open OMA.S_oeis_a395522

/-- Fulton and Morris's iteration theorem. Each step is the least positive
input modulus determining the Fibonacci residue at the preceding modulus. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → ∃ (s a : ℕ) (c : ℕ → ℕ), c 0 = k ∧ c s = 24 * 5 ^ a ∧
    c (s + 1) = 24 * 5 ^ a ∧ ∀ i : ℕ, i ≤ s →
      0 < c (i + 1) ∧
      (∀ x y : ℕ, x % c (i + 1) = y % c (i + 1) → Nat.fib x % c i = Nat.fib y % c i) ∧
      ∀ t : ℕ, 0 < t →
        (∀ x y : ℕ, x % t = y % t → Nat.fib x % c i = Nat.fib y % c i) → c (i + 1) ≤ t

/-- The rank and sign bound for a chain of ordinary least Pisano periods.
The endpoint exponent is forced by the chain, and every late positive
period must be divisible by half that endpoint. -/
def H2 : Prop :=
  ∀ (s a : ℕ) (c : ℕ → ℕ), 1 < c 0 → c s = 24 * 5 ^ a →
    (∀ i : ℕ, i < s →
      0 < c (i + 1) ∧
      (∀ x y : ℕ, x % c (i + 1) = y % c (i + 1) → Nat.fib x % c i = Nat.fib y % c i) ∧
      ∀ t : ℕ, 0 < t →
        (∀ x y : ℕ, x % t = y % t → Nat.fib x % c i = Nat.fib y % c i) → c (i + 1) ≤ t) →
    ∀ m d : ℕ, s + 4 ≤ m → 0 < d → isPeriod m (c 0) d → 12 * 5 ^ a ∣ d

/-- At the fixed endpoint, rows four and five give the same half-shift test
for every function of the residue. This is the signed-edge calculation on
the five reachable residues modulo 24 and the fibres modulo a power of 5. -/
def H3 : Prop :=
  ∀ (a : ℕ) (h : ℕ → ℕ),
    (∀ x y : ℕ, x % (24 * 5 ^ a) = y % (24 * 5 ^ a) → h x = h y) →
    ((∀ x : ℕ, h (iterFib 4 (x + 12 * 5 ^ a)) = h (iterFib 4 x)) ↔
     (∀ x : ℕ, h (iterFib 5 (x + 12 * 5 ^ a)) = h (iterFib 5 x)))

theorem iterFib_add (r n x : ℕ) :
    iterFib (r + n) x = iterFib r (iterFib n x) := by
  induction r with
  | zero => simp [iterFib]
  | succ r ih =>
    rw [Nat.succ_add]
    change Nat.fib (iterFib (r + n) x) = Nat.fib (iterFib r (iterFib n x))
    exact congrArg Nat.fib ih

theorem iterFib_inner (n x : ℕ) :
    iterFib (n + 1) x = iterFib n (Nat.fib x) := by
  exact iterFib_add n 1 x

/-- Descend a chain of input moduli from one endpoint residue. -/
theorem descend (c : ℕ → ℕ) (s : ℕ) :
    (∀ i : ℕ, i < s → ∀ x y : ℕ, x % c (i + 1) = y % c (i + 1) →
      Nat.fib x % c i = Nat.fib y % c i) →
    ∀ x y : ℕ, x % c s = y % c s → iterFib s x % c 0 = iterFib s y % c 0 := by
  induction s with
  | zero =>
    intro _ x y h
    exact h
  | succ s ih =>
    intro steps x y h
    rw [iterFib_inner s x, iterFib_inner s y]
    apply ih (fun i hi => steps i (by omega))
    exact steps s (by omega) x y h

theorem fixed_congr (a : ℕ)
    (fixed : ∀ x y : ℕ, x % (24 * 5 ^ a) = y % (24 * 5 ^ a) →
      Nat.fib x % (24 * 5 ^ a) = Nat.fib y % (24 * 5 ^ a)) (j : ℕ) :
    ∀ x y : ℕ, x % (24 * 5 ^ a) = y % (24 * 5 ^ a) →
      iterFib j x % (24 * 5 ^ a) = iterFib j y % (24 * 5 ^ a) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    intro x y h
    exact fixed _ _ (ih x y h)

/-- A period must be at least the second positive multiple when the first
positive multiple has been excluded. -/
theorem second_multiple {D t : ℕ} (ht : 0 < t) (hd : D ∣ t) (hne : t ≠ D) :
    2 * D ≤ t := by
  obtain ⟨j, rfl⟩ := hd
  cases j with
  | zero => simp at ht
  | succ j =>
    cases j with
    | zero => simp at hne
    | succ j =>
      rw [Nat.mul_comm 2 D]
      exact Nat.mul_le_mul_left D (by omega)
end OMA.R_oeis_a395522_R1
end
-- STEP oeis-a395522.R1.H1
example : OMA.R_oeis_a395522_R1.H1 := by
  unfold OMA.R_oeis_a395522_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a395522.R1.H1
-- STEP oeis-a395522.R1.H2
example : OMA.R_oeis_a395522_R1.H2 := by
  unfold OMA.R_oeis_a395522_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a395522.R1.H2
-- STEP oeis-a395522.R1.H3
example : OMA.R_oeis_a395522_R1.H3 := by
  unfold OMA.R_oeis_a395522_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a395522.R1.H3
-- END oeis-a395522.R1

-- ANC S oeis-a397683
section

/-!
# A397683: units x, x + 1 modulo m with equal multiplicative orders

Source: https://oeis.org/A397683

A397683 is a(n) = f(2n - 1), where f(1) = 1 and otherwise f(m) is the number of x with
1 <= x < m such that gcd(x, m) = gcd(x + 1, m) = 1 and ord_m(x) = ord_m(x + 1).
Its comments state the conjecture: for odd m, f(m) = 0 iff m is a power of 3 or a power of 7.

Conventions:
* ord_m(x) is the multiplicative order of x modulo m: `orderOf (x : ZMod m)`. Both x and x + 1
  are units modulo m here, so these orders are the usual (positive) multiplicative orders.
* f(1) = 1, so 1 = 3^0 does not count as a power of 3: the powers of 3 and 7 are `3 ^ k`, `7 ^ k`
  with `k ≥ 1` (the only zeros of f are at m ≥ 2).
-/

namespace OMA.S_oeis_a397683

/-- `f` of A397683. -/
noncomputable def f (m : ℕ) : ℕ :=
  if m = 1 then 1 else
    ((Finset.Ico 1 m).filter (fun x => Nat.Coprime x m ∧ Nat.Coprime (x + 1) m ∧
      orderOf (x : ZMod m) = orderOf ((x + 1 : ℕ) : ZMod m))).card

/-- For odd `m`, `f m = 0` iff `m` is a power of 3 or a power of 7 (with exponent at least 1). -/
theorem main : ∀ m : ℕ, Odd m → (f m = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ (m = 3 ^ k ∨ m = 7 ^ k)) := by
  sorry

end OMA.S_oeis_a397683


end

-- BEGIN oeis-a397683.R1
section

-- Reduction oeis-a397683.R1 of step oeis-a397683
-- Credit: @Ciphore
-- The two directions of the conjectured equivalence are independent mathematics, and the
-- witness-existence direction itself splits by the prime structure of the modulus:
-- prime powers (cyclic-group combinatorics), moduli with two distinct primes (CRT lifting),
-- and the two obstructed prime powers 3^k and 7^k.

namespace OMA.R_oeis_a397683_R1

open OMA.S_oeis_a397683

/-- The prime-power witness core: for every odd prime `p` other than `3` and `7` and every
    exponent `a ≥ 1`, some pair of consecutive units modulo `p^a` has equal multiplicative
    orders. This is the cyclic-group heart of the problem. -/
def H1 : Prop := ∀ p a : ℕ, p.Prime → Odd p → p ≠ 3 → p ≠ 7 → 1 ≤ a → f (p ^ a) ≠ 0

/-- The composite-modulus witness core: whenever two distinct primes divide the odd modulus,
    consecutive equal-order units exist. This is the independent CRT-lifting heart. -/
def H2 : Prop := ∀ m : ℕ, Odd m →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) → f m ≠ 0

/-- The `3`-power obstruction: no consecutive units modulo `3^k` share a multiplicative order. -/
def H3 : Prop := ∀ k : ℕ, 1 ≤ k → f (3 ^ k) = 0

/-- The `7`-power obstruction: no consecutive units modulo `7^k` share a multiplicative order. -/
def H4 : Prop := ∀ k : ℕ, 1 ≤ k → f (7 ^ k) = 0

/-- Every natural number `m > 1` with no two distinct prime divisors is a prime power. -/
theorem prime_power_of_one_prime (m : ℕ) (hm : 1 < m)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m) :
    ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ m = p ^ a := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have ha : 1 ≤ m.factorization p :=
    Nat.succ_le_of_lt (hp.factorization_pos_of_dvd hm0 hpm)
  set a := m.factorization p with ha_def
  have hpa_dvd : p ^ a ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr (le_refl a)
  set s := m / p ^ a with hs_def
  have hdecomp : m = p ^ a * s := (Nat.mul_div_cancel' hpa_dvd).symm
  have hs0 : 0 < s := by
    apply Nat.div_pos (Nat.le_of_dvd (by omega) hpa_dvd) (pow_pos hp.pos a)
  by_cases hs1 : s = 1
  · exact ⟨p, a, hp, ha, by rw [hdecomp, hs1, mul_one]⟩
  · exfalso
    have hs2 : 1 < s := by omega
    obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
    have hqm : q ∣ m := hqs.trans (Nat.div_dvd_of_dvd hpa_dvd)
    by_cases hpq : p = q
    · subst hpq
      have hpdvd : p ^ (a + 1) ∣ m := by
        obtain ⟨t, ht⟩ := hqs
        rw [hdecomp, ht]
        use t
        ring_nf
      have hle : a + 1 ≤ m.factorization p :=
        (hp.pow_dvd_iff_le_factorization hm0).mp hpdvd
      omega
    · exact h ⟨p, q, hp, hq, hpq, hpm, hqm⟩
end OMA.R_oeis_a397683_R1
end
-- STEP oeis-a397683.R1.H3
example : OMA.R_oeis_a397683_R1.H3 := by
  unfold OMA.R_oeis_a397683_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a397683.R1.H3
-- STEP oeis-a397683.R1.H4
example : OMA.R_oeis_a397683_R1.H4 := by
  unfold OMA.R_oeis_a397683_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a397683.R1.H4
-- END oeis-a397683.R1

-- BEGIN oeis-a397683.R1.H2.R1
section

-- Continues Ciphore's reduction for OEIS A397683.
namespace OMA.R_oeis_a397683_R1_H2_R1



theorem equal_order_of_square {M : Type*} [Monoid M] {x y : M}
    (hx : 2 ∣ orderOf x) (hy : 2 ∣ orderOf y) (h : orderOf (x^2) = orderOf (y^2)) :
    orderOf x = orderOf y := by
  rw [orderOf_pow_of_dvd (by decide) hx, orderOf_pow_of_dvd (by decide) hy] at h
  omega

theorem multiple21 (m : ℕ) (ho : Odd m) (hm : 21 ∣ m) : OMA.S_oeis_a397683.f m ≠ 0 := by
  obtain ⟨k,rfl⟩ := ho
  let m := 2*k+1
  have hmpos : 0 < m := by dsimp [m]; omega
  have h21 : 21 ≤ m := Nat.le_of_dvd hmpos hm
  have hc : k.Coprime m := by simp [m, Nat.mul_comm]
  have hc' : (k+1).Coprime m := by
    apply Nat.Coprime.symm
    change Nat.Coprime (2*k+1) (k+1)
    rw [show 2*k+1 = k+(k+1) by omega]
    simp
  have hs : (k : ZMod m) + (k+1 : ℕ) = 0 := by
    exact_mod_cast (show ((k+(k+1) : ℕ) : ZMod m) = 0 by
      rw [show k+(k+1) = m by dsimp [m]; omega]; simp)
  have h3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 21) hm
  have h7 : 7 ∣ m := dvd_trans (by decide : 7 ∣ 21) hm
  have e3 : ((k+1 : ℕ) : ZMod 3) = 2 := by
    apply (ZMod.natCast_eq_natCast_iff (k+1) 2 3).2
    change (k+1)%3 = 2%3
    dsimp [m] at h3; omega
  have e7 : (k : ZMod 7) = 3 := by
    apply (ZMod.natCast_eq_natCast_iff k 3 7).2
    change k%7 = 3%7
    dsimp [m] at h7; omega
  have hdiv3 := orderOf_map_dvd (ZMod.castHom h3 (ZMod 3)).toMonoidHom ((k+1 : ℕ) : ZMod m)
  have hdiv7 := orderOf_map_dvd (ZMod.castHom h7 (ZMod 7)).toMonoidHom (k : ZMod m)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_natCast, e3, e7] at hdiv3 hdiv7
  have o3 : orderOf (2 : ZMod 3) = 2 := by apply orderOf_eq_prime <;> decide
  have o7 : orderOf (3 : ZMod 7) = 6 := by
    apply (orderOf_eq_iff (by decide)).2
    refine ⟨by decide, ?_⟩
    intro i hi hi0
    interval_cases i <;> decide
  rw [o3] at hdiv3
  rw [o7] at hdiv7
  have he := equal_order_of_square ((by decide : 2 ∣ 6).trans hdiv7) hdiv3 (by
    rw [show (k : ZMod m) = -((k+1 : ℕ) : ZMod m) from eq_neg_of_add_eq_zero_left hs, neg_sq])
  change OMA.S_oeis_a397683.f m ≠ 0
  rw [OMA.S_oeis_a397683.f, if_neg (by omega)]
  exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr (by dsimp [m] at *; omega), hc, hc', he⟩⟩)





theorem extend {a b : ℕ} (ha : 1 < a) (hb : Odd b) (hc : a.Coprime b)
    (v : ZMod a) (hv : IsUnit v) (hw : IsUnit (v+1))
    (he : orderOf v = orderOf (v+1)) (h2 : 2 ∣ orderOf v) :
    OMA.S_oeis_a397683.f (a*b) ≠ 0 := by
  obtain ⟨k,rfl⟩ := hb
  let b := 2*k+1
  have hbpos : 0 < b := by dsimp [b]; omega
  have hm : 1 < a*b := by nlinarith
  let : NeZero (a*b) := ⟨by omega⟩
  let e := ZMod.chineseRemainder hc
  let y : ZMod (a*b) := e.symm (v,(k : ZMod b))
  have ey : e y = (v,(k : ZMod b)) := e.apply_symm_apply _
  have ey' : e (y+1) = (v+1,(k : ZMod b)+1) := by rw [map_add, ey, map_one]; rfl
  have neg : (k : ZMod b) = -((k : ZMod b)+1) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, show k+(k+1)=b by dsimp [b]; omega]
    simp
  have hsq : orderOf (v^2) = orderOf ((v+1)^2) := by
    rw [orderOf_pow_of_dvd (by decide) h2, orderOf_pow_of_dvd (by decide) (he ▸ h2), he]
  have eqord : orderOf y = orderOf (y+1) := by
    rw [← e.toMulEquiv.orderOf_eq y, ← e.toMulEquiv.orderOf_eq (y+1)]
    change orderOf (e y) = orderOf (e (y+1))
    rw [ey, ey']
    apply equal_order_of_square
    · rw [Prod.orderOf_mk]; exact h2.trans (Nat.dvd_lcm_left ..)
    · rw [Prod.orderOf_mk]; exact (he ▸ h2).trans (Nat.dvd_lcm_left ..)
    · simp only [Prod.pow_mk, Prod.orderOf_mk, hsq]
      rw [show (k : ZMod b)^2 = ((k : ZMod b)+1)^2 by conv_lhs => rw [neg, neg_sq]]
  have hku : IsUnit (k : ZMod b) := (ZMod.isUnit_iff_coprime ..).2 (by simp [b,Nat.mul_comm])
  have hku' : IsUnit ((k : ZMod b)+1) := by
    have hu : IsUnit (-((k : ZMod b)+1)) := neg ▸ hku
    simpa only [neg_neg] using hu.neg
  have uy : IsUnit y := by
    have h : IsUnit (e y) := by rw [ey]; exact Prod.isUnit_iff.mpr ⟨hv,hku⟩
    simpa using h.map e.symm.toMonoidHom
  have uy' : IsUnit (y+1) := by
    have h : IsUnit (e (y+1)) := by rw [ey']; exact Prod.isUnit_iff.mpr ⟨hw,hku'⟩
    simpa using h.map e.symm.toMonoidHom
  have hval := ZMod.natCast_zmod_val y
  have c1 := (ZMod.isUnit_iff_coprime y.val (a*b)).1 (by rwa [hval])
  have c2 := (ZMod.isUnit_iff_coprime (y.val+1) (a*b)).1 (by rwa [Nat.cast_add_one, hval])
  have hy0 : y.val ≠ 0 := by intro h; simpa [h, Nat.Coprime, Nat.ne_of_gt hm] using c1
  change OMA.S_oeis_a397683.f (a*b) ≠ 0
  rw [OMA.S_oeis_a397683.f, if_neg (by omega)]
  exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨y.val, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, ZMod.val_lt y⟩, c1, c2, by simpa [hval] using eqord⟩⟩)

-- A prime-field pair of consecutive primitive roots suffices for H1
-- (S. D. Cohen, Pairs of primitive roots, Mathematika 32, 1985).
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → p ≠ 3 → p ≠ 7 →
  ∃ v : ZMod p, IsUnit v ∧ IsUnit (v+1) ∧
    orderOf v = orderOf (v+1) ∧ 2 ∣ orderOf v

-- Only the common even order needs to lift. No choice of primitive root
-- or prescribed order upstairs is required.
def H2 : Prop := ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n →
  (∃ v : ZMod p, IsUnit v ∧ IsUnit (v+1) ∧
    orderOf v = orderOf (v+1) ∧ 2 ∣ orderOf v) →
  ∃ v : ZMod (p^n), IsUnit v ∧ IsUnit (v+1) ∧
    orderOf v = orderOf (v+1) ∧ 2 ∣ orderOf v
end OMA.R_oeis_a397683_R1_H2_R1
end
-- STEP oeis-a397683.R1.H2.R1.H1
example : OMA.R_oeis_a397683_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a397683_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a397683.R1.H2.R1.H1
-- STEP oeis-a397683.R1.H2.R1.H2
example : OMA.R_oeis_a397683_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a397683_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a397683.R1.H2.R1.H2
-- END oeis-a397683.R1.H2.R1

-- ANC S oeis-a400795
section

/-!
# A400795: infinitude and natural density of strongly nontriangular numbers

Source: https://oeis.org/A400795
T. K. Petersen, J. Validashti and C. Wayland, *Strongly Nontriangular Numbers*.
Formalization: Codex for @dwilfand-sys.
Credit: @dwilfand-sys

The set is the complement in the positive integers of 1 and the values P(i,j)
with both side lengths greater than 1. The density uses the initial segment
from 1 through N inclusive.
-/

namespace OMA.S_oeis_a400795

def triangleCount (i j : ℕ) : ℕ :=
  (i * j + i + j - Nat.gcd i j) / 2

def stronglyNontriangular : Set ℕ :=
  {n | 0 < n ∧ n ≠ 1 ∧
    ¬ ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ triangleCount i j = n}

noncomputable def initialCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => n ∈ stronglyNontriangular).card

theorem main :
    stronglyNontriangular.Infinite ∧
    Filter.Tendsto (fun N : ℕ => (initialCount N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a400795


end

-- BEGIN oeis-a400795.R1
section

/-!
Source: https://oeis.org/A400795
Petersen, Validashti and Wayland defined the exceptional set. This reduction
follows the prime and large-gcd arguments in the A400795 research manuscripts
at dwilfand-sys/open-math-agents, commit 5d37e98de434449bfaf25b6919061e3d5d4cd9f4.
Credit: @dwilfand-sys

For infinitude, candidate primes impose local conditions which force every
representation to have a large gcd. A separate sieve estimate supplies
candidates avoiding all triples in the resulting factor equation.
For density, a suitable prime divisor of n+1 constructs an explicit pair.
-/

namespace OMA.R_oeis_a400795_R1

open OMA.S_oeis_a400795

def H1 : Prop :=
  ∀ p a b y : ℕ, p.Prime → 3 < p → p % 3 = 1 →
    (∀ d : ℕ, d ∣ 4*p+1 → d % 4 ≠ 3) →
    (∀ d : ℕ, 1 < d → d ≤ y → ¬ d ∣ 2*p-1) →
    1 < a → 1 < b → triangleCount a b = 2*p-1 →
    y < a.gcd b ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      2*(2*p-1) = (a.gcd b)^2*(u*v) + (a.gcd b)*(u+v-1)

/-- Select candidates outside the count of positive large-gcd triples. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p y : ℕ, B < p ∧ p.Prime ∧ 3 < p ∧ p % 3 = 1 ∧
    (∀ d : ℕ, d ∣ 4*p+1 → d % 4 ≠ 3) ∧
    (∀ d : ℕ, 1 < d → d ≤ y → ¬ d ∣ 2*p-1) ∧
    ∀ g u v : ℕ, y < g → 0 < u → 0 < v →
      2*(2*p-1) ≠ g^2*(u*v) + g*(u+v-1)

def H3 : Prop :=
  ∀ n q : ℕ, q.Prime → 2 < q → q < n+1 → q ∣ n+1 →
    Nat.Coprime (q-1) (2*n+1) →
    1 < q-1 ∧ 1 < 2*((n+1)/q)-1 ∧
      triangleCount (q-1) (2*((n+1)/q)-1) = n

def H4 : Prop :=
  let witnesses := fun n : ℕ => (Finset.range (n+1)).filter fun q =>
    q.Prime ∧ 2 < q ∧ q ∣ n+1 ∧ Nat.Coprime (q-1) (2*n+1)
  let miss := fun N : ℕ => ((Finset.Icc 1 N).filter fun n => witnesses n = ∅).card
  Filter.Tendsto (fun N : ℕ => (miss N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)
end OMA.R_oeis_a400795_R1
end
-- STEP oeis-a400795.R1.H1
example : OMA.R_oeis_a400795_R1.H1 := by
  unfold OMA.R_oeis_a400795_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a400795.R1.H1
-- STEP oeis-a400795.R1.H3
example : OMA.R_oeis_a400795_R1.H3 := by
  unfold OMA.R_oeis_a400795_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a400795.R1.H3
-- END oeis-a400795.R1

-- ANC S opg-3-edge-coloring-conjecture
section

/-!
# 3-Edge-Coloring Conjecture

Source: https://www.openproblemgarden.org/op/3_edge_coloring_conjecture
Credit: @lzvxck

The source states the conjecture and then its reformulation via 4-flows:
"Suppose `G` is a cubic graph with a nowhere-zero 4-flow, then there is an edge `e ∈ E(G)` such
that `G - e` has a nowhere-zero 4-flow." This file states that 4-flow form. (By Tutte, a cubic
graph has a nowhere-zero 4-flow iff it is 3-edge-colourable, and `G - e` has a nowhere-zero
4-flow iff the cubic graph homeomorphic to it does, which gives the first form.) The
hypotheses of the first form, `G` connected with `|V(G)| > 2`, are kept: without them the
empty graph would be a trivial counterexample (it has a 4-flow but no edge).

Conventions: graphs are finite multigraphs (parallel edges and loops allowed, as is usual in
flow theory): a finite vertex type `V`, a finite edge type `E`, and for each edge `e` a tail
`src e` and a head `tgt e` (a reference orientation; reversing an edge negates its flow value,
so the choice is immaterial). Cubic means every vertex has degree 3, a loop counting twice.
A nowhere-zero 4-flow is `f : E → ℤ` with `0 < |f e| < 4` on every edge and, at every vertex,
total inflow equal to total outflow. A nowhere-zero 4-flow of `G - e` is the same as
`f : E → ℤ` with `f e = 0`, `0 < |f d| < 4` for every other edge `d`, and conservation at
every vertex.
-/

namespace OMA.S_opg_3_edge_coloring_conjecture

/-- The simple graph recording which distinct vertices are joined by an edge; it is connected
exactly when the multigraph is connected. -/
def underlying {V E : Type*} (src tgt : E → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e, src e = u ∧ tgt e = v

/-- Conservation of `f` at every vertex of the multigraph `(V, E, src, tgt)`. -/
def IsConservative {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (f : E → ℤ) : Prop :=
  ∀ v, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e =
    ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e

/-- **3-edge-coloring conjecture (4-flow form).** If a finite connected cubic multigraph with
more than two vertices has a nowhere-zero 4-flow, then for some edge `e`, `G - e` has a
nowhere-zero 4-flow. -/
theorem main : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f := by
  sorry

end OMA.S_opg_3_edge_coloring_conjecture


end

-- BEGIN opg-3-edge-coloring-conjecture.R1
section

-- Reduction opg-3-edge-coloring-conjecture.R1 of the 3-edge-coloring conjecture (4-flow form).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the classical digon reduction: if a cubic multigraph with a nowhere-zero 4-flow has two
-- parallel edges e1, e2 between distinct vertices u, v, push the flow of e1 around the 2-cycle
-- e1 e2. Then e1 carries 0 and e2 carries, up to sign, the flow of the third edge at u, which is
-- nonzero and below 4, so G - e1 has a nowhere-zero 4-flow. H2 is the open rest: cubic
-- multigraphs without parallel edges (loops are excluded by any nowhere-zero flow anyway).

namespace OMA.R_opg_3_edge_coloring_conjecture_R1

open OMA.S_opg_3_edge_coloring_conjecture

/-- The digon case: a cubic multigraph with a nowhere-zero 4-flow and two parallel non-loop
edges has an edge `e` such that `G - e` has a nowhere-zero 4-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- The open core: connected cubic multigraphs with more than two vertices and no two parallel
non-loop edges. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    ¬ (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f
end OMA.R_opg_3_edge_coloring_conjecture_R1
end
-- STEP opg-3-edge-coloring-conjecture.R1.H1
example : OMA.R_opg_3_edge_coloring_conjecture_R1.H1 := by
  unfold OMA.R_opg_3_edge_coloring_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-3-edge-coloring-conjecture.R1.H1
-- END opg-3-edge-coloring-conjecture.R1

-- ANC S opg-adams-conjecture
section

/-!
# Ádám's Conjecture

Source: https://www.openproblemgarden.org/op/adams_conjecture
Credit: @LordMike

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The Open Problem Garden page (posted by fhavet) states: 'Conjecture: Every digraph with at least
one directed cycle has an arc whose reversal reduces the number of directed cycles.' It notes that
the conjecture fails for multigraphs (counterexamples of Grinberg, Jirásek and Thomassen) and that
it 'remains open for tournaments': 'Conjecture: Every tournament that is not transitive has an arc
whose reversal reduces the number of directed cycles.' The problem was posed by András Ádám
(Problem 2 in Theory of Graphs and its Applications, Prague 1964).

This file formalizes the tournament version, the form that the source describes as open. The
general digraph version is not stated: the literature records a 2023 family of strongly 2-connected
oriented graphs that are counterexamples to it, so only the tournament case stays open.

Modelling choices:
* A tournament is a relation `adj` on `Fin n` that is irreflexive, such that for distinct `i j`
  exactly one of `adj i j`, `adj j i` holds.
* A directed cycle is a directed cycle subgraph, i.e. its set of arcs. Concretely a cycle is
  given by a duplicate-free list `l` of at least 3 vertices with `l[i] -> l[i+1]` and
  `l[last] -> l[0]` all arcs (the arcs are the pairs of `l.zip (l.rotate 1)`). Two lists
  differing by a rotation give the same arc set, so they count as one cycle. Cycles of length 2 do
  not occur in tournaments (also after reversal), so requiring length at least 3 is harmless.
* The number of cycles is the `Set.ncard` of the set of such arc sets; this set is finite (it
  lives in the power set of `Fin n x Fin n`), so `ncard` is the true count.
* Reversing the arc `a -> b` gives the relation `reverse adj a b`, again a tournament.
* 'Not transitive' is taken literally: the relation `adj` is not transitive.
-/

namespace OMA.S_opg_adams_conjecture

/-- The arc sets of the directed cycles (of length at least 3) of the digraph `adj` on `Fin n`. -/
def cycles {n : ℕ} (adj : Fin n → Fin n → Prop) : Set (Finset (Fin n × Fin n)) :=
  {C | ∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
    (∀ p ∈ l.zip (l.rotate 1), adj p.1 p.2) ∧ C = (l.zip (l.rotate 1)).toFinset}

/-- Reversal of the arc `a -> b`. -/
def reverse {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n) : Fin n → Fin n → Prop :=
  fun x y => (adj x y ∧ ¬ (x = a ∧ y = b)) ∨ (x = b ∧ y = a)

/-- Ádám's conjecture for tournaments: every non-transitive tournament has an arc whose reversal
decreases the number of directed cycles. -/
theorem main : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  sorry

end OMA.S_opg_adams_conjecture


end

-- BEGIN opg-adams-conjecture.R1
section

/-!
Reduction opg-adams-conjecture.R1: Ádám's conjecture for tournaments, split by degrees.

H1 is the case of tournaments having a vertex of in-degree 1 or out-degree 1 that lies on a
directed cycle. Reversing its unique in-arc (out-arc) turns it into a source (sink); then every
cycle of the new tournament is a cycle of the old one, and the old cycles through that vertex are
lost, so the number of cycles drops. This is an easy known case, not progress on the conjecture.
H2 is the open remainder: non-transitive tournaments in which no vertex lying on a directed cycle
has in-degree 1 or out-degree 1 (for instance all strong tournaments of minimum semidegree 2).
-/

namespace OMA.R_opg_adams_conjecture_R1

open OMA.S_opg_adams_conjecture (cycles reverse)

/-- Ádám's conjecture for tournaments with a vertex of in- or out-degree one on a cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- The open remainder: no vertex on a directed cycle has in-degree 1 or out-degree 1. -/
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard
end OMA.R_opg_adams_conjecture_R1
end
-- STEP opg-adams-conjecture.R1.H1
example : OMA.R_opg_adams_conjecture_R1.H1 := by
  unfold OMA.R_opg_adams_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-adams-conjecture.R1.H1
-- END opg-adams-conjecture.R1

-- ANC S opg-antidirected-trees-in-digraphs
section

/-!
# Antidirected trees in digraphs

Source: https://www.openproblemgarden.org/op/antidirected_trees_in_digraphs
Credit: @LAPRAI

An antidirected tree is an orientation of a tree in which every vertex has either in-degree `0`
or out-degree `0`. Conjecture (Addario-Berry, Havet, Linhares Sales, Reed, Thomassé): let `D` be
a digraph. If `|A(D)| > (k - 2) |V(D)|`, then `D` contains every antidirected tree of order `k`.

## Encoding

* `D` is a Mathlib `Digraph` on a finite vertex type, loopless (no parallel arcs by
  construction; opposite arcs are allowed, as in symmetric digraphs). `|A(D)|` is the number
  of ordered pairs `(u, v)` with an arc `u → v`. The inequality is taken in `ℤ`.
* An oriented tree of order `k` is a `Digraph` `T` on `Fin k`, with no loops and no pair of
  opposite arcs, whose underlying undirected graph `SimpleGraph.fromRel T.Adj` is a tree.
  It is antidirected if every vertex has in-degree `0` or out-degree `0`.
* `D` contains `T` if there is an injective map `f : Fin k → V` sending each arc `a → b` of `T`
  to an arc `f a → f b` of `D`.
-/

namespace OMA.S_opg_antidirected_trees_in_digraphs

/-- `T` is an antidirected tree (on `Fin k`). -/
def IsAntidirectedTree {k : ℕ} (T : Digraph (Fin k)) : Prop :=
  (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ (SimpleGraph.fromRel T.Adj).IsTree ∧
    ∀ v, (∀ u, ¬ T.Adj u v) ∨ (∀ w, ¬ T.Adj v w)

/-- **Conjecture (Addario-Berry, Havet, Linhares Sales, Reed, Thomassé).** -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ),
    (∀ v, ¬ D.Adj v v) →
    ((k : ℤ) - 2) * (Fintype.card V : ℤ) <
      ((Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card : ℤ) →
    ∀ T : Digraph (Fin k), IsAntidirectedTree T →
      ∃ f : Fin k → V, Function.Injective f ∧ ∀ a b, T.Adj a b → D.Adj (f a) (f b) := by
  sorry

end OMA.S_opg_antidirected_trees_in_digraphs


end

-- BEGIN opg-antidirected-trees-in-digraphs.R1
section

-- Reduction opg-antidirected-trees-in-digraphs.R1 of Antidirected trees in digraphs
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_antidirected_trees_in_digraphs_R1

open OMA.S_opg_antidirected_trees_in_digraphs

-- Finite sparsity-circuit extraction, by minimizing the vertex set and
-- then retaining exactly d times its order plus one arcs.
-- This elementary step has a complete proof in the accompanying scratch file.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (d : ℕ),
    d * Fintype.card V < (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card →
    ∃ (W : Type) (_hW : Fintype W) (_hEq : DecidableEq W) (G : Digraph W) (_hG : DecidableRel G.Adj)
      (e : W ↪ V),
      (∀ a b, G.Adj a b → D.Adj (e a) (e b)) ∧
      (Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2)).card =
        d * Fintype.card W + 1 ∧
      ∀ S : Finset W, S ≠ Finset.univ →
        (Finset.univ.filter (fun p : W × W =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2)).card ≤ d * S.card

-- The remaining embedding problem only concerns sparsity circuits:
-- precisely one arc above the threshold, with every proper induced
-- subdigraph at or below the threshold.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ), 2 ≤ k →
    (∀ v, ¬ D.Adj v v) →
    (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).card =
      (k - 2) * Fintype.card V + 1 →
    (∀ S : Finset V, S ≠ Finset.univ →
      (Finset.univ.filter (fun p : V × V =>
        p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2)).card ≤ (k - 2) * S.card) →
    ∀ T : Digraph (Fin k), IsAntidirectedTree T →
      ∃ f : Fin k → V, Function.Injective f ∧
        ∀ a b, T.Adj a b → D.Adj (f a) (f b)
end OMA.R_opg_antidirected_trees_in_digraphs_R1
end
-- STEP opg-antidirected-trees-in-digraphs.R1.H1
example : OMA.R_opg_antidirected_trees_in_digraphs_R1.H1 := by
  unfold OMA.R_opg_antidirected_trees_in_digraphs_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-antidirected-trees-in-digraphs.R1.H1
-- END opg-antidirected-trees-in-digraphs.R1
