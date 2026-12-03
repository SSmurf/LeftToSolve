import Mathlib
import FormalConjectures.ErdosProblems.«142»
set_option maxHeartbeats 40000

-- ANC R Erdos142.erdos_142.variants.lower.R6
section

-- Reduction Erdos142.erdos_142.variants.lower.R6 of Erdős Problem 142 — lower
-- Credit: @zangetsu787
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6

open Asymptotics Erdos142 Filter
open scoped Topology

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)

lemma blockDensity_antitone {k : ℕ} (hk : 1 < k) : Antitone (fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
  intro i j hij
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : (r k (4 ^ (i + t)) : ℝ) ≤ (4 : ℝ) ^ t * r k (4 ^ i) := by
    exact_mod_cast (show r k (4 ^ (i + t)) ≤ 4 ^ t * r k (4 ^ i) by
      rw [pow_add, mul_comm]
      exact r_mul_le hk _ _)
  beta_reduce
  have hp : (0 : ℝ) < 4 ^ t := by positivity
  calc
    _ ≤ ((4 : ℝ) ^ t * r k (4 ^ i)) / 4 ^ (i + t) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by rw [pow_add]; field_simp

lemma littleO_of_blockDensity {k : ℕ} (hk : 1 < k)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (j : ℝ) * ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) ≤ δ) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  rw [isLittleO_iff]
  intro ε hε
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C := 8 * Real.log 4
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h (ε / C) (div_pos hε hC))
  filter_upwards [eventually_ge_atTop (4 ^ max J 1)] with N hN
  let j := Nat.log 4 N
  have hj : max J 1 ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hN4 : 4 ≤ N := by
    have hp : 4 ^ 1 ≤ (4 : ℕ) ^ max J 1 :=
      pow_le_pow_right₀ (by decide) (le_max_right _ _)
    simpa using hp.trans hN
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hfloor : 4 ^ j ≤ N := Nat.pow_log_le_self 4 (by omega)
  have hceil : N < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hr : (r k N : ℝ) ≤ 4 * r k (4 ^ j) := by
    exact_mod_cast ((r_mono hk hceil.le).trans (by
      rw [pow_succ, mul_comm]
      exact r_mul_le hk _ _))
  have hlogN : Real.log (N : ℝ) ≤ 2 * (j : ℝ) * Real.log 4 := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hc : (N : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by exact_mod_cast hceil.le
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    calc
      _ ≤ Real.log ((4 : ℝ) ^ (j + 1)) := Real.log_le_log hpos hc
      _ ≤ _ := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (by linarith) hlog.le
  have hd := hJ j ((le_max_left _ _).trans hj)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hd
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ hlN]
  calc
    _ ≤ (4 * (r k (4 ^ j) : ℝ)) * (2 * (j : ℝ) * Real.log 4) := by gcongr
    _ = C * ((j : ℝ) * r k (4 ^ j)) := by dsimp [C]; ring
    _ ≤ C * (ε / C * (4 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hd hC.le
    _ = ε * (4 : ℝ) ^ j := by field_simp
    _ ≤ ε * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hfloor) hε.le

lemma mem_shiftBlock_bounds {j x : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (4 ^ j))
    (hx : x ∈ B.map (addLeftEmbedding (4 * 4 ^ j))) : 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
  obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hx
  change 4 * 4 ^ j + b = x at he
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (hB hb)
  omega

lemma pow_four_gap {i j : ℕ} (hij : i < j) : 4 * 4 ^ i ≤ 4 ^ j := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by decide) hij

lemma blockIndex_le {i j x y : ℕ} (hxy : x ≤ y) (hx : 4 * 4 ^ i < x)
    (hy : y ≤ 5 * 4 ^ j) : i ≤ j := by
  by_contra! h
  have hp := pow_four_gap h
  omega

lemma block_indices_of_midpoint {i j l x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hmid : x + z = 2 * y)
    (hx : 4 * 4 ^ i < x ∧ x ≤ 5 * 4 ^ i)
    (hy : 4 * 4 ^ j < y ∧ y ≤ 5 * 4 ^ j)
    (hz : 4 * 4 ^ l < z ∧ z ≤ 5 * 4 ^ l) : i = j ∧ j = l := by
  have hij := blockIndex_le hxy hx.1 hy.2
  have hjl := blockIndex_le hyz hy.1 hz.2
  have he : j = l := by
    by_contra hn
    have hp := pow_four_gap (lt_of_le_of_ne hjl hn)
    omega
  subst l
  refine ⟨?_, rfl⟩
  by_contra hn
  have hp := pow_four_gap (lt_of_le_of_ne hij hn)
  omega

lemma shifted_blocks_free {k : ℕ} (hk : 3 ≤ k) (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    (I.biUnion (fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j))) : Set ℕ).IsAPOfLengthFree k := by
  have hk' : 1 < k := by omega
  rw [apFree_iff hk']
  rintro ⟨a, d, hd, h⟩
  have hm (i : ℕ) (hi : i < k) : ∃ j, a + i * d ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)) := by
    obtain ⟨j, -, hji⟩ := Finset.mem_biUnion.mp (h i hi)
    exact ⟨j, hji⟩
  choose! J hJ using hm
  have hb (i : ℕ) (hi : i < k) :=
    mem_shiftBlock_bounds (hB (J i)) (hJ i hi)
  have htrip (i : ℕ) (hi : i + 2 < k) : J i = J (i + 1) ∧ J (i + 1) = J (i + 2) := by
    apply block_indices_of_midpoint (x := a + i * d)
      (y := a + (i + 1) * d) (z := a + (i + 2) * d)
    · simp only [Nat.add_mul, one_mul]; omega
    · simp only [Nat.add_mul, one_mul, two_mul]; omega
    · simp only [Nat.add_mul, one_mul, two_mul]; omega
    · exact hb i (by omega)
    · exact hb (i + 1) (by omega)
    · exact hb (i + 2) hi
  have hsame (i : ℕ) (hi : i < k) : J i = J 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < k := by omega
      apply Eq.trans _ (ih hi')
      by_cases ht : i + 2 < k
      · exact (htrip i ht).1.symm
      · have hprev := (htrip (i - 1) (by omega)).2.symm
        rwa [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at hprev
  have ha : 4 * 4 ^ J 0 ≤ a := by simpa using (hb 0 (by omega)).1.le
  apply (apFree_iff hk').mp (hf (J 0))
  refine ⟨a - 4 * 4 ^ J 0, d, hd, fun i hi => ?_⟩
  have hm' := hJ i hi
  rw [hsame i hi] at hm'
  obtain ⟨b, hb', he⟩ := Finset.mem_map.mp hm'
  change 4 * 4 ^ J 0 + b = a + i * d at he
  rwa [show a - 4 * 4 ^ J 0 + i * d = b by omega]

lemma shiftBlocks_pairwiseDisjoint (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j)) :
    Set.PairwiseDisjoint (I : Set ℕ) (fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j))) := by
  intro i _ j _ hne
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  have hi := mem_shiftBlock_bounds (hB i) hxi
  have hj := mem_shiftBlock_bounds (hB j) hxj
  exact hne (le_antisymm (blockIndex_le le_rfl hi.1 hj.2)
    (blockIndex_le le_rfl hj.1 hi.2))

lemma shiftBlock_reciprocal_lower {j : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (4 ^ j)) :
    (B.card : ℝ) / (5 * 4 ^ j) ≤ ∑ x ∈ B.map (addLeftEmbedding (4 * 4 ^ j)), (x : ℝ)⁻¹ := by
  calc
    _ = ∑ _x ∈ B.map (addLeftEmbedding (4 * 4 ^ j)), (5 * (4 : ℝ) ^ j)⁻¹ := by
      simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      have hb := mem_shiftBlock_bounds hB hx
      apply inv_anti₀ (by exact_mod_cast (show 0 < x by omega))
      exact_mod_cast hb.2

lemma weighted_blockDensity_of_window {k : ℕ} (hk : 3 ≤ k)
    (hw : (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, ∃ j ∈ Finset.Ico n (2 * n), 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) → (S : Set ℕ).IsAPOfLengthFree k → (∑ x ∈ S, (x : ℝ)⁻¹) ≤ ε)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (j : ℝ) * ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) ≤ δ := by
  have hk' : 1 < k := by omega
  choose B hB hf hcard using fun t : ℕ => exists_maximizer hk' (4 ^ t)
  intro δ hδ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hw (δ / 15) (by positivity))
  filter_upwards [eventually_ge_atTop (2 * max M 1)] with j hj
  let n := j / 2
  have hn : max M 1 ≤ n := by dsimp [n]; omega
  have hnj : 2 * n ≤ j := by dsimp [n]; omega
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hfactor : (j : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show j ≤ 3 * n by dsimp [n] at *; omega)
  let I := Finset.Ico n (2 * n)
  let S := I.biUnion (fun t => (B t).map (addLeftEmbedding (4 * 4 ^ t)))
  have hS : ∀ x ∈ S, ∃ t ∈ I, 4 * 4 ^ t < x ∧ x ≤ 5 * 4 ^ t := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    exact ⟨t, ht, mem_shiftBlock_bounds (hB t) hxt⟩
  have hmass := hM n ((le_max_left _ _).trans hn) S hS (shifted_blocks_free hk I B hB hf)
  have hcardI : I.card = n := by
    dsimp [I]
    rw [Nat.card_Ico]
    omega
  have hlower : (n : ℝ) * (((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) / 5) ≤ ∑ x ∈ S, (x : ℝ)⁻¹ := by
    calc
      _ = ∑ _t ∈ I, ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) / 5 := by simp [hcardI]
      _ ≤ ∑ t ∈ I, ∑ x ∈ (B t).map (addLeftEmbedding (4 * 4 ^ t)), (x : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro t ht
        have htj : t ≤ j := ((Finset.mem_Ico.mp ht).2.le).trans hnj
        calc
          _ ≤ ((r k (4 ^ t) : ℝ) / (4 : ℝ) ^ t) / 5 :=
            div_le_div_of_nonneg_right (blockDensity_antitone hk' htj) (by norm_num)
          _ = (B t).card / (5 * (4 : ℝ) ^ t) := by
            simp only [hcard, div_div, mul_comm (5 : ℝ)]
          _ ≤ _ := shiftBlock_reciprocal_lower (hB t)
      _ = _ := (Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)).symm
  have hc : 0 ≤ ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by positivity
  have hm := mul_le_mul_of_nonneg_right hfactor hc
  have hle := hlower.trans hmass
  linarith only [hm, hle]

lemma littleO_of_window {k : ℕ} (hk : 3 ≤ k) (hw : (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, ∃ j ∈ Finset.Ico n (2 * n), 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) → (S : Set ℕ).IsAPOfLengthFree k → (∑ x ∈ S, (x : ℝ)⁻¹) ≤ ε)) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  exact littleO_of_blockDensity (by omega) (weighted_blockDensity_of_window hk hw)

lemma r_two_le_one (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by decide) hAP).elim
  · rintro m ⟨S, -, hfree, rfl⟩
    by_contra! hc
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hc
    have noPair {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
      have hs : ({x, y} : Set ℕ) ⊆ (S : Set ℕ) :=
        Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩
      exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hfree _ hs (Nat.isAPOfLength_pair hxy))
    exact (lt_or_gt_of_ne hne).elim (noPair ha hb) (noPair hb ha)

lemma two_littleO :
    (fun N => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
      have hp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact fun h => (div_pos (zero_lt_one.trans hp) (Real.log_pos hp)).ne' h |>.elim
    · simpa only [one_div, inv_div] using hlog
  apply IsBigO.trans_isLittleO _ hc
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun N => by simpa using (show (r 2 N : ℝ) ≤ 1 by
    exact_mod_cast r_two_le_one N)


/-- A summable decreasing density has decay strictly faster than reciprocal scale. -/
lemma tendsto_nat_mul_of_antitone_summable {d : ℕ → ℝ}
    (hanti : Antitone d) (hpos : ∀ n, 0 ≤ d n) (hsum : Summable d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * d n) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun n hn ↦ ?_⟩
    omega
  have hblock : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Ico (n / 2) n, d i) atTop (𝓝 0) := by
    have h := hsum.tendsto_sum_tsum_nat
    simpa [Function.comp_def, Finset.sum_Ico_eq_sub d (Nat.div_le_self _ _)]
      using h.sub (h.comp hhalf)
  apply squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _))
    (fun n ↦ ?_) (by simpa using hblock.const_mul 2)
  have hcard : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
  calc
    (n : ℝ) * d n ≤ (2 * ((n - n / 2 : ℕ) : ℝ)) * d n :=
      mul_le_mul_of_nonneg_right hcard (hpos _)
    _ = 2 * (∑ _i ∈ Finset.Ico (n / 2) n, d n) := by simp [Nat.card_Ico, mul_assoc]
    _ ≤ 2 * (∑ i ∈ Finset.Ico (n / 2) n, d i) := by
      gcongr with i hi
      exact hanti (Finset.mem_Ico.mp hi).2.le

/-- Summability of the base-four densities at the 3-term extremal scales. -/
def H1 : Prop :=
  Summable (fun j : ℕ ↦ (r 3 (4 ^ j) : ℝ) / (4 : ℝ) ^ j)

/-- Summability of the base-four densities for every progression length at least four. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j)

lemma summable_density_to_littleO {k : ℕ} (hk : 1 < k)
    (hsum : Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j)) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  apply littleO_of_blockDensity hk
  have htend : Tendsto (fun j : ℕ ↦ (j : ℝ) * ((r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j))
      atTop (𝓝 0) :=
    tendsto_nat_mul_of_antitone_summable (blockDensity_antitone hk) (fun _ ↦ by positivity) hsum
  intro δ hδ
  filter_upwards [((tendsto_order.1 htend).2 δ hδ)] with j hj
  exact hj.le
end OMA.R_Erdos142_erdos_142_variants_lower_R6
end

-- BEGIN Erdos142.erdos_142.variants.lower.R6.H2.R3
section

/-!
# Reduction of `Erdos142.erdos_142.variants.lower.R6.H2`: Cauchy condensation onto doubly-exponential
scales `4 ^ (2 ^ m)` and the quadratic vs higher-order split

Target `OMA.R_Erdos142_erdos_142_variants_lower_R6.H2` asks for
`Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j)` for every `k ≥ 4`.

Unconditionally proved below:
1. Condensed monotonicity (`condensed_density_antitone`): from `blockDensity_antitone` in `R6`,
   the doubly-exponential density sequence `m ↦ r k (4 ^ (2 ^ m)) / 4 ^ (2 ^ m)` is `Antitone`
   and non-negative.
2. Geometric ratio criterion (`summable_condensed_of_ratio`): if a non-negative sequence `a`
   satisfies `a (m + 1) ≤ θ * a m` for some `0 ≤ θ < 1 / 2` eventually (meaning squaring the
   interval `N ↦ N^2` reduces the `k`-AP-free density by a factor strictly below `1 / 2`), then
   `Summable (fun m => (2 : ℝ) ^ m * a m)` holds automatically.

This splits `R6.H2` without loss of generality into:
- `H1` (Cauchy's condensation test): for every non-negative antitone `d : ℕ → ℝ`,
  `Summable (fun m => (2 : ℝ) ^ m * d (2 ^ m)) → Summable d`.
- `H2` (`k = 4` quadratic-uniformity core): condensed summability on doubly-exponential scales
  `4 ^ (2 ^ m)` for `4`-AP-free sets.
- `H3` (`k ≥ 5` higher-order uniformity core): condensed summability on doubly-exponential scales
  `4 ^ (2 ^ m)` for `k`-AP-free sets.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R6

/-- Cauchy's condensation test for non-negative antitone sequences. -/
def H1 : Prop :=
  ∀ d : ℕ → ℝ, Antitone d → (∀ j : ℕ, 0 ≤ d j) →
    Summable (fun m : ℕ => (2 : ℝ) ^ m * d (2 ^ m)) → Summable d

/-- Condensed doubly-exponential summability for `k = 4` (quadratic uniformity regime). -/
def H2 : Prop :=
  Summable (fun m : ℕ => (2 : ℝ) ^ m * ((r 4 (4 ^ (2 ^ m)) : ℝ) / (4 : ℝ) ^ (2 ^ m)))

/-- Condensed doubly-exponential summability for `k ≥ 5` (higher-order uniformity regime). -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    Summable (fun m : ℕ => (2 : ℝ) ^ m * ((r k (4 ^ (2 ^ m)) : ℝ) / (4 : ℝ) ^ (2 ^ m)))

/-- The doubly-exponential density `m ↦ r k (4 ^ (2 ^ m)) / 4 ^ (2 ^ m)` is antitone. -/
theorem condensed_density_antitone {k : ℕ} (hk : 1 < k) :
    Antitone (fun m : ℕ => (r k (4 ^ (2 ^ m)) : ℝ) / (4 : ℝ) ^ (2 ^ m)) := by
  intro m1 m2 hle
  exact blockDensity_antitone hk (Nat.pow_le_pow_right (by norm_num) hle)

/-- Geometric ratio criterion on doubly-exponential scales: if squaring `N ↦ N ^ 2` contracts the
density by a factor `θ < 1 / 2` eventually, then the condensed series `∑ 2^m * a m` converges. -/
theorem summable_condensed_of_ratio {a : ℕ → ℝ} (hnn : ∀ m, 0 ≤ a m) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (M : ℕ) (hstep : ∀ m ≥ M, a (m + 1) ≤ θ * a m) :
    Summable (fun m : ℕ => (2 : ℝ) ^ m * a m) := by
  have hshift : ∀ t : ℕ, (2 : ℝ) ^ (M + t) * a (M + t) ≤ ((2 : ℝ) ^ M * a M) * (2 * θ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : a (M + (t + 1)) ≤ θ * a (M + t) := by
        rw [show M + (t + 1) = (M + t) + 1 by omega]
        exact hstep (M + t) (by omega)
      have h2 : (2 : ℝ) ^ (M + (t + 1)) = 2 * (2 : ℝ) ^ (M + t) := by
        rw [show M + (t + 1) = (M + t) + 1 by omega, pow_succ, mul_comm]
      rw [h2]
      calc 2 * (2 : ℝ) ^ (M + t) * a (M + (t + 1))
          ≤ 2 * (2 : ℝ) ^ (M + t) * (θ * a (M + t)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * θ) * ((2 : ℝ) ^ (M + t) * a (M + t)) := by ring
        _ ≤ (2 * θ) * (((2 : ℝ) ^ M * a M) * (2 * θ) ^ t) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((2 : ℝ) ^ M * a M) * (2 * θ) ^ (t + 1) := by rw [pow_succ]; ring
  have hgeom : Summable (fun t : ℕ => ((2 : ℝ) ^ M * a M) * (2 * θ) ^ t) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _
  have htail : Summable (fun t : ℕ => (2 : ℝ) ^ (M + t) * a (M + t)) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (hnn _)) hshift hgeom
  exact (summable_nat_add_iff M).mp (by simpa [add_comm] using htail)
end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3
end
-- STEP Erdos142.erdos_142.variants.lower.R6.H2.R3.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R6.H2.R3.H1
-- END Erdos142.erdos_142.variants.lower.R6.H2.R3

-- ANC R Erdos142.erdos_142.variants.lower.R60
section

/-!
# A residue-mod-seven split of the progression lengths

The elementary two-term bound handles k = 2. For k >= 3 the logarithmic power
saving is asked in three fibres according to k mod 7: the fibres {0,1,2},
{3,4} and {5,6}. This partition is disjoint from the earlier parity, mod-3,
mod-4 and mod-5 splits and leaves no residue uncovered.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- Power saving for lengths 3 <= k with k mod 7 in {0,1,2}. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- Power saving for lengths 3 <= k with k mod 7 in {3,4}. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- Power saving for lengths 3 <= k with k mod 7 in {5,6}. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

lemma card_bound_two (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hEmpty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    exact (Set.not_isAPOfLength_empty (by decide) (hEmpty ▸ hAP)).elim
  · rintro m ⟨A, _, hA, rfl⟩
    by_contra! hLarge
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hLarge
    have hf (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) : False := by
      have hSub : ({x, y} : Set ℕ) ⊆ (A : Set ℕ) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hTwo := hA _ hSub (Nat.isAPOfLength_pair hxy)
      exact (by decide : ¬ ((2 : ℕ) : ℕ∞) ≤ 1) hTwo
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hf a b ha hb hlt
    · exact hf b a hb ha hgt

lemma of_power_saving (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)) :
    (fun N ↦ (r k N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp hLog
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hbound, hLog.eventually (eventually_gt_atTop (0 : ℝ)),
    hPow.eventually (gt_mem_nhds hc)] with N hN hLogN hSmall
  have hPos : 0 < log (N : ℝ) := hLogN
  have hNN : 0 ≤ (N : ℝ) / log (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hNN]
  calc
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε) := hN
    _ = log (N : ℝ) ^ (-ε) * ((N : ℝ) / log (N : ℝ)) := by
      rw [rpow_add hPos, rpow_one, rpow_neg hPos.le]
      field_simp
    _ ≤ c * ((N : ℝ) / log (N : ℝ)) := mul_le_mul_of_nonneg_right hSmall.le hNN

lemma two_littleO :
    (fun N ↦ (r 2 N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / log (N : ℝ)) := by
  have hT : Tendsto (fun N : ℕ ↦ log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hT.eventually (gt_mem_nhds hc), eventually_gt_atTop (1 : ℕ)] with N hN hLarge
  have hOne : 1 < (N : ℝ) := by exact_mod_cast hLarge
  have hPos : 0 < log (N : ℝ) := log_pos hOne
  have hNat : 0 < (N : ℝ) := zero_lt_one.trans hOne
  have hcard : (r 2 N : ℝ) ≤ 1 := by exact_mod_cast card_bound_two N
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply hcard.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hPos).mpr
  simpa using ((div_lt_iff₀ hNat).mp hN).le
end OMA.R_Erdos142_erdos_142_variants_lower_R60
end

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H1.R1
section

/-! A block estimate compares the density at length N to every dyadic density
below it. Summing with quadratic weights gains three powers of the logarithm,
one of which absorbs the constant in the moment bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1

open Erdos142 Filter Real

/-- A bounded second moment for the densities at dyadic lengths. The
quasipolynomial estimate of Theorem 1.1 of Quasipolynomial Bounds for
Arithmetic Progressions gives a summable majorant even after this weighting. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ C : ℝ, ∀ t : ℕ, (∑ j ∈ Finset.range t,
      ((j : ℝ) + 1) ^ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) ≤ C

/-- Partitioning an interval into blocks of length M bounds its extremal
density by twice the extremal density on a block, including the last fragment. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 0 < M → M ≤ N → M * r k N ≤ 2 * N * r k M

lemma cube_le_sum (t : ℕ) :
    (t : ℝ) ^ 3 ≤ 3 * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    nlinarith [sq_nonneg (t : ℝ), Nat.cast_nonneg (α := ℝ) t]

lemma density_moment_bound (hblock : H2) (k N t : ℕ) (hN : 0 < N)
    (hscale : ∀ j < t, 2 ^ j ≤ N) :
    (t : ℝ) ^ 3 * ((r k N : ℝ) / N) ≤
      6 * ∑ j ∈ Finset.range t,
        ((j : ℝ) + 1) ^ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  let d : ℝ := (r k N : ℝ) / N
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsum := Finset.sum_le_sum (s := Finset.range t) (fun j hj => by
    have h := hblock k (2 ^ j) N (by positivity) (hscale j (Finset.mem_range.mp hj))
    have hreal : (2 : ℝ) ^ j * r k N ≤ 2 * N * r k (2 ^ j) := by exact_mod_cast h
    have hden : d ≤ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
      dsimp [d]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc
      ((j : ℝ) + 1) ^ 2 * d ≤ ((j : ℝ) + 1) ^ 2 * _ :=
        mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      _ = 2 * (((j : ℝ) + 1) ^ 2 * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) := by ring)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hcube := mul_le_mul_of_nonneg_right (cube_le_sum t) hd
  change (t : ℝ) ^ 3 * d ≤ _
  linarith
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H1.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H1.R1.H2
-- END Erdos142.erdos_142.variants.lower.R60.H1.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H1.R2
section


/-! A monochromatic progression in a colouring by covering translates pulls
back to a progression in the original set. The logarithmic cost of covering
accounts for one power in the multicolour hypothesis. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2

open Erdos142 Filter Real

/-- A quantitative multicolour van der Waerden bound on the interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
      (q : ℝ) ≤ log (N : ℝ) ^ (2 + η) → ∀ c : ℕ → Fin q,
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
          a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

/-- Cover the interval by translates of any nonempty subset A. The colour of
each point selects a covering translate. Adding N represents signed shifts
using natural numbers. Greedy covering costs one logarithm. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (c : ℕ → Fin q) (s : Fin q → ℕ),
      (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, x + s (c x) = y + N

lemma excludes_progression {A : Finset ℕ} {k a d : ℕ} (hk : 1 < k)
    (hA : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hterms : ∀ i < k, a + i * d ∈ A) : False := by
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hset : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hone := hA _ hsub ⟨a, d, by simp [hcard], hset⟩
  exact (show (1 : ℕ∞) < (k : ℕ∞) by exact_mod_cast hk).not_ge hone

lemma maximizer (k N : ℕ) (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let sizes : Set ℕ := {Finset.card A | (A) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k)}
  have hz : 0 ∈ sizes := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast hk) (he ▸ hAP)).elim
  have hb : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hfree, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨A, hA, hfree, he⟩
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H1.R2.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H1.R2.H2
-- END Erdos142.erdos_142.variants.lower.R60.H1.R2

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H2.R1
section

/-! A maximum packing of disjoint three-term progressions leaves a remainder with no three-term progression. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1

open Erdos142 Filter Real

/-- The quantitative Roth estimate for the uncovered points. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 3 →
    2 * (A.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (2 : ℝ)

/-- Bound the total size of a packing of triples whose union avoids a longer progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ M : Finset (Finset ℕ), (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) →
        (M : Set (Finset ℕ)).PairwiseDisjoint id →
        M.biUnion id ⊆ Finset.Icc 1 N →
        (M.biUnion id : Set ℕ).IsAPOfLengthFree k →
        2 * ((M.biUnion id).card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

lemma pack_triples (A : Finset ℕ) :
    ∃ M : Finset (Finset ℕ), (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) ∧
      (M : Set (Finset ℕ)).PairwiseDisjoint id ∧ M.biUnion id ⊆ A ∧
      ((A \ M.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let packs := A.powerset.powerset.filter fun (M : Finset (Finset ℕ)) =>
    (∀ T ∈ M, (T : Set ℕ).IsAPOfLength 3) ∧ (M : Set (Finset ℕ)).PairwiseDisjoint id
  have he : ∅ ∈ packs := by simp [packs]
  obtain ⟨M, hM, hmax⟩ := packs.exists_max_image Finset.card ⟨∅, he⟩
  obtain ⟨hsub, htriple, hdis⟩ := Finset.mem_filter.mp hM
  have hunion : M.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hsub hT) hxT
  refine ⟨M, htriple, hdis, hunion, ?_⟩
  intro S hS hAP
  have hfin := (A \ M.biUnion id).finite_toSet.subset hS
  let T := hfin.toFinset
  have hcoe : (T : Set ℕ) = S := hfin.coe_toFinset
  have ht : T ⊆ A \ M.biUnion id := by
    intro x hx
    exact hS (hcoe ▸ (show x ∈ (T : Set ℕ) from hx))
  have hd (U) (hU : U ∈ M) : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro x hx hxU
    exact (Finset.mem_sdiff.mp (ht hx)).2 (Finset.mem_biUnion.mpr ⟨U, hU, hxU⟩)
  have hnew : T ∉ M := by
    intro hT
    have hEmpty : T = ∅ := disjoint_self.mp (hd T hT)
    have : S = ∅ := by rw [← hcoe, hEmpty]; simp
    exact Set.not_isAPOfLength_empty (by decide : 0 < (3 : ℕ∞)) (this ▸ hAP)
  have hins : insert T M ∈ packs := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset
      (Finset.mem_powerset.mpr (ht.trans Finset.sdiff_subset)) (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
    · exact (Finset.forall_mem_insert T M _).mpr ⟨hcoe ▸ hAP, htriple⟩
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hnew]
      exact ⟨hdis, hd⟩
  have hle := hmax _ hins
  rw [Finset.card_insert_of_notMem hnew] at hle
  omega

lemma extremizer {k N : ℕ} (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let sizes : Set ℕ := {n | ∃ A : Finset ℕ, ∃ _ : A ⊆ Finset.Icc 1 N,
    ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = n}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, rfl⟩
    intro S hS hAP
    have hEmpty : S = ∅ := Set.subset_empty_iff.mp (by simpa using hS)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast hk) (hEmpty ▸ hAP)).elim
  have hbounded : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro m ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hf, hcard⟩ := Nat.sSup_mem hnonempty hbounded
  exact ⟨A, hA, hf, hcard⟩
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H2.R1.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H2.R1.H1
-- END Erdos142.erdos_142.variants.lower.R60.H2.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H2.R2
section

/-! A translate covering transfers a multicolor progression bound to extremal density. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2

open Erdos142 Filter Real

/-- Cover an interval by translates of an arbitrary set A. The shift is encoded
by adding N to both sides so that all indices are natural. For a fixed point,
exactly A.card of the 2*N possible shifts cover it. Independent shifts and
the union bound give a cover at the indicated threshold. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * log N < (q : ℝ) * A.card →
    ∃ (shift : Fin q → ℕ) (color : ℕ → Fin q),
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, y + N = x + shift (color x)

/-- A multicolor van der Waerden estimate for the specified lengths.
The quasipolynomial coloring threshold in section 1 of Quasipolynomial
Bounds for Arithmetic Progressions (2026) suffices for this range of q. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ log (N : ℝ) ^ 4 →
      ∀ color : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧
        ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

-- The following two helpers are from the repository's Erdos142 lower R2.
lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- The natural-number supremum defining the extremal cardinality is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H2.R2.H1
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H2.R2.H1
-- END Erdos142.erdos_142.variants.lower.R60.H2.R2

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H2.R3
section

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3

open Erdos142 Filter Real

/-- Uniform weighted reciprocal-sum bound over finite progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k →
        ∑ n ∈ A, log (n : ℝ) ^ s / n ≤ C

/-- Average the weight captured by translates of an extremizer, clipping each
translate to the interval. Each pair of points determines one translation
and there are at most twice the interval length many translations. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (w : ℕ → ℝ) (C : ℝ), 0 < N → 0 ≤ C →
    (∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ A, w n ≤ C) →
    (r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * C) * N

/-- Summing the weights between the square root of N and N gains a full
logarithm and leaves room to absorb any fixed multiplicative constant. -/
def H3 : Prop :=
  ∀ s D : ℝ, 0 < s → 0 < D → ∀ᶠ N : ℕ in atTop,
    D * log (N : ℝ) ^ (1 + s / 2) ≤
      ∑ n ∈ Finset.Icc 1 N, log (n : ℝ) ^ s / n
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H2.R3.H3
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3.H3 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H2.R3.H3
-- END Erdos142.erdos_142.variants.lower.R60.H2.R3

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H3.R1
section

/-! Between successive lengths M and M², a block cover loses at most a
factor of two in density, and the logarithm grows by at most a factor of two. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1

open Erdos142 Filter Real

/-- An inverse-cube density bound only at lengths 2^(2^m).
The quasipolynomial bound of Theorem 1.1 of Quasipolynomial Bounds for
Arithmetic Progressions implies this estimate for each fixed length k. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, let t := 2 ^ m; r k (2 ^ t) * t ^ 3 ≤ 2 ^ t

/-- Cover [1,N] by blocks of length M and translate each block to [1,M].
The last, possibly incomplete block costs at most one full block. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 0 < M → M ≤ N → M * r k N ≤ (N + M) * r k M

lemma interpolate_card {k M N t : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (ht : 8 ≤ t) (hsparse : r k M * t ^ 3 ≤ M)
    (hcover : M * r k N ≤ (N + M) * r k M) :
    r k N * (2 * t) ^ 2 ≤ N := by
  have hcost : 8 * t ^ 2 ≤ t ^ 3 := by
    calc
      8 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right _ ht
      _ = t ^ 3 := by ring
  refine Nat.le_of_mul_le_mul_left ?_ hM
  calc
    M * (r k N * (2 * t) ^ 2) = (M * r k N) * (2 * t) ^ 2 := by ring
    _ ≤ ((N + M) * r k M) * (2 * t) ^ 2 := Nat.mul_le_mul_right _ hcover
    _ ≤ ((N + N) * r k M) * (2 * t) ^ 2 := by gcongr
    _ = N * (r k M * (8 * t ^ 2)) := by ring
    _ ≤ N * (r k M * t ^ 3) := by gcongr
    _ ≤ N * M := Nat.mul_le_mul_left _ hsparse
    _ = M * N := Nat.mul_comm _ _
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H3.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H3.R1.H2
-- END Erdos142.erdos_142.variants.lower.R60.H3.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H3.R2
section

/-!
If A has density greater than 1 / (log N)^2, the covering estimate gives
at most 4 (log N)^3 translates of A covering the shifted interval. A progression in one translate pulls back to a
progression in the original set with the same common difference.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2

open Erdos142 Filter Real

/-- Quantitative van der Waerden in its covering form. The triangular iteration
in Quasipolynomial Bounds for Arithmetic Progressions gives an interval
threshold exponential in a fixed power of the logarithm of the color
count. This suffices for the polylogarithmic number of colors below. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ 4 * log (N : ℝ) ^ 3 →
    ∀ U : Fin q → Set ℕ, (∀ x ∈ Finset.Icc 1 N, ∃ j, x ∈ U j) →
      ∃ (j : Fin q) (a d : ℕ), 0 < d ∧ ∀ i < k, a + i * d ∈ U j

/-- Cover a shifted interval by translates of any nonempty subset of the
original interval. Each point of the shifted interval has exactly |A|
favorable shifts among the 2N shifts from 0 to 2N-1. Independent choices
and the union bound give the stated cost for sufficiently large N. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (t : Fin q → ℕ), (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ (j : Fin q) (b : ℕ), b ∈ A ∧ N + x = t j + b

lemma excludes_progression {A : Finset ℕ} {k a d : ℕ} (hk : 1 < k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hterms : ∀ i < k, a + i * d ∈ A) : False := by
  let f (i : ℕ) := a + i * d
  let P := (Finset.range k).image f
  have hinj : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have hset : (P : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [P, f]
  have hsub : (P : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hsmall := hfree _ hsub ⟨a, d, by simp [hcard], hset⟩
  exact (show (1 : ℕ∞) < k by exact_mod_cast hk).not_ge hsmall
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H3.R2.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H3.R2.H2
-- END Erdos142.erdos_142.variants.lower.R60.H3.R2

-- BEGIN Erdos142.erdos_142.variants.lower.R60.H3.R3
section

/-! A reduction via weighted reciprocal sums and averaging translated intervals. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3

open Erdos142 Real Filter

/-- A uniform weighted reciprocal-sum bound. The weights are the successive
increments of a power of the logarithm, so their interval sums telescope. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ η C : ℝ, 0 < η ∧ ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
      (∑ n ∈ B, (log ((n : ℝ) + 2) ^ (1 + η) -
        log ((n : ℝ) + 1) ^ (1 + η))) ≤ C

/-- Weighted translation averaging. Translate an extremizer in [1,N] by
all shifts meeting [0,N). Each point visits each weight once across the
shifts, and intersecting a translate with the interval preserves freeness. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ F : ℕ → ℝ, Monotone F → F 0 = 0 →
    ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * F N ≤ 2 * (N : ℝ) * ∑ n ∈ B, (F (n + 1) - F n)
end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3
end
-- STEP Erdos142.erdos_142.variants.lower.R60.H3.R3.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R60.H3.R3.H2
-- END Erdos142.erdos_142.variants.lower.R60.H3.R3

-- BEGIN Erdos142.erdos_142.variants.lower.R7
section

/-!
# A quadratic-logarithmic saving implies the logarithmic little-o bound

This is a fresh decomposition of the known logarithmic little-o bound. We isolate
the genuinely deeper input -- a saving of a full second logarithm for every
progression length at least three -- from the elementary bridge that converts it
into the weaker little-o statement. The two-term case is already a constant bound
and is kept as a separate hypothesis.

Unlike other reductions of this problem, the hypotheses here are themselves
little-o statements at the quadratic scale, so the bridge is a single
`IsLittleO.trans_isBigO` once one shows that `N / log^2 N =O N / log N`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- A quadratic logarithmic saving for every progression length at least three. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (fun N : ℕ => (r k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log (N : ℝ) ^ (2 : ℝ))

/-- The two-term case satisfies the logarithmic little-o bound. -/
def H2 : Prop :=
  (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log (N : ℝ))

/-- The quadratic-logarithmic scale is big-O of the logarithmic scale. -/
lemma quadratic_isBigO_linear :
    (fun N : ℕ => (N : ℝ) / log (N : ℝ) ^ (2 : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / log (N : ℝ)) := by
  have hLog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound 1
  filter_upwards [hLog.eventually (eventually_ge_atTop (1 : ℝ))] with N hlogN
  have hPos : 0 < log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [Real.rpow_two]
  have hLle : log (N : ℝ) ≤ log (N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (log (N : ℝ) - 1)]
  have hdiv : (N : ℝ) / (log (N : ℝ)) ^ 2 ≤ (N : ℝ) / log (N : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hPos) hPos]
    nlinarith [show 0 ≤ (N : ℝ) by positivity]
  simpa using hdiv
end OMA.R_Erdos142_erdos_142_variants_lower_R7
end
-- STEP Erdos142.erdos_142.variants.lower.R7.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R7.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R7.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R7.H2
-- END Erdos142.erdos_142.variants.lower.R7

-- BEGIN Erdos142.erdos_142.variants.lower.R7.H1.R1
section

/-!
Consecutive test lengths satisfy M' = M², so the logarithm grows by at most
a factor of two between them. The covering inequality then transfers a cubic
logarithmic saving to all lengths. One factor of the logarithm is available
to obtain little-o at the quadratic scale.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1

open Asymptotics Erdos142 Filter Real

/-- A finite cubic density saving at the sparse interval lengths M = 2^(2^j). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ j : ℕ in atTop,
    let M : ℕ := 2 ^ (2 ^ j : ℕ)
    (r k M : ℝ) * (log (M : ℝ)) ^ 3 ≤ M

/-- Covering by translates of length-M intervals costs at most a factor of two
in density, including the final incomplete interval. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    M * r k N ≤ 2 * N * r k M

lemma bracket_length (J N : ℕ) (hN : 2 ^ (2 ^ J : ℕ) ≤ N) :
    ∃ j ≥ J, let M : ℕ := 2 ^ (2 ^ j : ℕ)
             M ≤ N ∧ N ≤ M ^ 2 := by
  let t := Nat.log 2 N
  let j := Nat.log 2 t
  have ht : 2 ^ J ≤ t := Nat.le_log_of_pow_le (by decide) hN
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) ht
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨j, hj, ?_, ?_⟩
  · exact (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      (Nat.pow_log_le_self 2 htpos.ne')).trans (Nat.pow_log_le_self 2 hNpos.ne')
  · have hnext : t + 1 ≤ 2 ^ j * 2 := by
      simpa [j, pow_succ] using Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t)
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (pow_le_pow_right₀ (by decide) hnext)

lemma transfer_cubic {k M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) (hsq : N ≤ M ^ 2)
    (hlocal : (r k M : ℝ) * (log (M : ℝ)) ^ 3 ≤ M)
    (hcover : M * r k N ≤ 2 * N * r k M) :
    (r k N : ℝ) * (log (N : ℝ)) ^ 3 ≤ 16 * N := by
  have hpositive : (0 : ℝ) < M := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hMN
  have hlog : log (N : ℝ) ≤ 2 * log (M : ℝ) := by
    simpa only [log_pow, Nat.cast_ofNat] using
      log_le_log hNpos (show (N : ℝ) ≤ (M : ℝ) ^ 2 by exact_mod_cast hsq)
  have hnlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hM.trans_le hMN)
  have hmlog : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
  have hc : (M : ℝ) * r k N ≤ 2 * N * (r k M : ℝ) := by exact_mod_cast hcover
  apply le_of_mul_le_mul_left _ hpositive
  calc
    (M : ℝ) * (r k N * log (N : ℝ) ^ 3) ≤
        (2 * N * (r k M : ℝ)) * (2 * log (M : ℝ)) ^ 3 := by
      rw [← mul_assoc]
      gcongr
    _ = (16 * N) * ((r k M : ℝ) * log (M : ℝ) ^ 3) := by ring
    _ ≤ (16 * N) * M := by gcongr
    _ = _ := by ring
end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1
end
-- STEP Erdos142.erdos_142.variants.lower.R7.H1.R1.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R7.H1.R1.H2
-- END Erdos142.erdos_142.variants.lower.R7.H1.R1

-- BEGIN Erdos142.erdos_142.variants.lower.R7.H1.R2
section

/-!
For every dyadic length in a window of exponents from m to 2m, interval
partitioning gives a lower bound for the dyadic density in terms of the
density at N. The window contains m indices, each of weight at least m.
Taking m to be the integer part of half the logarithm of N recovers the
square of the logarithm from a tail of the convergent series.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2

open Erdos142 Filter Real Asymptotics
open scoped Topology BigOperators

/-- The dyadic extremal densities have finite first moment. Theorem 1.1 of
Quasipolynomial Bounds for Arithmetic Progressions gives a majorant of
the form C j exp (-c j^δ), with δ positive. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Summable (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j))

/-- Partitioning an interval into blocks of length M costs at most a factor
of two in density, since the final block may be shorter than M. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    (r k N : ℝ) / (2 * N) ≤ (r k M : ℝ) / M

lemma window_small {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Ico m (2 * m), f j) atTop (𝓝 0) := by
  have hs := hf.hasSum.tendsto_sum_nat
  have hd : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m)) tendsto_id
  have h := (hs.comp hd).sub hs
  rw [sub_self] at h
  refine h.congr fun m => ?_
  rw [Finset.sum_Ico_eq_sub _ (by omega : m ≤ 2 * m)]
  rfl

lemma window_lower (hblock : H2) {k N m : ℕ} (hk : 3 ≤ k)
    (hscale : 2 ^ (2 * m) ≤ N) :
    (m : ℝ) ^ 2 * ((r k N : ℝ) / (2 * N)) ≤
      ∑ j ∈ Finset.Ico m (2 * m), (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  let d : ℝ := (r k N : ℝ) / (2 * N)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  calc
    (m : ℝ) ^ 2 * d = ∑ _j ∈ Finset.Ico m (2 * m), (m : ℝ) * d := by
      simp [two_mul, nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hmj, hjm⟩ := Finset.mem_Ico.mp hj
      have hsize : 2 ^ j ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) hjm.le).trans hscale
      have hden := hblock k (2 ^ j) N hk (by positivity) hsize
      push_cast at hden
      exact mul_le_mul (Nat.cast_le.mpr hmj) hden hd (Nat.cast_nonneg _)
end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2
end
-- STEP Erdos142.erdos_142.variants.lower.R7.H1.R2.H2
example : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos142.erdos_142.variants.lower.R7.H1.R2.H2
-- END Erdos142.erdos_142.variants.lower.R7.H1.R2
