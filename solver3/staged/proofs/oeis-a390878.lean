import OMAStatements.S_oeis_a390878
import Mathlib

namespace OMA.S_oeis_a390878.Proof

open OMA.S_oeis_a390878

theorem loop_length (r : ℕ → ℕ → Bool) : ∀ (l : List ℕ) (a : ℕ) (g : List ℕ)
    (acc : List (List ℕ)),
    (List.splitBy.loop r l a g acc).length =
      acc.length + 1 + ((a :: l).zip l).countP (fun p => !r p.1 p.2) := by
  intro l
  induction l with
  | nil =>
    intro a g acc
    simp [List.splitBy.loop]
  | cons b l ih =>
    intro a g acc
    rw [List.splitBy.loop]
    cases h : r a b
    · simp only [List.zip_cons_cons, List.countP_cons, h]
      rw [ih]
      simp
      omega
    · simp only [List.zip_cons_cons, List.countP_cons, h]
      rw [ih]
      simp

theorem splitBy_length (r : ℕ → ℕ → Bool) (a : ℕ) (l : List ℕ) :
    ((a :: l).splitBy r).length = 1 + ((a :: l).zip l).countP (fun p => !r p.1 p.2) := by
  rw [List.splitBy, loop_length]
  simp

theorem consec : ∀ L : List ℕ, L.Pairwise (· < ·) → ∀ p ∈ L.zip L.tail,
    p.1 < p.2 ∧ p.1 ∈ L ∧ p.2 ∈ L ∧ ∀ z ∈ L, z ≤ p.1 ∨ p.2 ≤ z := by
  intro L
  induction L with
  | nil => intro _ p hp; simp at hp
  | cons a l ih =>
    intro hL p hp
    cases l with
    | nil => simp at hp
    | cons b l =>
      rw [List.pairwise_cons] at hL
      obtain ⟨ha, hbl⟩ := hL
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨ha b (by simp), by simp, by simp, ?_⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · left; exact le_rfl
        · right; exact le_rfl
        · right
          exact ((List.pairwise_cons.1 hbl).1 z hz).le
      · obtain ⟨h1, h2, h3, h4⟩ := ih hbl p (by simpa using hp)
        refine ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, ?_⟩
        intro z hz
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · left
          exact (ha _ h2).le
        · exact h4 z hz

theorem key_list (k : ℕ) (L : List ℕ) (hmem : ∀ z, z ∈ L ↔ z ∣ k ∧ k ≠ 0)
    (hpw : L.Pairwise (· < ·)) (hne : L ≠ []) :
    1 + L.consecutivePairs.countP (fun p => decide (Odd p.2 ∧ 2 * p.1 ≤ p.2)) =
      (L.splitBy fun x y => decide (y ≤ 2 * x)).length := by
  have hc := consec L hpw
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [splitBy_length]
  congr 1
  show List.countP _ ((a :: l).zip l) = _
  apply List.countP_congr
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := hc p hp
  have hd2 : p.2 ∣ k := ((hmem p.2).1 h3).1
  have hk0 : k ≠ 0 := ((hmem p.2).1 h3).2
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
  constructor
  · rintro ⟨hodd, hle⟩
    rcases hodd with ⟨m, hm⟩
    omega
  · intro hlt
    refine ⟨?_, hlt.le⟩
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, hm⟩ := hodd
    have hmk : m ∣ k := Dvd.dvd.trans ⟨2, by omega⟩ hd2
    rcases h4 m ((hmem m).2 ⟨hmk, hk0⟩) with h5 | h5 <;> omega

theorem key (k : ℕ) (hk : 1 ≤ k) : a237271 k = (denseBlocks k).length := by
  unfold a237271 denseBlocks
  have hmem : ∀ z, z ∈ sortedDivisors k ↔ z ∣ k ∧ k ≠ 0 := by
    intro z
    unfold sortedDivisors
    rw [Finset.mem_sort, Nat.mem_divisors]
  refine key_list k (sortedDivisors k) hmem ?_ ?_
  · unfold sortedDivisors
    exact List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)
  · intro h
    have h1 : (1 : ℕ) ∈ sortedDivisors k := (hmem 1).2 ⟨one_dvd k, by omega⟩
    rw [h] at h1
    simp at h1

theorem flat_sum (c f : ℕ → ℕ) : ∀ l : List ℕ,
    ((l.flatMap fun j => List.replicate (c j) (j + 1)).map f).sum =
      (l.map fun j => c j * f (j + 1)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih, List.map_replicate, List.sum_replicate, smul_eq_mul]

end OMA.S_oeis_a390878.Proof

open OMA.S_oeis_a390878 OMA.S_oeis_a390878.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a390878.main := by
  intro n _
  unfold a totalDenseBlocks integerRow
  rw [flat_sum, List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [key (j + 1) (by omega)]
