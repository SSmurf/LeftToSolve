import OMAStatements.S_arxiv_2504_19775
import Mathlib

namespace OMA.S_arxiv_2504_19775.Proof
open Finset

def Tot (d k : ℕ) : Finset (Fin d → ℕ) :=
  (range (k + 1)).biUnion fun j => piAntidiag univ j

lemma mem_Tot {d k : ℕ} {x : Fin d → ℕ} : x ∈ Tot d k ↔ ∑ i, x i ≤ k := by
  simp [Tot]

lemma card_pa (d j : ℕ) :
    (piAntidiag (univ : Finset (Fin d)) j).card = Nat.multichoose d j := by
  rw [← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_multichoose]
  simp

lemma card_Tot (d k : ℕ) : (Tot (d + 1) k).card = (d + 1 + k).choose k := by
  rw [Tot, card_biUnion]
  · simp only [card_pa]
    induction k with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.multichoose_eq]
      have h1 : d + 1 + (n + 1) - 1 = d + 1 + n := by omega
      have h2 : d + 1 + (n + 1) = (d + 1 + n) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ']
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    rw [mem_piAntidiag] at hx hx'
    exact hab (hx.1.symm.trans hx'.1)

def Bnd (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Tot d k).filter fun x => (∃ i, x i = 0) ∨ ∑ i, x i = k

def Inn (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Tot d k).filter fun x => ¬ ((∃ i, x i = 0) ∨ ∑ i, x i = k)

lemma card_add (d k : ℕ) : (Bnd d k).card + (Inn d k).card = (Tot d k).card :=
  card_filter_add_card_filter_not _

lemma mem_Inn {d k : ℕ} {x : Fin d → ℕ} :
    x ∈ Inn d k ↔ (∀ i, x i ≠ 0) ∧ ∑ i, x i < k := by
  simp only [Inn, mem_filter, mem_Tot, not_or, not_exists]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, lt_of_le_of_ne h1 h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨h3.le, h2, h3.ne⟩

lemma sum_ge {d : ℕ} {x : Fin d → ℕ} (h : ∀ i, x i ≠ 0) :
    ∑ i, (x i - 1) + d = ∑ i, x i := by
  have h1 : ∑ i, x i = ∑ i, ((x i - 1) + 1) :=
    sum_congr rfl fun i _ => by have := h i; omega
  rw [h1, sum_add_distrib]
  simp

lemma Inn_small {d k : ℕ} (h : k ≤ d) : (Inn d k).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_Inn] at hx
  have := sum_ge hx.1
  omega

lemma Inn_big (d m : ℕ) : (Inn d (m + d + 1)).card = (Tot d m).card := by
  refine card_nbij' (fun x i => x i - 1) (fun y i => y i + 1) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := mem_Inn.1 hx
    have := sum_ge hx'.1
    rw [mem_coe, mem_Tot]
    beta_reduce
    omega
  · intro y hy
    have hy' := mem_Tot.1 hy
    rw [mem_coe, mem_Inn]
    refine ⟨fun i => by simp, ?_⟩
    beta_reduce
    rw [sum_add_distrib]
    simp
    omega
  · intro x hx
    have hx' := mem_Inn.1 hx
    funext i
    have := hx'.1 i
    simp only
    omega
  · intro y _
    funext i
    simp

lemma bc (d k : ℕ) : boundaryCount d k = (Bnd d k).card := by
  unfold boundaryCount
  have key : {x : Fin d → ℤ |
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ (k : ℤ) ∧ ((∃ i, x i = 0) ∨ ∑ i, x i = (k : ℤ))} =
      (fun (x : Fin d → ℕ) i => (x i : ℤ)) '' (Bnd d k : Set (Fin d → ℕ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, Bnd, mem_filter, mem_Tot]
    constructor
    · rintro ⟨h0, hs, hb⟩
      have hx : ∀ i, ((x i).toNat : ℤ) = x i := fun i => Int.toNat_of_nonneg (h0 i)
      have hsum : ((∑ i, (x i).toNat : ℕ) : ℤ) = ∑ i, x i := by
        push_cast
        exact sum_congr rfl fun i _ => hx i
      refine ⟨fun i => (x i).toNat, ⟨?_, ?_⟩, ?_⟩
      · beta_reduce; omega
      · rcases hb with ⟨i, hi⟩ | hb
        · left; exact ⟨i, by simp [hi]⟩
        · right; beta_reduce; omega
      · funext i; exact hx i
    · rintro ⟨y, ⟨hs, hb⟩, rfl⟩
      refine ⟨fun i => by positivity, by beta_reduce; exact_mod_cast hs, ?_⟩
      rcases hb with ⟨i, hi⟩ | hb
      · left; exact ⟨i, by simp [hi]⟩
      · right; beta_reduce; exact_mod_cast hb
  rw [key, Set.ncard_image_of_injective _ (by
    intro a b h
    funext i
    have h' := congrFun h i
    beta_reduce at h'
    exact_mod_cast h'), Set.ncard_coe_finset]

lemma c2 (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
  simp [Nat.descFactorial, Nat.factorial] at this
  linarith

lemma c3 (n : ℕ) : 6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  simp [Nat.descFactorial, Nat.factorial] at this
  linarith

lemma c4 (n : ℕ) : 24 * (n + 4).choose 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4
  simp [Nat.descFactorial, Nat.factorial] at this
  linarith

lemma T2 (k : ℕ) : 2 * (Tot 2 k).card = (k + 2) * (k + 1) := by
  rw [card_Tot 1 k, Nat.choose_symm_of_eq_add (show 1 + 1 + k = k + 2 by ring), ← c2 k]
  ring_nf

lemma T3 (k : ℕ) : 6 * (Tot 3 k).card = (k + 3) * (k + 2) * (k + 1) := by
  rw [card_Tot 2 k, Nat.choose_symm_of_eq_add (show 2 + 1 + k = k + 3 by ring), ← c3 k]
  ring_nf

lemma T4 (k : ℕ) : 24 * (Tot 4 k).card = (k + 4) * (k + 3) * (k + 2) * (k + 1) := by
  rw [card_Tot 3 k, Nat.choose_symm_of_eq_add (show 3 + 1 + k = k + 4 by ring), ← c4 k]
  ring_nf

end OMA.S_arxiv_2504_19775.Proof

open OMA.S_arxiv_2504_19775 OMA.S_arxiv_2504_19775.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19775.main := by
  intro k hk
  rw [bc, bc, bc]
  refine ⟨?_, ?_, ?_⟩
  · have ha := card_add 2 k
    have hT := T2 k
    rcases Nat.lt_or_ge 2 k with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 + 1 := ⟨k - 3, by omega⟩
      have hI := Inn_big 2 m
      have hTm := T2 m
      nlinarith
    · have hI := Inn_small (d := 2) h
      interval_cases k <;> omega
  · have ha := card_add 3 k
    have hT := T3 k
    rcases Nat.lt_or_ge 3 k with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 + 1 := ⟨k - 4, by omega⟩
      have hI := Inn_big 3 m
      have hTm := T3 m
      nlinarith
    · have hI := Inn_small (d := 3) h
      interval_cases k <;> omega
  · have ha := card_add 4 k
    have hT := T4 k
    rcases Nat.lt_or_ge 4 k with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 + 1 := ⟨k - 5, by omega⟩
      have hI := Inn_big 4 m
      have hTm := T4 m
      nlinarith
    · have hI := Inn_small (d := 4) h
      interval_cases k <;> omega
