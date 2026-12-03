import OMAStatements.S_mo_236203
import Mathlib

namespace OMA.Aux236203
open OMA.S_mo_236203

def cnt (g : ℕ → ℕ) (l n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun x => g x = l)).card

lemma pos_eq (g : ℕ → ℕ) (n : ℕ) : Pos g n = cnt g (g n) n := rfl

lemma pos_ge_one (g : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Pos g n :=
  Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩⟩

lemma icc_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

lemma cnt_succ (g : ℕ → ℕ) (l n : ℕ) :
    cnt g l (n + 1) = cnt g l n + if g (n + 1) = l then 1 else 0 := by
  unfold cnt
  rw [icc_succ, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma enum (g : ℕ → ℕ) (l j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun x => g x = l ∧ cnt g l x = j)).card
      = if j ≤ cnt g l n then 1 else 0 := by
  induction n with
  | zero =>
    have : cnt g l 0 = 0 := by simp [cnt]
    rw [this, if_neg (by omega)]
    simp
  | succ n ih =>
    rw [icc_succ, Finset.filter_insert]
    by_cases h : g (n + 1) = l
    · have hc : cnt g l (n + 1) = cnt g l n + 1 := by rw [cnt_succ, if_pos h]
      by_cases h2 : cnt g l n + 1 = j
      · rw [if_pos ⟨h, by rw [hc]; exact h2⟩, Finset.card_insert_of_notMem (by simp), ih, hc]
        split_ifs <;> omega
      · rw [if_neg (by rw [hc]; tauto), ih, hc]
        split_ifs <;> omega
    · have hc : cnt g l (n + 1) = cnt g l n := by rw [cnt_succ, if_neg h, add_zero]
      rw [if_neg (by tauto), ih, hc]

lemma lemA (g : ℕ → ℕ) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    cnt (Pos g) j n = (((Finset.Icc 1 n).image g).filter (fun l => j ≤ cnt g l n)).card := by
  show ((Finset.Icc 1 n).filter (fun x => Pos g x = j)).card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := (Finset.Icc 1 n).image g)
    (fun x hx => Finset.mem_image_of_mem g (Finset.mem_filter.mp hx).1), Finset.card_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← enum g l j hj n]
  refine congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hx, h1⟩, h2⟩
    exact ⟨hx, h2, by rw [← h2]; exact h1⟩
  · rintro ⟨hx, h2, h3⟩
    exact ⟨⟨hx, by rw [pos_eq, h2]; exact h3⟩, h2⟩

lemma anti (f : ℕ → ℕ) (n : ℕ) {l l' : ℕ} (hl : 1 ≤ l) (hll : l ≤ l') :
    cnt (Pos f) l' n ≤ cnt (Pos f) l n := by
  rw [lemA f l' (by omega) n, lemA f l hl n]
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, by omega⟩

lemma strict (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    cnt (Pos f) (Pos f n + 1) n < cnt (Pos f) (Pos f n) n := by
  rw [lemA f _ (by omega) n, lemA f _ (pos_ge_one f n hn) n]
  refine Finset.card_lt_card ⟨fun v hv => ?_, fun hsup => ?_⟩
  · simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, by omega⟩
  · have hmem : f n ∈ ((Finset.Icc 1 n).image f).filter (fun l => Pos f n ≤ cnt f l n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩),
        le_of_eq (pos_eq f n)⟩
    have := (Finset.mem_filter.mp (hsup hmem)).2
    rw [← pos_eq] at this
    omega

end OMA.Aux236203

open OMA.S_mo_236203 OMA.Aux236203 in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  obtain ⟨g, hg⟩ : ∃ g, g = Pos f := ⟨_, rfl⟩
  rw [← hg]
  have h1 : Pos (Pos g) n = cnt (Pos g) (Pos g n) n := rfl
  rw [h1, lemA g _ (pos_ge_one g n hn) n, pos_eq g n]
  have hset : ((Finset.Icc 1 n).image g).filter (fun l => cnt g (g n) n ≤ cnt g l n)
      = Finset.Icc 1 (g n) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hle⟩
      refine ⟨by rw [hg]; exact pos_ge_one f x hx.1, ?_⟩
      by_contra hgt
      have h2 := anti f n (l := Pos f n + 1) (l' := Pos f x) (by omega) (by rw [← hg]; omega)
      have h3 := strict f n hn
      rw [hg] at hle
      omega
    · rintro ⟨hl1, hl2⟩
      have hle : cnt g (g n) n ≤ cnt g l n := by
        rw [hg]
        exact anti f n hl1 (by rw [← hg]; exact hl2)
      refine ⟨?_, hle⟩
      have hk1 : 1 ≤ cnt g (g n) n := pos_ge_one g n hn
      have hpos : 0 < cnt g l n := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hx
      exact ⟨x, Finset.mem_Icc.mp hx.1, hx.2⟩
  rw [hset]
  simp
