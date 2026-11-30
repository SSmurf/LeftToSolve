import OMAStatements.S_mo_120436
import Mathlib

namespace OMA.Aux120436

open OMA.S_mo_120436

lemma rep_cons (n k : ℕ) (l : List ℕ) :
    Rep n (k :: l) ↔ 2 ≤ k ∧ k.choose 2 ≤ n ∧ Rep (n - k.choose 2) l := by
  unfold OMA.S_mo_120436.Rep
  simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons]
  constructor
  · rintro ⟨⟨h2, hall⟩, hs⟩
    exact ⟨h2, by omega, hall, by omega⟩
  · rintro ⟨h2, hle, hall, hs⟩
    exact ⟨⟨h2, hall⟩, by omega⟩

lemma exists_opt (n : ℕ) : ∃ l, Rep n l ∧ l.prod = minProd n := by
  have hne : {p | ∃ l, Rep n l ∧ l.prod = p}.Nonempty :=
    ⟨_, List.replicate n 2, ⟨by
      intro x hx
      rw [List.eq_of_mem_replicate hx], by simp⟩, rfl⟩
  exact Nat.sInf_mem hne

lemma rec_eq (n : ℕ) (hn : 0 < n) : minProd n = sInf (RecSet minProd n) := by
  have hne : (RecSet minProd n).Nonempty := ⟨_, 2, le_rfl, by simpa using Nat.succ_le_of_lt hn, rfl⟩
  apply le_antisymm
  · obtain ⟨k, hk2, hkn, hv⟩ := Nat.sInf_mem hne
    rw [hv]
    obtain ⟨l', hl', hp⟩ := exists_opt (n - k.choose 2)
    rw [← hp]
    have hrep : Rep n (k :: l') := (rep_cons n k l').2 ⟨hk2, hkn, hl'⟩
    calc minProd n ≤ (k :: l').prod := Nat.sInf_le ⟨_, hrep, rfl⟩
      _ = k * l'.prod := List.prod_cons
  · obtain ⟨l, hl, hp⟩ := exists_opt n
    cases l with
    | nil =>
      exfalso
      have := hl.2
      simp at this
      omega
    | cons k l' =>
      obtain ⟨hk2, hkn, hl'⟩ := (rep_cons n k l').1 hl
      rw [← hp, List.prod_cons]
      calc sInf (RecSet minProd n) ≤ k * minProd (n - k.choose 2) :=
            Nat.sInf_le ⟨k, hk2, hkn, rfl⟩
        _ ≤ k * l'.prod := Nat.mul_le_mul_left k (Nat.sInf_le ⟨l', hl', rfl⟩)

/-- The table of values. -/
def tbl : ℕ → ℕ := fun n => [1, 2, 4, 3, 6, 12, 4, 8, 16, 12, 5, 10].getD n 0

lemma check : ∀ n < 12, 0 < n →
    (∃ k < 14, 2 ≤ k ∧ k.choose 2 ≤ n ∧ tbl n = k * tbl (n - k.choose 2)) ∧
    (∀ k < 14, 2 ≤ k → k.choose 2 ≤ n → tbl n ≤ k * tbl (n - k.choose 2)) := by
  decide +kernel

lemma minProd_zero : minProd 0 = tbl 0 := by
  have hset : {p | ∃ l, Rep 0 l ∧ l.prod = p} = {1} := by
    ext p
    constructor
    · rintro ⟨l, hl, rfl⟩
      cases l with
      | nil => rfl
      | cons k l' =>
        obtain ⟨h2, hc, -⟩ := (rep_cons 0 k l').1 hl
        have := Nat.choose_pos h2
        omega
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨[], ⟨by simp, by simp⟩, rfl⟩
  unfold minProd
  rw [hset, csInf_singleton]
  rfl

lemma val : ∀ n, n < 12 → minProd n = tbl n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact minProd_zero
    · rw [rec_eq n hpos]
      obtain ⟨⟨k, hk14, hk2, hkn, hv⟩, hall⟩ := check n hn hpos
      have hsub : ∀ k, 2 ≤ k → k.choose 2 ≤ n →
          minProd (n - k.choose 2) = tbl (n - k.choose 2) := by
        intro k hk2 hkn
        have : 1 ≤ k.choose 2 := Nat.choose_pos hk2
        exact ih _ (by omega) (by omega)
      apply le_antisymm
      · apply Nat.sInf_le
        refine ⟨k, hk2, hkn, ?_⟩
        rw [hsub k hk2 hkn]
        exact hv
      · apply le_csInf
        · exact ⟨_, k, hk2, hkn, rfl⟩
        · rintro v ⟨k', hk2', hkn', rfl⟩
          rw [hsub k' hk2' hkn']
          apply hall k' ?_ hk2' hkn'
          by_contra hge
          have h1 := Nat.choose_le_choose 2 (not_lt.1 hge)
          have h14 : Nat.choose 14 2 = 91 := by decide
          omega

end OMA.Aux120436

open OMA.Aux120436 OMA.S_mo_120436 in
theorem OMA.solution : type_of% @OMA.S_mo_120436.main := by
  refine ⟨rec_eq, ?_⟩
  have h12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [h12]
  simp only [List.map_cons, List.map_nil]
  rw [val 0 (by norm_num), val 1 (by norm_num), val 2 (by norm_num), val 3 (by norm_num),
    val 4 (by norm_num), val 5 (by norm_num), val 6 (by norm_num), val 7 (by norm_num),
    val 8 (by norm_num), val 9 (by norm_num), val 10 (by norm_num), val 11 (by norm_num)]
  rfl
