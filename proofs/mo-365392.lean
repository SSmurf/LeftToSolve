import OMAStatements.S_mo_365392
import Mathlib

namespace OMA.Aux365392

open OMA.S_mo_365392

lemma w_ge (k : ℕ) (hk : 0 < k) : k + 1 ≤ gapWeight k := by
  have := Nat.add_two_le_nth_prime (k - 1)
  unfold gapWeight
  omega

lemma nth_ge (j : ℕ) (hj : 2 ≤ j) : j + 3 ≤ Nat.nth Nat.Prime j := by
  induction j, hj using Nat.le_induction with
  | base => rw [Nat.nth_prime_two_eq_five]
  | succ j hj ih =>
    have h : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    omega

lemma w_ge3 (k : ℕ) (hk : 3 ≤ k) : k + 2 ≤ gapWeight k := by
  have := nth_ge (k - 1) (by omega)
  unfold gapWeight
  omega

lemma w_one : gapWeight 1 = 2 := Nat.nth_prime_zero_eq_two

lemma w_prime (k : ℕ) : (gapWeight k).Prime := Nat.prime_nth_prime _

lemma chain_cons {p s k : ℕ} {ks : List ℕ} (h : GapChain p s (k :: ks)) :
    p.Prime ∧ 0 < k ∧ GapChain (p + 2 * k) s ks := by
  cases h with
  | step hp ho hk he hgap tail =>
    subst he
    exact ⟨hp, hk, tail⟩

lemma chain_head {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : p.Prime := by
  cases h <;> assumption

lemma chain_sum {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) :
    s = p + 2 * ks.sum ∧ ∀ k ∈ ks, 0 < k := by
  induction h with
  | single p hp ho => simp
  | step hp ho hk he hgap tail ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [List.sum_cons]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact ih2 x hx

lemma prod_ge (ks : List ℕ) (hpos : ∀ k ∈ ks, 0 < k) :
    ks.sum + 1 ≤ (ks.map gapWeight).prod := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have h1 := w_ge k (hpos k List.mem_cons_self)
    have h2 := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    have e : (k + 1) * (ks.sum + 1) = k * ks.sum + k + ks.sum + 1 := by ring
    calc k + ks.sum + 1 ≤ (k + 1) * (ks.sum + 1) := by
          rw [e]
          linarith [Nat.zero_le (k * ks.sum)]
      _ ≤ gapWeight k * (ks.map gapWeight).prod := Nat.mul_le_mul h1 h2

lemma prod_gt (a b c : ℕ) (rest : List ℕ) (hpos : ∀ k ∈ a :: b :: c :: rest, 0 < k) :
    2 * (a :: b :: c :: rest).sum < ((a :: b :: c :: rest).map gapWeight).prod := by
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have hc : 0 < c := hpos c (by simp)
  have hR := prod_ge rest (fun x hx => hpos x (by simp [hx]))
  have h1 : (a + 1) * (b + 1) ≤ gapWeight a * gapWeight b :=
    Nat.mul_le_mul (w_ge a ha) (w_ge b hb)
  have h2 : (a + 1) * (b + 1) * (c + 1) ≤ gapWeight a * gapWeight b * gapWeight c :=
    Nat.mul_le_mul h1 (w_ge c hc)
  have h3 : 2 * (a + b + c) + 2 ≤ (a + 1) * (b + 1) * (c + 1) := by
    have e1 : a ≤ a * b := Nat.le_mul_of_pos_right a hb
    have e2 : b ≤ b * c := Nat.le_mul_of_pos_right b hc
    have e3 : c ≤ a * c := Nat.le_mul_of_pos_left c ha
    have e4 : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
    nlinarith
  have h4 : (2 * (a + b + c) + 2) * (rest.sum + 1) ≤
      gapWeight a * gapWeight b * gapWeight c * (rest.map gapWeight).prod :=
    Nat.mul_le_mul (h3.trans h2) hR
  simp only [List.map_cons, List.prod_cons, List.sum_cons]
  have h5 : gapWeight a * (gapWeight b * (gapWeight c * (rest.map gapWeight).prod)) =
      gapWeight a * gapWeight b * gapWeight c * (rest.map gapWeight).prod := by ring
  rw [h5]
  have h6 : (2 * (a + b + c) + 2) * (rest.sum + 1) =
      2 * (a + b + c) * rest.sum + 2 * (a + b + c) + 2 * rest.sum + 2 := by ring
  rw [h6] at h4
  linarith [Nat.zero_le (2 * (a + b + c) * rest.sum)]

end OMA.Aux365392

open OMA.Aux365392 OMA.S_mo_365392 in
theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro h N
    obtain ⟨n, hn, _, _, r, ks, hleast, hchain, hprod⟩ := h (N + 4)
    obtain ⟨hr, hp1, hp2⟩ := hleast.1
    have hrn : n - r ≥ 2 := hp1.two_le
    obtain ⟨hsum, hpos⟩ := chain_sum hchain
    have hS : ks.sum = r := by omega
    rw [← hS] at hprod
    match ks, hchain, hpos, hprod, hS with
    | [], _, _, _, hS =>
      simp at hS
      omega
    | [k], _, hpos, hprod, hS =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero] at hprod hS
      have h2 : 2 ∣ gapWeight k := ⟨k, hprod⟩
      rcases (w_prime k).eq_one_or_self_of_dvd 2 h2 with h | h
      · omega
      · have hk : k = 1 := by omega
        refine ⟨n - 1, by omega, ?_, ?_⟩
        · have : n - r = n - 1 := by omega
          rw [← this]; exact hp1
        · have : n + r = n - 1 + 2 := by omega
          rw [← this]; exact hp2
    | [a, b], hchain, hpos, hprod, hS =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero] at hprod hS
      have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hwa := w_ge a ha
      have hwb := w_ge b hb
      have hmul : (a + 1) * (b + 1) ≤ 2 * (a + b) := by
        rw [← hprod]
        exact Nat.mul_le_mul hwa hwb
      obtain ⟨hpa, -, hc1⟩ := chain_cons hchain
      obtain ⟨hpq, -, hc2⟩ := chain_cons hc1
      have hq' := chain_head hc2
      have hab : a = 1 ∨ b = 1 := by
        by_contra hne
        push_neg at hne
        have h2a : 2 ≤ a := by omega
        have h2b : 2 ≤ b := by omega
        nlinarith
      rcases hab with h1 | h1
      · subst h1
        rw [w_one] at hprod
        have hb2 : b ≤ 2 := by
          by_contra hb3
          have := w_ge3 b (by omega)
          omega
        exact ⟨n - r, by omega, hpa, hpq⟩
      · subst h1
        rw [w_one] at hprod
        have ha2 : a ≤ 2 := by
          by_contra ha3
          have := w_ge3 a (by omega)
          omega
        exact ⟨n - r + 2 * a, by omega, hpq, hq'⟩
    | a :: b :: c :: rest, _, hpos, hprod, _ =>
      have := prod_gt a b c rest hpos
      omega
  · intro h N
    obtain ⟨p, hpN, hp, hp2⟩ := h (max N 3)
    have hN : N ≤ p := (le_max_left _ _).trans hpN
    have h3 : 3 ≤ p := (le_max_right _ _).trans hpN
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have hnp : ¬ (p + 1).Prime := by
      intro hq
      rcases hq.eq_two_or_odd' with h | h
      · omega
      · obtain ⟨m, hm⟩ := hodd
        obtain ⟨m', hm'⟩ := h
        omega
    refine ⟨p + 1, by omega, by omega, hnp, 1, [1], ⟨⟨one_pos, ?_, hp2⟩, fun s hs => hs.1⟩, ?_, ?_⟩
    · exact hp
    · exact GapChain.step hp h3 one_pos rfl
        (fun j hj1 hj2 => by
          have : j = p + 1 := by omega
          rw [this]; exact hnp)
        (GapChain.single (p + 2) hp2 (by omega))
    · simp [w_one]
