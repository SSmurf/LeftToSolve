import OMAStatements.S_mo_372973
import Mathlib

namespace OMA.Aux372973

open OMA.S_mo_372973

lemma N_le {m : ℕ} (w : Fin m → Bool) (n : ℕ) (h1 : 1 ≤ n) (h : Occurs w n) : N w ≤ n :=
  Nat.sInf_le ⟨h1, h⟩

lemma dec_iff {P : Prop} [Decidable P] {b : Bool} (h : decide P = b) : P ↔ b = true := by
  subst h
  simp

def chk (v : ℕ → Bool) (m j B : ℕ) : Bool :=
  (List.range B).all fun k => (List.range (B / (k + j) + 1)).all fun c =>
    !(decide (1 ≤ k) && decide ((k + j) * c < B) &&
      (List.range m).all fun i => decide ((k + j) * c % (k + i) = 0) == v i)

lemma le_N {m : ℕ} (v : ℕ → Bool) (j B : ℕ) (hj : j < m) (hvj : v j = true)
    (hc : chk v m j B = true) (hne : ∃ n, 1 ≤ n ∧ Occurs (fun i : Fin m => v i) n) :
    B ≤ N (fun i : Fin m => v i) := by
  apply le_csInf hne
  rintro n ⟨hn1, k, hk1, hk⟩
  have hd : k + j ∣ n := (hk ⟨j, hj⟩).mpr hvj
  obtain ⟨c, rfl⟩ := hd
  by_contra hlt
  have hlt := not_le.mp hlt
  have hkB : k < B := by
    have : k + j ≤ (k + j) * c := Nat.le_of_dvd (by omega) (dvd_mul_right _ _)
    omega
  have hcB : c < B / (k + j) + 1 := by
    have : c ≤ B / (k + j) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    omega
  unfold chk at hc
  rw [List.all_eq_true] at hc
  have h1 := hc k (List.mem_range.mpr hkB)
  rw [List.all_eq_true] at h1
  have h2 := h1 c (List.mem_range.mpr hcB)
  have h3 : (List.range m).all (fun i => decide ((k + j) * c % (k + i) = 0) == v i) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hki := hk ⟨i, List.mem_range.mp hi⟩
    have e : ((k + j) * c % (k + i) = 0) ↔ v i = true :=
      ⟨fun h => hki.mp (Nat.dvd_of_mod_eq_zero h), fun h => Nat.mod_eq_zero_of_dvd (hki.mpr h)⟩
    by_cases hx : (k + j) * c % (k + i) = 0
    · rw [e.mp hx, decide_eq_true hx]
      rfl
    · have hv : v i = false := Bool.eq_false_iff.mpr (fun h => hx (e.mpr h))
      rw [hv, decide_eq_false hx]
      rfl
  rw [h3, decide_eq_true hk1, decide_eq_true hlt] at h2
  exact absurd h2 (by decide)

lemma maxN_eq (m B : ℕ) (hup : ∀ w : Fin m → Bool, N w ≤ B) (w0 : Fin m → Bool)
    (hlow : B ≤ N w0) : maxN m = B := by
  apply le_antisymm
  · exact Finset.sup_le fun w _ => hup w
  · exact hlow.trans (Finset.le_sup (f := fun w : Fin m → Bool => N w) (Finset.mem_univ w0))

def tab1 : List (ℕ × ℕ) := [(1, 1), (1, 2)]

lemma up1aux : ∀ a : Bool, ∃ p ∈ tab1, (1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2) ∧
    decide (p.2 + 0 ∣ p.1) = a := by
  intro a
  cases a <;> decide +kernel

lemma up1 (w : Fin 1 → Bool) : N w ≤ 1 := by
  obtain ⟨p, -, ⟨h1, h2, h3⟩, e0⟩ := up1aux (w 0)
  refine (N_le w p.1 h1 ⟨p.2, h3, fun i => ?_⟩).trans h2
  fin_cases i
  · exact dec_iff e0

lemma low1 : 1 ≤ N (fun i : Fin 1 => (fun _ => true : ℕ → Bool) i) := by
  refine le_N (m := 1) (fun _ => true) 0 1 (by norm_num) (by decide) (by decide +kernel) ⟨1, by norm_num, 1, by norm_num, ?_⟩
  decide

def tab2 : List (ℕ × ℕ) := [(1, 1), (1, 2), (2, 1), (3, 2)]

lemma up2aux : ∀ a b : Bool, ∃ p ∈ tab2, (1 ≤ p.1 ∧ p.1 ≤ 3 ∧ 1 ≤ p.2) ∧
    decide (p.2 + 0 ∣ p.1) = a ∧ decide (p.2 + 1 ∣ p.1) = b := by
  intro a
  cases a <;> decide +kernel

lemma up2 (w : Fin 2 → Bool) : N w ≤ 3 := by
  obtain ⟨p, -, ⟨h1, h2, h3⟩, e0, e1⟩ := up2aux (w 0) (w 1)
  refine (N_le w p.1 h1 ⟨p.2, h3, fun i => ?_⟩).trans h2
  fin_cases i
  · exact dec_iff e0
  · exact dec_iff e1

lemma low2 : 3 ≤ N (fun i : Fin 2 => (fun i => decide (1 ≤ i) : ℕ → Bool) i) := by
  refine le_N (m := 2) (fun i => decide (1 ≤ i)) 1 3 (by norm_num) (by decide) (by decide +kernel) ⟨3, by norm_num, 2, by norm_num, ?_⟩
  decide

def tab3 : List (ℕ × ℕ) := [(1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (5, 3), (6, 1), (20, 3)]

lemma up3aux : ∀ a b c : Bool, ∃ p ∈ tab3, (1 ≤ p.1 ∧ p.1 ≤ 20 ∧ 1 ≤ p.2) ∧
    decide (p.2 + 0 ∣ p.1) = a ∧ decide (p.2 + 1 ∣ p.1) = b ∧ decide (p.2 + 2 ∣ p.1) = c := by
  intro a
  cases a <;> decide +kernel

lemma up3 (w : Fin 3 → Bool) : N w ≤ 20 := by
  obtain ⟨p, -, ⟨h1, h2, h3⟩, e0, e1, e2⟩ := up3aux (w 0) (w 1) (w 2)
  refine (N_le w p.1 h1 ⟨p.2, h3, fun i => ?_⟩).trans h2
  fin_cases i
  · exact dec_iff e0
  · exact dec_iff e1
  · exact dec_iff e2

lemma low3 : 20 ≤ N (fun i : Fin 3 => (fun i => decide (1 ≤ i) : ℕ → Bool) i) := by
  refine le_N (m := 3) (fun i => decide (1 ≤ i)) 1 20 (by norm_num) (by decide) (by decide +kernel) ⟨20, by norm_num, 3, by norm_num, ?_⟩
  decide

def tab4 : List (ℕ × ℕ) := [(1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (4, 1), (5, 2), (5, 3), (6, 1), (6, 3), (12, 1), (15, 2), (20, 2), (20, 3), (42, 4), (168, 5)]

lemma up4aux : ∀ a b c d : Bool, ∃ p ∈ tab4, (1 ≤ p.1 ∧ p.1 ≤ 168 ∧ 1 ≤ p.2) ∧
    decide (p.2 + 0 ∣ p.1) = a ∧ decide (p.2 + 1 ∣ p.1) = b ∧ decide (p.2 + 2 ∣ p.1) = c ∧ decide (p.2 + 3 ∣ p.1) = d := by
  intro a
  cases a <;> decide +kernel

lemma up4 (w : Fin 4 → Bool) : N w ≤ 168 := by
  obtain ⟨p, -, ⟨h1, h2, h3⟩, e0, e1, e2, e3⟩ := up4aux (w 0) (w 1) (w 2) (w 3)
  refine (N_le w p.1 h1 ⟨p.2, h3, fun i => ?_⟩).trans h2
  fin_cases i
  · exact dec_iff e0
  · exact dec_iff e1
  · exact dec_iff e2
  · exact dec_iff e3

lemma low4 : 168 ≤ N (fun i : Fin 4 => (fun i => decide (1 ≤ i) : ℕ → Bool) i) := by
  refine le_N (m := 4) (fun i => decide (1 ≤ i)) 1 168 (by norm_num) (by decide) (by decide +kernel) ⟨168, by norm_num, 5, by norm_num, ?_⟩
  decide

def tab5 : List (ℕ × ℕ) := [(1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (4, 1), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2), (6, 3), (7, 3), (12, 1), (12, 2), (15, 1), (15, 2), (18, 5), (20, 1), (20, 2), (20, 3), (35, 3), (42, 3), (42, 4), (60, 1), (72, 5), (110, 7), (126, 5), (168, 4), (168, 5), (504, 5), (660, 8)]

lemma up5aux : ∀ a b c d e : Bool, ∃ p ∈ tab5, (1 ≤ p.1 ∧ p.1 ≤ 660 ∧ 1 ≤ p.2) ∧
    decide (p.2 + 0 ∣ p.1) = a ∧ decide (p.2 + 1 ∣ p.1) = b ∧ decide (p.2 + 2 ∣ p.1) = c ∧ decide (p.2 + 3 ∣ p.1) = d ∧ decide (p.2 + 4 ∣ p.1) = e := by
  intro a
  cases a <;> decide +kernel

lemma up5 (w : Fin 5 → Bool) : N w ≤ 660 := by
  obtain ⟨p, -, ⟨h1, h2, h3⟩, e0, e1, e2, e3, e4⟩ := up5aux (w 0) (w 1) (w 2) (w 3) (w 4)
  refine (N_le w p.1 h1 ⟨p.2, h3, fun i => ?_⟩).trans h2
  fin_cases i
  · exact dec_iff e0
  · exact dec_iff e1
  · exact dec_iff e2
  · exact dec_iff e3
  · exact dec_iff e4

lemma low5 : 660 ≤ N (fun i : Fin 5 => (fun i => decide (2 ≤ i) : ℕ → Bool) i) := by
  refine le_N (m := 5) (fun i => decide (2 ≤ i)) 2 660 (by norm_num) (by decide) (by decide +kernel) ⟨660, by norm_num, 8, by norm_num, ?_⟩
  decide

def tab6 : List (ℕ × ℕ) := [(1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (4, 1), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2), (6, 3), (7, 2), (7, 3), (8, 3), (10, 5), (12, 1), (12, 2), (15, 1), (15, 2), (18, 4), (18, 5), (20, 1), (20, 2), (20, 3), (24, 3), (28, 2), (30, 1), (30, 5), (35, 2), (35, 3), (40, 3), (40, 5), (42, 2), (42, 3), (42, 4), (56, 3), (60, 1), (60, 2), (60, 3), (60, 4), (72, 4), (72, 5), (105, 2), (110, 6), (110, 7), (126, 4), (126, 5), (140, 2), (168, 3), (168, 4), (168, 5), (210, 10), (280, 3), (360, 7), (396, 7), (504, 4), (504, 5), (660, 7), (660, 8), (990, 6), (1320, 7), (1980, 7), (3960, 7)]

lemma up6aux : ∀ a b c d e f : Bool, ∃ p ∈ tab6, (1 ≤ p.1 ∧ p.1 ≤ 3960 ∧ 1 ≤ p.2) ∧
    decide (p.2 + 0 ∣ p.1) = a ∧ decide (p.2 + 1 ∣ p.1) = b ∧ decide (p.2 + 2 ∣ p.1) = c ∧ decide (p.2 + 3 ∣ p.1) = d ∧ decide (p.2 + 4 ∣ p.1) = e ∧ decide (p.2 + 5 ∣ p.1) = f := by
  intro a
  cases a <;> decide +kernel

lemma up6 (w : Fin 6 → Bool) : N w ≤ 3960 := by
  obtain ⟨p, -, ⟨h1, h2, h3⟩, e0, e1, e2, e3, e4, e5⟩ := up6aux (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  refine (N_le w p.1 h1 ⟨p.2, h3, fun i => ?_⟩).trans h2
  fin_cases i
  · exact dec_iff e0
  · exact dec_iff e1
  · exact dec_iff e2
  · exact dec_iff e3
  · exact dec_iff e4
  · exact dec_iff e5

lemma low6 : 3960 ≤ N (fun i : Fin 6 => (fun i => decide (1 ≤ i) : ℕ → Bool) i) := by
  refine le_N (m := 6) (fun i => decide (1 ≤ i)) 1 3960 (by norm_num) (by decide) (by decide +kernel) ⟨3960, by norm_num, 7, by norm_num, ?_⟩
  decide

end OMA.Aux372973

open OMA.Aux372973 in
theorem OMA.solution : type_of% @OMA.S_mo_372973.main :=
  ⟨maxN_eq 1 1 up1 _ low1, maxN_eq 2 3 up2 _ low2, maxN_eq 3 20 up3 _ low3, maxN_eq 4 168 up4 _ low4, maxN_eq 5 660 up5 _ low5, maxN_eq 6 3960 up6 _ low6⟩
