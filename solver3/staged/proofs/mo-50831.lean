import OMAStatements.S_mo_50831
import Mathlib

namespace OMA.S_mo_50831.Proof

open OMA.S_mo_50831

/-- No ternary digit equal to `2`. -/
def P (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

theorem P_iff (m : ℕ) : P m ↔ (m % 3 ≠ 2 ∧ P (m / 3)) := by
  unfold P
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by norm_num) hm, List.mem_cons, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, h2⟩

theorem P_mk (q r : ℕ) (hq : P q) (hr : r < 2) : P (3 * q + r) := by
  rw [P_iff]
  have h1 : (3 * q + r) % 3 = r := by omega
  have h2 : (3 * q + r) / 3 = q := by omega
  rw [h1, h2]
  exact ⟨by omega, hq⟩

theorem lemmaA : ∀ N m a b : ℕ, m + a + b ≤ N → P m → P a → P b → a + m = 2 * b → a = m := by
  intro N
  induction N with
  | zero =>
    intro m a b h _ _ _ _
    omega
  | succ N ih =>
    intro m a b h hm ha hb hab
    obtain ⟨hm1, hm2⟩ := (P_iff m).1 hm
    obtain ⟨ha1, ha2⟩ := (P_iff a).1 ha
    obtain ⟨hb1, hb2⟩ := (P_iff b).1 hb
    have hr : a % 3 = m % 3 ∧ a / 3 + m / 3 = 2 * (b / 3) := by omega
    by_cases h0 : m + a + b = 0
    · omega
    · have := ih (m / 3) (a / 3) (b / 3) (by omega) hm2 ha2 hb2 hr.2
      omega

theorem lemmaB : ∀ m : ℕ, ¬ P m → ∃ a b, P a ∧ P b ∧ a < m ∧ b < m ∧ a + m = 2 * b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hq : P (m / 3)
    · have hr : m % 3 = 2 := by
        by_contra h
        exact hm ((P_iff m).2 ⟨h, hq⟩)
      exact ⟨3 * (m / 3) + 0, 3 * (m / 3) + 1, P_mk _ _ hq (by norm_num), P_mk _ _ hq (by norm_num),
        by omega, by omega, by omega⟩
    · have hpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · exact absurd (by simp [P]) hm
        · exact h
      obtain ⟨a, b, ha, hb, ham, hbm, hab⟩ := ih (m / 3) (by omega) hq
      by_cases hr : m % 3 = 2
      · exact ⟨3 * a + 0, 3 * b + 1, P_mk _ _ ha (by norm_num), P_mk _ _ hb (by norm_num),
          by omega, by omega, by omega⟩
      · exact ⟨3 * a + m % 3, 3 * b + m % 3, P_mk _ _ ha (by omega), P_mk _ _ hb (by omega),
          by omega, by omega, by omega⟩

theorem mem_L (n k : ℕ) : k ∈ (List.range' 1 n).filter cantor ↔ 1 ≤ k ∧ k < 1 + n ∧ P (k - 1) := by
  simp [cantor, P, and_assoc]

theorem cond_iff (n : ℕ) :
    (∃ a ∈ (List.range' 1 n).filter cantor, ∃ b ∈ (List.range' 1 n).filter cantor,
      a + (n + 1) = 2 * b) ↔ ¬ P n := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ hn
    rw [mem_L] at ha hb
    have := lemmaA _ n (a - 1) (b - 1) le_rfl hn ha.2.2 hb.2.2 (by omega)
    omega
  · intro hn
    obtain ⟨a, b, ha, hb, han, hbn, hab⟩ := lemmaB n hn
    refine ⟨a + 1, (mem_L n _).2 ⟨by omega, by omega, by simpa using ha⟩, b + 1,
      (mem_L n _).2 ⟨by omega, by omega, by simpa using hb⟩, by omega⟩

end OMA.S_mo_50831.Proof

open OMA.S_mo_50831 OMA.S_mo_50831.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_50831.main := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : greedyList (n + 1) =
        if ∃ a ∈ greedyList n, ∃ b ∈ greedyList n, a + (n + 1) = 2 * b then greedyList n
        else greedyList n ++ [n + 1] := rfl
    rw [hstep, ih, List.range'_1_concat, List.filter_append, Nat.add_comm 1 n]
    by_cases hn : P n
    · rw [if_neg (fun h => (cond_iff n).1 h hn)]
      have : cantor (n + 1) = true := by simpa [cantor, P] using hn
      simp [this]
    · rw [if_pos ((cond_iff n).2 hn)]
      have : cantor (n + 1) = false := by simpa [cantor, P] using hn
      simp [this]
