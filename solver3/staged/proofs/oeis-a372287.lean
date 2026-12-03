import OMAStatements.S_oeis_a372287
import Mathlib

namespace OMA.S_oeis_a372287.Proof

open OMA.S_oeis_a372287

theorem oddPart_odd : ∀ x : ℕ, 0 < x → oddPart x % 2 = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [oddPart]
    split_ifs with h
    · exact ih (x / 2) (by omega) (by omega)
    · omega

theorem oddPart_mod3 : ∀ x : ℕ, x % 3 ≠ 0 → oddPart x % 3 ≠ 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [oddPart]
    split_ifs with h
    · exact ih (x / 2) (by omega) (by omega)
    · exact hx

theorem step_even (x : ℕ) (h : x % 2 = 0) : collatzStep x = x / 2 := by
  simp [collatzStep, h]

theorem step_odd (x : ℕ) (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  simp [collatzStep, h]

theorem lemB : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = oddPart x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [oddPart]
    split_ifs with h
    · obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, step_even x h.2, hj]
    · exact ⟨0, rfl⟩

theorem lemA : ∀ x : ℕ, 0 < x → ∀ t, collatzStep^[t] x = 1 →
    ∃ t', t' ≤ t ∧ collatzStep^[t'] (oddPart x) = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx t ht
    rw [oddPart]
    split_ifs with h
    · cases t with
      | zero =>
        have : x = 1 := ht
        omega
      | succ t =>
        rw [Function.iterate_succ_apply, step_even x h.2] at ht
        obtain ⟨t', h1, h2⟩ := ih (x / 2) (by omega) (by omega) t ht
        exact ⟨t', by omega, h2⟩
    · exact ⟨t, le_rfl, ht⟩

theorem red_odd (y : ℕ) : reduced y % 2 = 1 := oddPart_odd _ (by omega)

theorem red_mod3 (y : ℕ) : reduced y % 3 ≠ 0 := oddPart_mod3 _ (by omega)

theorem fwd : ∀ t m : ℕ, m % 2 = 1 → collatzStep^[t] m = 1 → ∃ n, reduced^[n] m = 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro m hm ht
    by_cases h1 : m = 1
    · exact ⟨0, h1⟩
    · cases t with
      | zero => exact absurd ht h1
      | succ t =>
        rw [Function.iterate_succ_apply, step_odd m hm] at ht
        obtain ⟨t', h2, h3⟩ := lemA (3 * m + 1) (by omega) t ht
        obtain ⟨n, hn⟩ := ih t' (by omega) (reduced m) (red_odd m) h3
        exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem red_one : reduced 1 = 1 := by
  unfold reduced
  rw [oddPart, dif_pos (by norm_num), oddPart, dif_pos (by norm_num), oddPart,
    dif_neg (by norm_num)]

theorem dir1 (hC : CollatzConjecture) : ColumnCondition := by
  intro k hk
  obtain ⟨t, ht⟩ := hC (2 * k - 1) (by omega)
  obtain ⟨n, hn⟩ := fwd t (2 * k - 1) (by omega) ht
  refine ⟨n + 1, by omega, ?_⟩
  unfold entry
  rw [Nat.add_sub_cancel, hn, red_one]

theorem lemC (m : ℕ) (hm : m % 2 = 1) : ∃ j, collatzStep^[j] m = reduced m := by
  obtain ⟨j, hj⟩ := lemB (3 * m + 1) (by omega)
  refine ⟨j + 1, ?_⟩
  rw [Function.iterate_succ_apply, step_odd m hm]
  exact hj

theorem iterC (m : ℕ) (hm : m % 2 = 1) : ∀ n, ∃ j, collatzStep^[j] m = reduced^[n] m := by
  intro n
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    have hodd : (reduced^[n] m) % 2 = 1 := by
      cases n with
      | zero => exact hm
      | succ n =>
        rw [Function.iterate_succ_apply']
        exact red_odd _
    obtain ⟨i, hi⟩ := lemC _ hodd
    refine ⟨i + j, ?_⟩
    rw [Function.iterate_add_apply, hj, hi, Function.iterate_succ_apply']

theorem dir2 (hC : ColumnCondition) : CollatzConjecture := by
  intro x hx
  obtain ⟨j0, hj0⟩ := lemB x hx
  have hodd := oddPart_odd x hx
  obtain ⟨n, hn, he⟩ := hC ((oddPart x + 1) / 2) (by omega)
  have e1 : 2 * ((oddPart x + 1) / 2) - 1 = oddPart x := by omega
  unfold entry at he
  rw [e1] at he
  have e2 : reduced (reduced^[n - 1] (oddPart x)) = reduced^[n] (oddPart x) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Function.iterate_succ_apply']
  have h2 := red_odd (reduced^[n - 1] (oddPart x))
  have h3 := red_mod3 (reduced^[n - 1] (oddPart x))
  rw [e2] at he h2 h3
  obtain ⟨j, hj⟩ := iterC (oddPart x) hodd n
  have hr : reduced^[n] (oddPart x) = 1 ∨ reduced^[n] (oddPart x) = 5 := by omega
  rcases hr with hr | hr
  · refine ⟨j + j0, ?_⟩
    rw [Function.iterate_add_apply, hj0, hj, hr]
  · refine ⟨5 + (j + j0), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hj0, hj, hr]
    decide

end OMA.S_oeis_a372287.Proof

open OMA.S_oeis_a372287.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := ⟨dir1, dir2⟩
