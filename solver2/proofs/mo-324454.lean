import OMAStatements.S_mo_324454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hld h1l h1r
  constructor
  · intro x p hp0 hps n
    induction n with
    | zero => rw [hps 0, hp0]
    | succ n ih => rw [hps (n + 1), ih, hld, ← hps n, ← ih]
  · intro hperm hab hassoc
    have hall : ∀ a : X, a = one := by
      intro a
      obtain ⟨s, hs⟩ : ∃ s : ℕ → X × X,
          s = fun n => Nat.rec (a, a) (fun _ p => (p.2, op p.2 p.1)) n := ⟨_, rfl⟩
      have hs0 : s 0 = (a, a) := by subst hs; rfl
      have hss : ∀ n, s (n + 1) = ((s n).2, op (s n).2 (s n).1) := by
        intro n
        subst hs
        rfl
      obtain ⟨n, hn⟩ := hperm a a (fun n => (s n).1) (by simp [hs0]) (by simp [hss, hs0])
        (by intro n; simp [hss])
      have hC : ∀ n, op (s n).1 a = op a (s n).1 ∧ op (s n).2 a = op a (s n).2 := by
        intro n
        induction n with
        | zero => simp [hs0]
        | succ n ih =>
          rw [hss]
          refine ⟨ih.2, ?_⟩
          show op (op (s n).2 (s n).1) a = op a (op (s n).2 (s n).1)
          rw [hassoc, ih.1, ← hassoc, ih.2, hassoc]
      have h2 := (hC n).1
      rw [hn, h1l, h1r] at h2
      exact h2
    obtain ⟨a, b, hne⟩ := hab
    exact hne ((hall a).trans (hall b).symm)
