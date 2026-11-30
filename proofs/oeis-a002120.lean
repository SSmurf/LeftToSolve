import OMAStatements.S_oeis_a002120
import Mathlib

namespace OMA.S_oeis_a002120.Proof

def A : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => -2
  | (n + 3) =>
    (if Nat.Prime (n + 3) then (-1 : ℤ) ^ (n + 3 + 1) * ((n + 3 : ℕ) : ℤ) else 0) - A (n + 1) +
      ∑ q ∈ ((Finset.range (n + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach,
        A (n + 3 - q.1)
decreasing_by
  · omega
  · have := (Finset.mem_filter.1 q.2).2.2
    omega

lemma A_spec : IsA002120 A := by
  refine ⟨by rw [A], by rw [A], by rw [A], fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [A, Finset.sum_attach _ (fun q => A (m + 3 - q))]
  simp only [show m + 3 - 2 = m + 1 from rfl]
  ring

end OMA.S_oeis_a002120.Proof

open OMA.S_oeis_a002120 OMA.S_oeis_a002120.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨A, A_spec, fun b hb => ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨h0, h1, h2, hrec⟩ := hb
    obtain ⟨g0, g1, g2, grec⟩ := A_spec
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n
      · rw [h0, g0]
      · rw [h1, g1]
      · rw [h2, g2]
    · have e1 := hrec n (by omega)
      have e2 := grec n (by omega)
      have hs : ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q) =
          ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), A (n - q) :=
        Finset.sum_congr rfl fun q hq => ih _ (by
          have := (Finset.mem_filter.1 hq).2.2
          omega)
      have h2' := ih (n - 2) (by omega)
      rw [hs, h2'] at e1
      linarith
