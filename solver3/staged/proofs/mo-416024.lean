import OMAStatements.S_mo_416024
import Mathlib

namespace OMA.S_mo_416024.Proof

def fam (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (1, 9 * (n + 1) ^ 4 - 3 * (n + 1), 9 * (n + 1) ^ 3 - 1, 9 * (n + 1) ^ 4)

theorem fam_inj : Function.Injective fam := by
  intro m n h
  have h4 : 9 * (m + 1) ^ 4 = 9 * (n + 1) ^ 4 := congrArg (fun p => p.2.2.2) h
  have h5 : (m + 1) ^ 4 = (n + 1) ^ 4 := by omega
  have := Nat.pow_left_injective (by norm_num : 4 ≠ 0) h5
  omega

end OMA.S_mo_416024.Proof

open OMA.S_mo_416024.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_416024.main := by
  refine Set.infinite_of_injective_forall_mem fam_inj (fun n => ?_)
  have h1 : 3 * (n + 1) < 9 * (n + 1) ^ 4 := by
    have : (n + 1) ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have h2 : 1 < 9 * (n + 1) ^ 3 := by
    have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨by norm_num [fam], ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < 9 * (n + 1) ^ 4 - 3 * (n + 1)
    omega
  · show 0 < 9 * (n + 1) ^ 3 - 1
    omega
  · show 0 < 9 * (n + 1) ^ 4
    positivity
  · show Nat.gcd (Nat.gcd 1 _) _ = 1
    simp
  · show 1 ^ 3 + (9 * (n + 1) ^ 4 - 3 * (n + 1)) ^ 3 + (9 * (n + 1) ^ 3 - 1) ^ 3 = (9 * (n + 1) ^ 4) ^ 3
    zify [h1.le, h2.le]
    ring
