import OMAStatements.S_mo_357473
import Mathlib

namespace OMA.S_mo_357473.Proof

open OMA.S_mo_357473

lemma low1 : ∀ N < 7, (Nat.primeFactors N).card = 1 → N % 2 = 1 →
    ∃ n < 7, n + Nat.totient n = N := by decide +kernel

lemma low2 : ∀ N < 35, (Nat.primeFactors N).card = 2 → N % 2 = 1 →
    ∃ n < 35, n + Nat.totient n = N := by decide +kernel

lemma low3 : ∀ N < 195, (Nat.primeFactors N).card = 3 → N % 2 = 1 →
    ∃ n < 195, n + Nat.totient n = N := by decide +kernel

lemma no1 : ∀ n ≤ 7, n + Nat.totient n ≠ 7 := by decide +kernel

lemma no2 : ∀ n ≤ 35, n + Nat.totient n ≠ 35 := by decide +kernel

lemma no3 : ∀ n ≤ 195, n + Nat.totient n ≠ 195 := by decide +kernel

lemma least (r N0 : ℕ) (hodd : Odd N0) (hsq : Squarefree N0) (hc : N0.primeFactors.card = r)
    (hno : ∀ n ≤ N0, n + Nat.totient n ≠ N0)
    (hlow : ∀ N < N0, (Nat.primeFactors N).card = r → N % 2 = 1 →
      ∃ n < N0, n + Nat.totient n = N) :
    IsLeast {N | OddSqfreeProd r N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} N0 := by
  constructor
  · refine ⟨⟨hodd, hsq, hc⟩, fun n hn => ?_⟩
    by_cases h : n ≤ N0
    · exact hno n h hn
    · omega
  · rintro N ⟨⟨ho, -, hcN⟩, hN⟩
    by_contra hlt
    obtain ⟨n, -, hn⟩ := hlow N (by omega) hcN (Nat.odd_iff.1 ho)
    exact hN n hn

end OMA.S_mo_357473.Proof

open OMA.S_mo_357473 OMA.S_mo_357473.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_357473.main :=
  ⟨least 1 7 (by decide) (by decide +kernel) (by decide +kernel) no1 low1,
   least 2 35 (by decide) (by decide +kernel) (by decide +kernel) no2 low2,
   least 3 195 (by decide) (by decide +kernel) (by decide +kernel) no3 low3⟩
