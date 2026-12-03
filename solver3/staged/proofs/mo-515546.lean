import OMAStatements.S_mo_515546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk2, hkn⟩ := hk
  constructor
  · intro hp
    have hdvd : k ∣ Nat.factorial n + k :=
      Dvd.dvd.add (Nat.dvd_factorial (by omega) hkn) (dvd_refl k)
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · omega
    · have := Nat.factorial_pos n
      omega
  · intro hp
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hqn : q ≤ n := (Nat.le_of_dvd (by omega) hqk).trans hkn
    have hq1 : q ∣ primorial n := by
      unfold primorial
      exact Finset.dvd_prod_of_mem _ (by simp [hq, Nat.lt_succ_of_le hqn])
    have hdvd : q ∣ primorial n + k := Dvd.dvd.add hq1 hqk
    have hpos : 0 < primorial n := primorial_pos n
    have hqle : q ≤ k := Nat.le_of_dvd (by omega) hqk
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · exact hq.one_lt.ne' h
    · omega
