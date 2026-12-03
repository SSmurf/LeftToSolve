import OMAStatements.S_mo_371240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro P hP
  refine ⟨?_, ∏ p ∈ P, p, rfl⟩
  induction P using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | insert p s hps ih =>
    obtain ⟨x, y, hxy⟩ := ih fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨hp, u, v, huv⟩ := hP p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' := (hP q (Finset.mem_insert_of_mem hq)).1
      exact (Nat.coprime_primes hp hq').2 (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp]
    refine ⟨u * x - v * y, u * y + v * x, ?_⟩
    have h1 : ((p - 1 : ℕ) : ℤ) = u ^ 2 + v ^ 2 := by
      rw [Nat.cast_sub hp.one_lt.le, huv]
      push_cast
      ring
    rw [Nat.cast_mul, hxy, h1]
    ring
