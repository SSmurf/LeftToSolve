import OMAStatements.S_mo_223156
import Mathlib

namespace M223
open OMA.S_mo_223156

theorem av (k M : ℕ) [NeZero M] (bad : List ℤ) (Q : Finset (ZMod M))
    (h1 : ∀ u : ZMod M, u ^ k ∈ Q ∧ -(u ^ k) ∈ Q)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ Q, ∀ r ∈ bad, p + q + t ≠ ((r : ℤ) : ZMod M)) :
    Avoids k M bad := by
  intro n hn hbad
  obtain ⟨x, y, z, a, b, c, ha, hb, hc, rfl⟩ := hn
  have e : (((a * x ^ k + b * y ^ k + c * z ^ k) % (M : ℤ) : ℤ) : ZMod M)
      = ((a * x ^ k + b * y ^ k + c * z ^ k : ℤ) : ZMod M) := ZMod.intCast_mod _ _
  have A : ∀ (s w : ℤ), (s = 1 ∨ s = -1) → ((s * w ^ k : ℤ) : ZMod M) ∈ Q := by
    intro s w hs
    rcases hs with rfl | rfl
    · simpa using (h1 (w : ZMod M)).1
    · simpa using (h1 (w : ZMod M)).2
  exact h2 _ (A a x ha) _ (A b y hb) _ (A c z hc) _ hbad (by rw [e]; push_cast; ring)

end M223

theorem OMA.solution : type_of% @OMA.S_mo_223156.main := by
  refine ⟨?_, M223.av 3 9 _ {0, 1, 8} (by decide +kernel) (by decide +kernel),
    M223.av 4 8 _ {0, 1, 7} (by decide +kernel) (by decide +kernel),
    M223.av 5 11 _ {0, 1, 10} (by decide +kernel) (by decide +kernel),
    M223.av 6 9 _ {0, 1, 8} (by decide +kernel) (by decide +kernel),
    M223.av 6 13 _ {0, 1, 12} (by decide +kernel) (by decide +kernel),
    M223.av 7 29 _ {0, 1, 12, 17, 28} (by decide +kernel) (by decide +kernel),
    M223.av 7 43 _ {0, 1, 6, 7, 36, 37, 42} (by decide +kernel) (by decide +kernel),
    M223.av 7 49 _ {0, 1, 18, 19, 30, 31, 48} (by decide +kernel) (by decide +kernel)⟩
  ext n
  simp only [Set.mem_univ, iff_true]
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · exact ⟨m, m - 1, 1, 1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by ring⟩
  · exact ⟨m + 1, m, 0, 1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by ring⟩
