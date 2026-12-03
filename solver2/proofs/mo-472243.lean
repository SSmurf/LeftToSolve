import OMAStatements.S_mo_472243
import Mathlib

namespace OMA.Aux472243

open OMA.S_mo_472243

/-- The supremum cut of a nonempty bounded family. -/
def supCut (S : Cut → Prop) (hne : ∃ x, S x) (hb : ∃ b, ∀ x, S x → Below x b) : Cut where
  lo q := ∃ x, S x ∧ x.lo q
  hi q := ∃ q' : ℚ, q' < q ∧ ¬ ∃ x, S x ∧ x.lo q'
  hasLo := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp⟩ := x.hasLo
    exact ⟨p, x, hx, hp⟩
  hasHi := by
    obtain ⟨b, hb⟩ := hb
    obtain ⟨q0, hq0⟩ := b.hasHi
    refine ⟨q0 + 1, q0, by linarith, ?_⟩
    rintro ⟨x, hx, hxl⟩
    exact lt_irrefl q0 (x.sep hxl ((hb x hx).2 q0 hq0))
  down := by
    rintro p q hpq ⟨x, hx, hxl⟩
    exact ⟨x, hx, x.down hpq hxl⟩
  up := by
    rintro p q hpq ⟨q', hq', hn⟩
    exact ⟨q', lt_trans hq' hpq, hn⟩
  roundLo := by
    rintro p ⟨x, hx, hxl⟩
    obtain ⟨q, hq, hql⟩ := x.roundLo hxl
    exact ⟨q, hq, x, hx, hql⟩
  roundHi := by
    rintro q ⟨q', hq', hn⟩
    exact ⟨(q' + q) / 2, by linarith, q', by linarith, hn⟩
  sep := by
    rintro p q ⟨x, hx, hxl⟩ ⟨q', hq', hn⟩
    by_contra hpq
    rw [not_lt] at hpq
    exact hn ⟨x, hx, x.down (lt_of_lt_of_le hq' hpq) hxl⟩
  located := by
    intro p q hpq
    by_cases h : ∃ x, S x ∧ x.lo p
    · exact Or.inl h
    · exact Or.inr ⟨p, hpq, h⟩

end OMA.Aux472243

open OMA.Aux472243 OMA.S_mo_472243 in
theorem OMA.solution : type_of% @OMA.S_mo_472243.main := by
  intro _ _ _ S hne hb _
  refine ⟨supCut S hne hb, ?_, ?_⟩
  · intro x hx
    refine ⟨fun q hq => ⟨x, hx, hq⟩, ?_⟩
    rintro q ⟨q', hq', hn⟩
    rcases x.located hq' with h | h
    · exact absurd ⟨x, hx, h⟩ hn
    · exact h
  · intro q hq
    exact hq
