import OMAStatements.S_arxiv_2608_17438
import Mathlib

namespace OMA.S_arxiv_2608_17438.Proof
open OMA.S_arxiv_2608_17438

theorem lab {L : Type*} [Lattice L] (hsd : JoinSemidistributive L) (u p q v : L)
    (hup : u ⋖ p) (huq : u ⋖ q) (hpv : p ⋖ v) (hqv : q ⋖ v) (hne : p ≠ q) (a b : L)
    (ha : IsJoinLabel u p a) (hb : IsJoinLabel q v b) : a = b := by
  have hpq : p ⊓ q = u := by
    rcases hup.eq_or_eq (le_inf hup.le huq.le) inf_le_left with h | h
    · exact h
    · exfalso
      have hle : p ≤ q := inf_eq_left.1 h
      rcases huq.eq_or_eq hup.le hle with h' | h'
      · exact hup.lt.ne h'.symm
      · exact hne h'
  have hap : a ≤ p := ha.1 ▸ le_sup_right
  have hqa : q ⊔ a = v := by
    rcases hqv.eq_or_eq le_sup_left (sup_le hqv.le (hap.trans hpv.le)) with h | h
    · exfalso
      have haq : a ≤ q := sup_eq_left.1 h
      have hau : a ≤ u := hpq ▸ le_inf hap haq
      have : u ⊔ a = u := sup_eq_left.2 hau
      exact hup.lt.ne (this.symm.trans ha.1)
    · exact h
  have hqab : q ⊔ (a ⊓ b) = v := by
    rw [hsd q a b (hqa.trans hb.1.symm), hqa]
  have hba : b ≤ a := (hb.2 hqab inf_le_right).trans inf_le_left
  have hub : u ⊔ b = p := by
    rcases hup.eq_or_eq le_sup_left (sup_le hup.le (hba.trans hap)) with h | h
    · exfalso
      have hbu : b ≤ u := sup_eq_left.1 h
      have : q ⊔ b = q := sup_eq_left.2 (hbu.trans huq.le)
      exact hqv.lt.ne (this.symm.trans hb.1)
    · exact h
  exact le_antisymm (ha.2 hub hba) hba

end OMA.S_arxiv_2608_17438.Proof

open OMA.S_arxiv_2608_17438 OMA.S_arxiv_2608_17438.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_17438.main := by
  intro L _ hsd u p q v hup huq hpv hqv hne a b c d ha hb hc hd
  exact ⟨lab hsd u p q v hup huq hpv hqv hne a b ha hb,
    lab hsd u q p v huq hup hqv hpv hne.symm c d hc hd⟩
