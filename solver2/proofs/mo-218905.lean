import OMAStatements.S_mo_218905
import Mathlib

namespace OMA.Aux218905

lemma sq_zero {k : Type} [Field k] (x : DualNumber k) (h : x.fst = 0) : x * x = 0 := by
  apply TrivSqZeroExt.ext
  · simp [h]
  · simp [h]

lemma snd_j {k : Type} [Field k] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : E.j = 0 ∨ E.j = 1728) (D : WeierstrassCurve (DualNumber k)) [D.IsElliptic]
    (hmap : D.map (TrivSqZeroExt.fstHom k k k).toRingHom = E) : D.j.snd = 0 := by
  have h4 : (D.c₄).fst = E.c₄ := by
    rw [← hmap, WeierstrassCurve.map_c₄]
    rfl
  have h6 : (D.c₆).fst = E.c₆ := by
    rw [← hmap, WeierstrassCurve.map_c₆]
    rfl
  rcases hE with hE | hE
  · have h40 : E.c₄ = 0 := (WeierstrassCurve.j_eq_zero_iff E).1 hE
    have hD4 : D.c₄ * D.c₄ = 0 := sq_zero _ (h4.trans h40)
    have hj : D.j = 0 :=
      (WeierstrassCurve.j_eq_zero_iff' D).2 (by rw [pow_succ, pow_two, hD4, zero_mul])
    rw [hj]
    rfl
  · have hj : (E.Δ' : k) * E.j = E.c₄ ^ 3 := by
      rw [WeierstrassCurve.j, Units.mul_inv_cancel_left]
    have hc := E.c_relation
    have h60 : E.c₆ ^ 2 = 0 := by
      rw [WeierstrassCurve.coe_Δ', hE] at hj
      linear_combination hc - hj
    have h6' : E.c₆ = 0 := by simpa using h60
    have hD6 : D.c₆ * D.c₆ = 0 := sq_zero _ (h6.trans h6')
    have hcD := D.c_relation
    have hjD : D.j = 1728 := by
      rw [WeierstrassCurve.j]
      have h3 : D.c₄ ^ 3 = (D.Δ' : DualNumber k) * 1728 := by
        rw [WeierstrassCurve.coe_Δ']
        linear_combination -hcD + hD6
      rw [h3, Units.inv_mul_cancel_left]
    rw [hjD]
    have h1728 : (1728 : DualNumber k) = ((1728 : ℕ) : DualNumber k) := by norm_cast
    rw [h1728, TrivSqZeroExt.snd_natCast]

end OMA.Aux218905

theorem OMA.solution : type_of% @OMA.S_mo_218905.main := by
  intro k _ _ E _ hE hsurj
  obtain ⟨D, hD, hmap, hv⟩ := hsurj 1
  have h0 := @OMA.Aux218905.snd_j k _ E _ hE D hD hmap
  rw [h0] at hv
  exact zero_ne_one hv
