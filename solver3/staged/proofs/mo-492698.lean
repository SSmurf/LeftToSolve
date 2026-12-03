import OMAStatements.S_mo_492698
import Mathlib

namespace OMA.S_mo_492698.Proof

open OMA.S_mo_492698

def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem sgn_ne (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

abbrev Q : Type := ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))

theorem V_mem (p : ℝ × ℝ × ℝ) : p ∈ V ↔ p.1 * p.2.1 * p.2.2 = 1 := by
  simp [V, sub_eq_zero]

theorem Q_ne (a b : Bool) (w : Q) : sgn a * w.1.1 * (sgn b * w.1.2) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sgn_ne a) (ne_of_gt w.2.1)) (mul_ne_zero (sgn_ne b) (ne_of_gt w.2.2))

noncomputable def G (a b : Bool) (w : Q) : V :=
  ⟨(sgn a * w.1.1, sgn b * w.1.2, (sgn a * w.1.1 * (sgn b * w.1.2))⁻¹),
    (V_mem _).2 (mul_inv_cancel₀ (Q_ne a b w))⟩

theorem G_cont (a b : Bool) : Continuous (G a b) := by
  have c1 : Continuous fun w : Q => sgn a * w.1.1 := by fun_prop
  have c2 : Continuous fun w : Q => sgn b * w.1.2 := by fun_prop
  have c3 : Continuous fun w : Q => (sgn a * w.1.1 * (sgn b * w.1.2))⁻¹ :=
    (c1.mul c2).inv₀ fun w => Q_ne a b w
  exact Continuous.subtype_mk (c1.prodMk (c2.prodMk c3)) _

theorem range_preconnected (a b : Bool) : IsPreconnected (Set.range (G a b)) := by
  have : PreconnectedSpace Q :=
    Subtype.preconnectedSpace ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))).isPreconnected
  exact isPreconnected_range (G_cont a b)

/-- The signs of the first two coordinates. -/
noncomputable def σ (p : V) : Bool × Bool := (decide (0 < p.1.1), decide (0 < p.1.2.1))

theorem pos_of_ne (x : ℝ) (hx : x ≠ 0) : 0 < sgn (decide (0 < x)) * x := by
  by_cases h : 0 < x
  · simp [sgn, h]
  · have : x < 0 := lt_of_le_of_ne (not_lt.1 h) hx
    simpa [sgn, h] using this

theorem mem_range (p : V) : p ∈ Set.range (G (σ p).1 (σ p).2) := by
  obtain ⟨⟨x, y, z⟩, hp⟩ := p
  have h : x * y * z = 1 := (V_mem _).1 hp
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  refine ⟨⟨(sgn (decide (0 < x)) * x, sgn (decide (0 < y)) * y),
    ⟨pos_of_ne x hx, pos_of_ne y hy⟩⟩, ?_⟩
  apply Subtype.ext
  show (sgn (decide (0 < x)) * (sgn (decide (0 < x)) * x),
    sgn (decide (0 < y)) * (sgn (decide (0 < y)) * y),
    (sgn (decide (0 < x)) * (sgn (decide (0 < x)) * x) *
      (sgn (decide (0 < y)) * (sgn (decide (0 < y)) * y)))⁻¹) = (x, y, z)
  rw [← mul_assoc, ← mul_assoc, sgn_mul_self, sgn_mul_self, one_mul, one_mul,
    ← eq_inv_of_mul_eq_one_right h]

theorem σ_cont : Continuous σ := by
  have key : ∀ g : V → ℝ, Continuous g → (∀ p, g p ≠ 0) →
      Continuous fun p : V => decide (0 < g p) := by
    intro g hg hne
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have : (fun p : V => decide (0 < g p)) ⁻¹' {false} = {p | g p < 0} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_lt,
          Set.mem_ofPred_eq]
        exact ⟨fun h => lt_of_le_of_ne h (hne p), le_of_lt⟩
      rw [this]
      exact isOpen_lt hg continuous_const
    · have : (fun p : V => decide (0 < g p)) ⁻¹' {true} = {p | 0 < g p} := by
        ext p
        simp
      rw [this]
      exact isOpen_lt continuous_const hg
  have hV : ∀ p : V, p.1.1 * p.1.2.1 * p.1.2.2 = 1 := fun p => (V_mem _).1 p.2
  refine (key (fun p => p.1.1) (by fun_prop) fun p h0 => ?_).prodMk
    (key (fun p => p.1.2.1) (by fun_prop) fun p h0 => ?_)
  · have := hV p
    rw [h0] at this
    simp at this
  · have := hV p
    rw [h0] at this
    simp at this

end OMA.S_mo_492698.Proof

open OMA.S_mo_492698 OMA.S_mo_492698.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_492698.main := by
  have hbij : Function.Bijective σ_cont.connectedComponentsLift := by
    constructor
    · intro A B hAB
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe A
      obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe B
      rw [Continuous.connectedComponentsLift_apply_coe,
        Continuous.connectedComponentsLift_apply_coe] at hAB
      rw [ConnectedComponents.coe_eq_coe']
      refine (range_preconnected (σ q).1 (σ q).2).subset_connectedComponent (mem_range q) ?_
      rw [← hAB]
      exact mem_range p
    · rintro ⟨a, b⟩
      refine ⟨((G a b ⟨(1, 1), ⟨Set.mem_Ioi.2 one_pos, Set.mem_Ioi.2 one_pos⟩⟩ : V) : ConnectedComponents V), ?_⟩
      rw [Continuous.connectedComponentsLift_apply_coe]
      cases a <;> cases b <;> simp [σ, G, sgn]
  rw [Nat.card_congr (Equiv.ofBijective _ hbij)]
  simp
