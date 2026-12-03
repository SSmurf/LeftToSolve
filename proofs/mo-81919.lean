import OMAStatements.S_mo_81919
import Mathlib

namespace OMA.Aux81919

open OMA.S_mo_81919

def L (u v : ℤ × ℤ) : ℕ := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

theorem adj_iff (u v : ℤ × ℤ) : grid.Adj u v ↔ L u v = 1 := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [grid, SimpleGraph.fromRel_adj, L, ne_eq, Prod.mk.injEq]
  omega

theorem walk_len : ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), L u v ≤ p.length := by
  intro u v p
  induction p with
  | nil => simp [L]
  | @cons a b c h p ih =>
    have h1 := (adj_iff a b).1 h
    rw [SimpleGraph.Walk.length_cons]
    unfold L at *
    omega

theorem reach : ∀ (n : ℕ) (u v : ℤ × ℤ), L u v = n → ∃ p : grid.Walk u v, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro u v h
    have : u = v := by
      obtain ⟨u1, u2⟩ := u
      obtain ⟨v1, v2⟩ := v
      simp only [L] at h
      simp only [Prod.mk.injEq]
      omega
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro u v h
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    simp only [L] at h
    have key : ∃ w : ℤ × ℤ, L (u1, u2) w = 1 ∧ L w (v1, v2) = n := by
      by_cases h1 : u1 < v1
      · exact ⟨(u1 + 1, u2), by simp only [L]; omega, by simp only [L]; omega⟩
      · by_cases h2 : v1 < u1
        · exact ⟨(u1 - 1, u2), by simp only [L]; omega, by simp only [L]; omega⟩
        · by_cases h3 : u2 < v2
          · exact ⟨(u1, u2 + 1), by simp only [L]; omega, by simp only [L]; omega⟩
          · exact ⟨(u1, u2 - 1), by simp only [L]; omega, by simp only [L]; omega⟩
    obtain ⟨w, hw1, hw2⟩ := key
    obtain ⟨p, hp⟩ := ih w (v1, v2) hw2
    exact ⟨SimpleGraph.Walk.cons ((adj_iff _ _).2 hw1) p, by
      rw [SimpleGraph.Walk.length_cons, hp]⟩

theorem dist_eq (u v : ℤ × ℤ) : grid.dist u v = L u v := by
  obtain ⟨p, hp⟩ := reach (L u v) u v rfl
  apply le_antisymm
  · rw [← hp]; exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := (SimpleGraph.Walk.reachable p).exists_walk_length_eq_dist
    rw [← hq]; exact walk_len q

noncomputable def F (v : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n).image (fun a => (v.1 + a, v.2 + ((n : ℤ) - a.natAbs))) ∪
  (Finset.Ioo (-(n : ℤ)) n).image (fun a => (v.1 + a, v.2 - ((n : ℤ) - a.natAbs)))

theorem set_eq (v : ℤ × ℤ) (n : ℕ) : {w : ℤ × ℤ | L v w = n} = ↑(F v n) := by
  obtain ⟨v1, v2⟩ := v
  ext ⟨w1, w2⟩
  simp only [Set.mem_setOf_eq, F, Finset.coe_union, Finset.coe_image, Set.mem_union,
    Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Finset.mem_Ioo, Prod.mk.injEq, L]
  constructor
  · intro h
    by_cases hb : v2 ≤ w2
    · left; exact ⟨w1 - v1, ⟨by omega, by omega⟩, by omega, by omega⟩
    · right; exact ⟨w1 - v1, ⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro (⟨a, ⟨h1, h2⟩, e1, e2⟩ | ⟨a, ⟨h1, h2⟩, e1, e2⟩) <;> omega

theorem card_F (v : ℤ × ℤ) (n : ℕ) (hn : 1 ≤ n) : (F v n).card = 4 * n := by
  unfold F
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Int.card_Icc, Int.card_Ioo]
  · omega
  · intro a b h
    have := (Prod.ext_iff.1 h).1
    simpa using this
  · intro a b h
    have := (Prod.ext_iff.1 h).1
    simpa using this
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioo] at hx hx'
    obtain ⟨a, ⟨h1, h2⟩, rfl⟩ := hx
    obtain ⟨b, ⟨h3, h4⟩, hb⟩ := hx'
    simp only [Prod.mk.injEq] at hb
    omega

end OMA.Aux81919

open OMA.Aux81919 OMA.S_mo_81919 in
theorem OMA.solution : type_of% @OMA.S_mo_81919.main := by
  constructor
  · rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨(0, 0)⟩⟩
    obtain ⟨p, -⟩ := reach (L u v) u v rfl
    exact p.reachable
  · intro v n hn
    simp only [dist_eq]
    rw [set_eq, Set.ncard_coe_finset, card_F v n hn]
