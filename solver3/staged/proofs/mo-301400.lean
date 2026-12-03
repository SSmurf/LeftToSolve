import OMAStatements.S_mo_301400
import Mathlib

namespace OMA.S_mo_301400.Proof

open OMA.S_mo_301400

theorem noTri : ∀ a b c : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b →
    (SimpleGraph.cycleGraph 5).Adj b c → a ≠ c → ¬ (SimpleGraph.cycleGraph 5).Adj a c := by
  simp only [SimpleGraph.cycleGraph_adj]
  decide

theorem dist2 (a b c : Fin 5) (hab : (SimpleGraph.cycleGraph 5).Adj a b)
    (hbc : (SimpleGraph.cycleGraph 5).Adj b c) (hne : a ≠ c) :
    (SimpleGraph.cycleGraph 5).dist a c = 2 := by
  have h1 : (SimpleGraph.cycleGraph 5).dist a c ≤ 2 := by
    simpa using SimpleGraph.dist_le ((SimpleGraph.Walk.nil.cons hbc).cons hab)
  have hr : (SimpleGraph.cycleGraph 5).Reachable a c :=
    ⟨(SimpleGraph.Walk.nil.cons hbc).cons hab⟩
  have h0 : (SimpleGraph.cycleGraph 5).dist a c ≠ 0 := fun h => hne (hr.dist_eq_zero_iff.1 h)
  have h3 : (SimpleGraph.cycleGraph 5).dist a c ≠ 1 := fun h =>
    noTri a b c hab hbc hne (SimpleGraph.dist_eq_one_iff_adj.1 h)
  omega

theorem part1 : ArrowsI3 (SimpleGraph.cycleGraph 5) := by
  intro O hO
  have key : ∀ a b c : Fin 5, O a b → O b c → a ≠ c →
      ∃ a b c : Fin 5, O a b ∧ O b c ∧ (SimpleGraph.cycleGraph 5).dist a c = 2 :=
    fun a b c hab hbc hne =>
      ⟨a, b, c, hab, hbc, dist2 a b c (hO.1 _ _ hab) (hO.1 _ _ hbc) hne⟩
  have d : ∀ u v : Fin 5, (SimpleGraph.cycleGraph 5).Adj u v → O u v ∨ O v u := by
    intro u v h
    by_cases h1 : O u v
    · exact Or.inl h1
    · right
      by_contra h2
      exact h1 ((hO.2 u v h).2 h2)
  have a01 : (SimpleGraph.cycleGraph 5).Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have a12 : (SimpleGraph.cycleGraph 5).Adj 1 2 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have a23 : (SimpleGraph.cycleGraph 5).Adj 2 3 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have a34 : (SimpleGraph.cycleGraph 5).Adj 3 4 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have a40 : (SimpleGraph.cycleGraph 5).Adj 4 0 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  rcases d 0 1 a01 with p0 | p0 <;> rcases d 1 2 a12 with p1 | p1 <;>
    rcases d 2 3 a23 with p2 | p2 <;> rcases d 3 4 a34 with p3 | p3 <;>
    rcases d 4 0 a40 with p4 | p4 <;>
    first
    | exact key 0 1 2 p0 p1 (by decide)
    | exact key 1 2 3 p1 p2 (by decide)
    | exact key 2 3 4 p2 p3 (by decide)
    | exact key 3 4 0 p3 p4 (by decide)
    | exact key 4 0 1 p4 p0 (by decide)
    | exact key 2 1 0 p1 p0 (by decide)
    | exact key 3 2 1 p2 p1 (by decide)
    | exact key 4 3 2 p3 p2 (by decide)
    | exact key 0 4 3 p4 p3 (by decide)
    | exact key 1 0 4 p0 p4 (by decide)

theorem fromComb {k : ℕ} (G : SimpleGraph (Fin k)) (π : Fin k → Fin k)
    (hπ : Function.Injective π)
    (h : ∀ a b c, G.Adj a b → π a < π b → G.Adj b c → π b < π c → G.Adj a c) :
    ¬ ArrowsI3 G := by
  intro hA
  obtain ⟨a, b, c, hab, hbc, hd⟩ := hA (fun u v => G.Adj u v ∧ π u < π v)
    ⟨fun u v h => h.1, fun u v huv => by
      have hne : π u ≠ π v := fun e => huv.ne (hπ e)
      constructor
      · intro h1 h2
        exact absurd h1.2 (not_lt.2 h2.2.le)
      · intro h1
        refine ⟨huv, ?_⟩
        by_contra h3
        exact h1 ⟨huv.symm, lt_of_le_of_ne (not_lt.1 h3) (Ne.symm hne)⟩⟩
  have := h a b c hab.1 hab.2 hbc.1 hbc.2
  rw [← SimpleGraph.dist_eq_one_iff_adj] at this
  omega

theorem comb3 (k : ℕ) (hk : k < 4) : ∀ f : Fin k → Fin k → Bool, (∀ a b, f a b = f b a) →
    ∃ π : Fin k → Fin k, Function.Injective π ∧
      ∀ a b c, f a b = true → π a < π b → f b c = true → π b < π c → f a c = true := by
  interval_cases k <;> decide +kernel

def A (e01 e02 e03 e12 e13 e23 : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, e01, e02, e03], ![e01, false, e12, e13], ![e02, e12, false, e23],
    ![e03, e13, e23, false]]

theorem comb4 : ∀ e01 e02 e03 e12 e13 e23 : Bool,
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧
      ∀ a b c, A e01 e02 e03 e12 e13 e23 a b = true → π a < π b →
        A e01 e02 e03 e12 e13 e23 b c = true → π b < π c →
        A e01 e02 e03 e12 e13 e23 a c = true := by
  decide +kernel

theorem part2 : ∀ k < 5, ∀ G : SimpleGraph (Fin k), ¬ ArrowsI3 G := by
  intro k hk G
  classical
  by_cases h4 : k < 4
  · obtain ⟨π, hπ, h⟩ := comb3 k h4 (fun a b => decide (G.Adj a b)) (by
      intro a b
      simp [SimpleGraph.adj_comm])
    refine fromComb G π hπ ?_
    intro a b c hab h1 hbc h2
    simpa using h a b c (by simpa using hab) h1 (by simpa using hbc) h2
  · obtain rfl : k = 4 := by omega
    have hA : ∀ a b : Fin 4, A (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) a b =
        decide (G.Adj a b) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [A] <;> exact G.adj_comm _ _
    obtain ⟨π, hπ, h⟩ := comb4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
    refine fromComb G π hπ ?_
    intro a b c hab h1 hbc h2
    have := h a b c (by rw [hA]; simpa using hab) h1 (by rw [hA]; simpa using hbc) h2
    rw [hA] at this
    simpa using this

end OMA.S_mo_301400.Proof

open OMA.S_mo_301400.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_301400.main := ⟨part1, part2⟩
