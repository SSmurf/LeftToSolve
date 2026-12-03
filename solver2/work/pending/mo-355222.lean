import OMAStatements.S_mo_355222
import Mathlib

namespace OMA.Aux355222

open Filter Topology OMA.S_mo_355222

theorem conv_mono (g : ℕ → ℝ) (A : Set ℕ) (N : ℕ) (C : ℝ) (hC : ∀ n, |g n| ≤ C)
    (hm : MonotoneOn g (A ∩ Set.Ici N)) : ∃ l : ℝ, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  by_cases hne : (A ∩ Set.Ici N).Nonempty
  · refine ⟨sSup (g '' (A ∩ Set.Ici N)), ?_⟩
    have hbdd : BddAbove (g '' (A ∩ Set.Ici N)) :=
      ⟨C, by rintro _ ⟨n, -, rfl⟩; exact (abs_le.1 (hC n)).2⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_inf_principal]
    obtain ⟨_, ⟨n0, hn0, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image g) (sub_lt_self _ hε)
    filter_upwards [eventually_ge_atTop (max n0 N)] with n hn hnA
    have hnB : n ∈ A ∩ Set.Ici N := ⟨hnA, le_trans (le_max_right _ _) hn⟩
    have h1 : g n0 ≤ g n := hm hn0 hnB (le_trans (le_max_left _ _) hn)
    have h2 : g n ≤ sSup (g '' (A ∩ Set.Ici N)) := le_csSup hbdd ⟨n, hnB, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · refine ⟨0, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop N] with n hn hnA
    exact absurd ⟨n, hnA, hn⟩ hne

theorem conv_anti (g : ℕ → ℝ) (A : Set ℕ) (N : ℕ) (C : ℝ) (hC : ∀ n, |g n| ≤ C)
    (hm : AntitoneOn g (A ∩ Set.Ici N)) : ∃ l : ℝ, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  obtain ⟨l, hl⟩ := conv_mono (fun n => -g n) A N C (fun n => by rw [abs_neg]; exact hC n)
    (fun a ha b hb hab => neg_le_neg (hm ha hb hab))
  refine ⟨-l, ?_⟩
  have := hl.neg
  simpa using this

theorem M_unit : M Unit := by
  intro f
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) (fun n => f n ())
  refine ⟨Set.range g, Set.infinite_range_of_injective g.injective, fun α => ⟨0, ?_⟩⟩
  rcases hg with hg | hg
  · left
    rintro _ ⟨⟨i, rfl⟩, -⟩ _ ⟨⟨j, rfl⟩, -⟩ hij
    have hij' : i ≤ j := g.le_iff_le.1 hij
    rcases hij'.eq_or_lt with rfl | hlt
    · exact le_refl _
    · exact hg i j hlt
  · right
    rintro _ ⟨⟨i, rfl⟩, -⟩ _ ⟨⟨j, rfl⟩, -⟩ hij
    have hij' : i ≤ j := g.le_iff_le.1 hij
    rcases hij'.eq_or_lt with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (not_le.1 (hg i j hlt))

end OMA.Aux355222

open OMA.Aux355222 OMA.S_mo_355222 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  constructor
  · intro κ hM f hb
    obtain ⟨A, hA, hmon⟩ := hM f
    refine ⟨A, hA, fun α => ?_⟩
    obtain ⟨C, hC⟩ := hb α
    obtain ⟨N, h | h⟩ := hmon α
    · exact conv_mono (fun n => f n α) A N C hC h
    · exact conv_anti (fun n => f n α) A N C hC h
  · intro h
    obtain ⟨A, hA, hconv⟩ := h Unit M_unit (fun n _ => (n : ℝ))
      (fun n => ⟨n, fun _ => by simp⟩)
    obtain ⟨l, hl⟩ := hconv ()
    rw [Metric.tendsto_nhds] at hl
    have h1 := hl 1 one_pos
    rw [eventually_inf_principal, eventually_atTop] at h1
    obtain ⟨N, hN⟩ := h1
    obtain ⟨n, hnA, hn⟩ := hA.exists_gt (max N ⌈l + 1⌉₊)
    have h2 := hN n (le_trans (le_max_left _ _) hn.le) hnA
    rw [Real.dist_eq, abs_lt] at h2
    have h3 : l + 1 ≤ (n : ℝ) := by
      have : (⌈l + 1⌉₊ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn.le
      exact le_trans (Nat.le_ceil _) this
    linarith [h2.2]
