import OMAStatements.S_mo_431729
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431729.main) := by
  intro h
  classical
  let f : ℕ → ℚ := fun n => 1 - 1 / ((n : ℚ) + 1)
  have hf : StrictMono f := by
    intro a b hab
    simp only [f]
    have hab' : (a:ℚ) < b := by exact_mod_cast hab
    have ha : (0:ℚ) < a + 1 := by positivity
    have : 1 / ((b:ℚ) + 1) < 1 / ((a:ℚ) + 1) := one_div_lt_one_div_of_lt ha (by linarith)
    linarith
  have hpwo : (Set.range f).IsPWO := by
    rw [← Set.image_univ]
    exact (Set.isPWO_of_wellQuasiOrderedLE _).image_of_monotone hf.monotone
  let r : HahnSeries ℚ ℤ := ⟨fun q => if q ∈ Set.range f then 1 else 0, by
    refine hpwo.mono ?_
    intro q hq
    by_contra hn
    simp at hq
    exact hn hq⟩
  obtain ⟨p, hp, hpy⟩ := h ℚ ℤ r 1
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf.injective
  obtain ⟨y, hy, hyp⟩ := (hinf.sdiff hp).nonempty
  have hmem : y ∈ (r - p).support := by
    have h0 : p.coeff y = 0 := by simpa using hyp
    have h1 : r.coeff y = 1 := by simp [r, hy]
    simp [h0, h1]
  have h1 := hpy y hmem
  obtain ⟨n, rfl⟩ := hy
  simp only [f] at h1
  have : (0:ℚ) < 1 / ((n:ℚ)+1) := by positivity
  linarith
