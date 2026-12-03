import OMAStatements.S_mo_154784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  have hex : ∀ x : L, ∃ α, x ∈ Λ α := by
    intro x
    have : x ∈ ⋃ α, Λ α := by rw [hΛcover]; trivial
    exact Set.mem_iUnion.1 this
  choose a ha using hex
  have key : ∀ α β x, x ∈ Λ α → x ∈ Λ β →
      ∀ s t, S α s x - S β s x = S α t x - S β t x := by
    intro α β x hα hβ
    have hc0 : 0 < Real.pi * ℏ / 2 := by positivity
    have hcont : Continuous (fun t => (S α t x - S β t x) / (Real.pi * ℏ / 2)) :=
      (((hS α x hα).continuous).sub ((hS β x hβ).continuous)).div_const _
    have hint : ∀ t, ∃ n : ℤ, (S α t x - S β t x) / (Real.pi * ℏ / 2) = n := by
      intro t
      obtain ⟨k, hk⟩ := hBS α β t x hα hβ
      refine ⟨m α β t x + 4 * k, ?_⟩
      rw [hk, div_eq_iff hc0.ne']
      push_cast
      ring
    have hconst : ∀ s t, (S α s x - S β s x) / (Real.pi * ℏ / 2)
        ≤ (S α t x - S β t x) / (Real.pi * ℏ / 2) := by
      intro s t
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨n, hn⟩ := hint t
      obtain ⟨n', hn'⟩ := hint s
      have hpre : IsPreconnected
          (Set.range (fun t => (S α t x - S β t x) / (Real.pi * ℏ / 2))) :=
        isPreconnected_range hcont
      have hmem := hpre.ordConnected.out (Set.mem_range_self t) (Set.mem_range_self s)
      rw [hn, hn'] at hlt
      have hnn : n + 1 ≤ n' := by exact_mod_cast hlt
      have hnn' : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hnn
      have h3 : ((n : ℝ) + 1 / 2) ∈
          Set.range (fun t => (S α t x - S β t x) / (Real.pi * ℏ / 2)) := by
        apply hmem
        constructor
        · show (S α t x - S β t x) / (Real.pi * ℏ / 2) ≤ _
          rw [hn]; linarith
        · show _ ≤ (S α s x - S β s x) / (Real.pi * ℏ / 2)
          rw [hn']; linarith
      obtain ⟨u, hu⟩ := h3
      obtain ⟨n'', hn''⟩ := hint u
      have hu' : (n'' : ℝ) = n + 1 / 2 := by rw [← hn'']; exact hu
      have h4 : (2 * n'' : ℤ) = 2 * n + 1 := by
        have : (2 * (n'' : ℝ)) = 2 * n + 1 := by linarith
        exact_mod_cast this
      omega
    intro s t
    exact (div_left_inj' hc0.ne').1 (le_antisymm (hconst s t) (hconst t s))
  have part1 : ∀ α t x, x ∈ Λ α →
      HasDerivAt (fun s => S α s x) (deriv (fun s => S (a x) s x) t) t := by
    intro α t x hx
    have h1 : HasDerivAt (fun s => S (a x) s x) (deriv (fun s => S (a x) s x) t) t :=
      ((hS (a x) x (ha x)) t).hasDerivAt
    have h2 : (fun s => S α s x) = fun s => S (a x) s x + (S α t x - S (a x) t x) := by
      funext s
      have := key α (a x) x hx (ha x) s t
      linarith
    rw [h2]
    exact h1.add_const _
  refine ⟨fun t x => deriv (fun s => S (a x) s x) t, part1, ?_⟩
  intro hc
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Λ (a x)) := isOpen_univ.prod (hΛopen _)
  have hmem : (t, x) ∈ (Set.univ : Set ℝ) ×ˢ Λ (a x) := ⟨trivial, ha x⟩
  have h1 := (hc (a x)).continuousAt (hopen.mem_nhds hmem)
  refine h1.congr ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact (part1 (a x) p.1 p.2 hp.2).deriv
