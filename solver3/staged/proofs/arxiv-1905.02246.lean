import OMAStatements.S_arxiv_1905_02246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := by
  intro D L _ _ ι hcent σ ⟨x0, hx0⟩ hσ
  have key : ∀ x : L, σ x ≠ x → ∀ d : D, Commute d (ι x) := by
    intro x hx d
    have hxne : x ≠ 0 := by rintro rfl; exact hx (map_zero σ)
    have h1ne : 1 + x ≠ 0 := by
      intro h
      have : x = -1 := by linear_combination h
      exact hx (by rw [this]; simp)
    have hcz := hσ x hxne
    have hcz' := hσ (1+x) h1ne
    generalize hc : x⁻¹ * σ x = c at hcz
    generalize hc' : (1 + x)⁻¹ * σ (1 + x) = c' at hcz'
    have e1 : σ x = c * x := by rw [← hc]; field_simp
    have e2 : 1 + c * x = c' * (1 + x) := by
      rw [← e1, ← hc', map_add, map_one]; field_simp
    have hne : c' - c ≠ 0 := by
      intro h
      have hcc : c' = c := sub_eq_zero.1 h
      rw [hcc] at e2
      have : c = 1 := by linear_combination -e2
      exact hx (by rw [e1, this, one_mul])
    have e3 : (c' - c) * x = 1 - c' := by linear_combination -e2
    have hz1 : ι (c' - c) ∈ Subring.center D := by rw [map_sub]; exact sub_mem hcz' hcz
    have hz2 : ι (1 - c') ∈ Subring.center D := by
      rw [map_sub, map_one]; exact sub_mem (one_mem _) hcz'
    have e4 : ι (c' - c) * ι x = ι (1 - c') := by rw [← map_mul, e3]
    have hιne : ι (c' - c) ≠ 0 := (map_ne_zero ι).2 hne
    rw [Subring.mem_center_iff] at hz1 hz2
    show d * ι x = ι x * d
    apply mul_left_cancel₀ hιne
    calc ι (c' - c) * (d * ι x) = d * (ι (c' - c) * ι x) := by
          rw [← mul_assoc, ← hz1 d, mul_assoc]
      _ = d * ι (1 - c') := by rw [e4]
      _ = ι (1 - c') * d := hz2 d
      _ = ι (c' - c) * (ι x * d) := by rw [← e4, mul_assoc]
  have all : ∀ x : L, ∀ d : D, Commute d (ι x) := by
    intro x d
    by_cases hx : σ x = x
    · have h2 : σ (x + x0) ≠ x + x0 := by
        rw [map_add, hx]; intro h; exact hx0 (add_left_cancel h)
      have h3 := key (x + x0) h2 d
      have h4 := key x0 hx0 d
      rw [map_add] at h3
      simpa using h3.sub_right h4
    · exact key x hx d
  intro a b
  obtain ⟨a', rfl⟩ := hcent a (fun x => all x a)
  exact (all a' b).eq.symm
