import OMAStatements.S_mo_375339

theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  have comp : ∀ s t s' t' : ℝ, OMA.S_mo_375339.tau s t ∘ OMA.S_mo_375339.tau s' t' =
      OMA.S_mo_375339.tau (s * s') (t + s * t') := by
    intro s t s' t'
    funext p
    simp only [Function.comp, OMA.S_mo_375339.tau, Prod.mk.injEq]
    constructor <;> ring
  refine ⟨?_, comp⟩
  intro a b c d e f hdet
  constructor
  · intro h
    have hP : ∀ x : ℝ, c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
      intro x
      have hx : (x, x ^ 2) ∈ OMA.S_mo_375339.P := by simp [OMA.S_mo_375339.P]
      have hmem : OMA.S_mo_375339.aff a b c d e f (x, x ^ 2) ∈ OMA.S_mo_375339.P := by
        rw [← h]; exact Set.mem_image_of_mem _ hx
      simpa [OMA.S_mo_375339.P, OMA.S_mo_375339.aff] using hmem
    have h0 := hP 0
    have h1 := hP 1
    have hm1 := hP (-1)
    have h2 := hP 2
    have hm2 := hP (-2)
    have hb2 : b ^ 2 = 0 := by
      linear_combination (-1 / 24 : ℝ) * h2 + (4 / 24 : ℝ) * h1 - (6 / 24 : ℝ) * h0 +
        (4 / 24 : ℝ) * hm1 - (1 / 24 : ℝ) * hm2
    have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb2
    subst hb
    have hf : f = e ^ 2 := by linear_combination h0
    have hd : d = a ^ 2 := by linear_combination (h1 + hm1) / 2 - h0
    have hc : c = 2 * a * e := by linear_combination (h1 - hm1) / 2
    subst hf hd hc
    have ha : a ≠ 0 := by
      intro ha; apply hdet; rw [ha]; ring
    refine ⟨a, e, ha, ?_⟩
    funext p
    refine Prod.ext ?_ ?_ <;> simp only [OMA.S_mo_375339.aff, OMA.S_mo_375339.tau] <;> ring
  · rintro ⟨s, t, hs, heq⟩
    rw [heq]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, hv, hxy⟩
      simp only [OMA.S_mo_375339.P, Set.mem_setOf_eq] at hv ⊢
      simp only [OMA.S_mo_375339.tau, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      rw [← h1, ← h2, hv]
      ring
    · intro hy
      simp only [OMA.S_mo_375339.P, Set.mem_setOf_eq] at hy
      refine ⟨((x - t) / s, ((x - t) / s) ^ 2), by simp [OMA.S_mo_375339.P], ?_⟩
      simp only [OMA.S_mo_375339.tau, Prod.mk.injEq]
      constructor
      · field_simp
        ring
      · rw [hy]
        field_simp
        ring
