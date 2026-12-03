import OMAStatements.S_mse_903936

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V prec dur dl v lo hi hlo hhi hb delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    obtain ⟨h1, h2⟩ := hb s hs
    constructor <;> linarith
  · rintro ⟨hd0, hd1⟩
    by_cases heq : hi v - lo v = 0
    · refine ⟨lo, hlo, by linarith⟩
    · have hpos : 0 < hi v - lo v := lt_of_le_of_ne (by linarith) (Ne.symm heq)
      set t := delay / (hi v - lo v) with ht
      have ht0 : 0 ≤ t := div_nonneg hd0 hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).2 hd1
      refine ⟨fun w => (1 - t) * lo w + t * hi w, ⟨fun w => ?_, fun a b hab => ?_⟩, ?_⟩
      · obtain ⟨⟨l0, l1⟩, -⟩ := And.intro (hlo.1 w) trivial
        obtain ⟨h0, h1⟩ := hhi.1 w
        constructor <;> nlinarith
      · have hl := hlo.2 a b hab
        have hh := hhi.2 a b hab
        nlinarith
      · show (1 - t) * lo v + t * hi v = lo v + delay
        have : t * (hi v - lo v) = delay := by rw [ht]; field_simp
        linarith
