import OMAStatements.S_mo_444294

open OMA.S_mo_444294 in
/-- Reflexivity takes `n = 1`; transitivity multiplies the two `N`-factors; antisymmetry gives
equal `N`, then `H ≤ N H' ≤ H'` both ways. -/
theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  exact {
    refl := fun x => ⟨le_rfl, fun h hh => ⟨1, x.N.one_mem, h, hh, (one_mul h).symm⟩⟩
    trans := fun x y z hxy hyz => by
      refine ⟨hyz.1.trans hxy.1, fun h hh => ?_⟩
      obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
      obtain ⟨n', hn', h'', hh'', rfl⟩ := hyz.2 h' hh'
      exact ⟨n * n', x.N.mul_mem hn (hxy.1 hn'), h'', hh'', (mul_assoc _ _ _).symm⟩
    antisymm := fun x y hxy hyx => by
      have hN : x.N = y.N := le_antisymm hyx.1 hxy.1
      have hxyH : x.H ≤ y.H := fun h hh => by
        obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
        exact y.H.mul_mem (y.le (hN ▸ hn)) hh'
      have hyxH : y.H ≤ x.H := fun h hh => by
        obtain ⟨n, hn, h', hh', rfl⟩ := hyx.2 h hh
        exact x.H.mul_mem (x.le (hN.symm ▸ hn)) hh'
      have hH : x.H = y.H := le_antisymm hxyH hyxH
      cases x
      cases y
      simp only at hN hH
      subst hN
      subst hH
      rfl }
