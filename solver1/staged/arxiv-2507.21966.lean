import OMAStatements.S_arxiv_2507_21966

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21966.main := by
  intro k l V _ _ _ _ _ _ _ _ h2 W
  have hkl : FiniteDimensional k l := FiniteDimensional.of_finrank_pos (by omega)
  have hkV : FiniteDimensional k V := Module.Finite.trans l V
  obtain ⟨α, hα⟩ : ∃ α : l, ∀ a : k, algebraMap k l a ≠ α := by
    by_contra hcon
    simp only [not_exists, not_forall, not_not] at hcon
    have := finrank_le_one (R := k) (1 : l) (fun w => by
      obtain ⟨a, ha⟩ := hcon w
      exact ⟨a, by rw [Algebra.smul_def, mul_one, ha]⟩)
    omega
  have hα0 : α ≠ 0 := by
    intro h
    exact hα 0 (by rw [map_zero, h])
  have hli : LinearIndependent k ![(1 : l), α] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.1 hst).resolve_right one_ne_zero, rfl⟩
    · exfalso
      apply hα (-(s / t))
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      have ht' : algebraMap k l t ≠ 0 := (map_ne_zero (algebraMap k l)).2 ht
      have h1 : algebraMap k l t * α = algebraMap k l t * algebraMap k l (-(s / t)) := by
        rw [← map_mul, show t * (-(s / t)) = -s by field_simp, map_neg]
        linear_combination hst
      exact (mul_left_cancel₀ ht' h1).symm
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [h2])
  have hdec : ∀ x : l, ∃ a b : k, x = algebraMap k l a + algebraMap k l b * α := by
    intro x
    have hx : x ∈ Submodule.span k (Set.range ![(1 : l), α]) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc, Fin.sum_univ_two]
    simp [Algebra.smul_def]
  obtain ⟨a', b', hab⟩ := hdec (α * α)
  have hstab : ∀ S : Submodule k V, (∀ v ∈ S, α • v ∈ S) → ∀ x : l, ∀ v ∈ S, x • v ∈ S := by
    intro S hS x v hv
    obtain ⟨a, b, rfl⟩ := hdec x
    rw [add_smul, mul_smul, algebraMap_smul, algebraMap_smul]
    exact S.add_mem (S.smul_mem a hv) (S.smul_mem b (hS v hv))
  let toL : (S : Submodule k V) → (∀ v ∈ S, α • v ∈ S) → Submodule l V := fun S hS =>
    { carrier := S
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun x v hv => hstab S hS x v hv }
  have hfin : ∀ (S : Submodule k V) (hS : ∀ v ∈ S, α • v ∈ S),
      Module.finrank k (toL S hS) = Module.finrank k S := by
    intro S hS
    exact LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let f : V →ₗ[k] V := (LinearMap.lsmul l V α).restrictScalars k
  have hf : ∀ v, f v = α • v := fun v => rfl
  have hfinj : Function.Injective f := by
    intro v w hvw
    rw [hf, hf] at hvw
    exact smul_right_injective V hα0 hvw
  have hsq : ∀ w : V, α • α • w = a' • w + b' • α • w := by
    intro w
    rw [smul_smul, hab, add_smul, mul_smul, algebraMap_smul, algebraMap_smul]
  have hsup : ∀ v ∈ W ⊔ W.map f, α • v ∈ W ⊔ W.map f := by
    intro v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hz
    refine Submodule.mem_sup.2 ⟨a' • w, W.smul_mem a' hw, α • (y + b' • w),
      Submodule.mem_map.2 ⟨y + b' • w, W.add_mem hy (W.smul_mem b' hw), rfl⟩, ?_⟩
    rw [hf, smul_add, smul_add, hsq, smul_algebra_smul_comm b' α w]
    abel
  have hinf : ∀ v ∈ W ⊓ W.map f, α • v ∈ W ⊓ W.map f := by
    intro v hv
    obtain ⟨hvW, hvm⟩ := Submodule.mem_inf.1 hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hvm
    refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_map.2 ⟨f w, hvW, rfl⟩⟩
    rw [hf, hsq]
    rw [hf] at hvW
    exact W.add_mem (W.smul_mem a' hw) (W.smul_mem b' hvW)
  have hC : OMA.S_arxiv_2507_21966.closure k l W = toL (W ⊔ W.map f) hsup := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.2 fun v hv => ?_
      exact Submodule.mem_sup_left hv
    · intro v hv
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (show v ∈ W ⊔ W.map f from hv)
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hz
      refine Submodule.add_mem _ (Submodule.subset_span hy) ?_
      rw [hf]
      exact Submodule.smul_mem _ α (Submodule.subset_span hw)
  have hI : OMA.S_arxiv_2507_21966.interior k l W = toL (W ⊓ W.map f) hinf := by
    refine le_antisymm ?_ ?_
    · refine sSup_le fun U hU v hv => ?_
      show v ∈ W ⊓ W.map f
      refine Submodule.mem_inf.2 ⟨hU hv, Submodule.mem_map.2 ⟨α⁻¹ • v, hU (U.smul_mem α⁻¹ hv), ?_⟩⟩
      rw [hf, smul_smul, mul_inv_cancel₀ hα0, one_smul]
    · exact le_sSup (show toL (W ⊓ W.map f) hinf ∈
        {U : Submodule l V | (U : Set V) ⊆ (W : Set V)} from fun v hv => (Submodule.mem_inf.1 hv).1)
  rw [hC, hI]
  have e1 := Module.finrank_mul_finrank k l (toL (W ⊔ W.map f) hsup)
  have e2 := Module.finrank_mul_finrank k l (toL (W ⊓ W.map f) hinf)
  rw [h2, hfin (W ⊔ W.map f) hsup] at e1
  rw [h2, hfin (W ⊓ W.map f) hinf] at e2
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq W (W.map f)
  have e4 : Module.finrank k (W.map f) = Module.finrank k W :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hfinj W)).symm
  omega
