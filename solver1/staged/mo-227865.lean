import OMAStatements.S_mo_227865

namespace P227865

lemma int_coords (n : ℕ) (S : Finset (Fin n → ℚ)) (D : ℕ)
    (hD : ∀ v ∈ S, ∀ i, (v i).den ∣ D) :
    ∀ x ∈ AddSubgroup.closure
        ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ))),
      ∀ i, ∃ m : ℤ, x i * D = m := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    intro i
    obtain ⟨k, hk⟩ := hD v (Finset.mem_coe.1 hv) i
    refine ⟨(v i).num * k, ?_⟩
    have h1 : (v i) * (v i).den = (v i).num := Rat.mul_den_eq_num (v i)
    have h2 : ((v i : ℚ) : ℝ) * ((v i).den : ℝ) = ((v i).num : ℝ) := by exact_mod_cast h1
    show ((v i : ℚ) : ℝ) * (D : ℝ) = (((v i).num * k : ℤ) : ℝ)
    rw [hk]
    push_cast
    rw [← mul_assoc, h2]
  | zero => intro i; exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨m1, h1⟩ := hx i
    obtain ⟨m2, h2⟩ := hy i
    exact ⟨m1 + m2, by rw [Pi.add_apply, add_mul, h1, h2]; push_cast; ring⟩
  | neg x _ hx =>
    intro i
    obtain ⟨m, h⟩ := hx i
    exact ⟨-m, by rw [Pi.neg_apply, neg_mul, h]; push_cast; ring⟩

end P227865

/-- Density is Mathlib's `dense_addSubgroupClosure_pair_iff`. For the second part, all
coordinates of the subgroup lie in `(1 / D) ℤ` for a common denominator `D`, so the ball of
radius `1 / D` about `0` meets it only in `0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_227865.main := by
  refine ⟨fun a b h => dense_addSubgroupClosure_pair_iff.2 h, ?_⟩
  intro n S
  let D : ℕ := ∏ v ∈ S, ∏ i, (v i).den
  have hDpos : 0 < D := Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => (v i).den_pos
  have hD : ∀ v ∈ S, ∀ i, (v i).den ∣ D := fun v hv i =>
    (Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ i, (v i).den) hv)
  have hint := P227865.int_coords n S D hD
  have hDr : (0:ℝ) < D := by exact_mod_cast hDpos
  apply discreteTopology_of_isOpen_singleton_zero
  refine isOpen_induced_iff.2 ⟨Metric.ball 0 (1 / D), Metric.isOpen_ball, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · intro hlt
    apply Subtype.ext
    show x = 0
    funext i
    obtain ⟨m, hm⟩ := hint x hx i
    have hi : ‖x i‖ < 1 / D := (pi_norm_lt_iff (by positivity)).1 hlt i
    rw [Real.norm_eq_abs] at hi
    have hm1 : |(m : ℝ)| < 1 := by
      rw [← hm, abs_mul, abs_of_pos hDr]
      calc |x i| * D < 1 / D * D := by gcongr
        _ = 1 := by field_simp
    have hm2 : |m| < 1 := by exact_mod_cast hm1
    have hm0 : m = 0 := by
      have := abs_lt.1 hm2
      omega
    rw [hm0, Int.cast_zero] at hm
    rcases mul_eq_zero.1 hm with h | h
    · exact h
    · exact absurd h (ne_of_gt hDr)
  · intro h
    have hx0 : x = 0 := congrArg Subtype.val h
    rw [hx0, norm_zero]
    positivity
