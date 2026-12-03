import OMAStatements.S_mo_434028

namespace P434028

/-- The base `-1 + i`. -/
def b : GaussianInt := ⟨-1, 1⟩

def f (s : Finset ℕ) : GaussianInt := ∑ n ∈ s, b ^ n

def sE : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

lemma f_map (s : Finset ℕ) : f (s.map sE) = b * f s := by
  unfold f
  rw [Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [sE, pow_succ, mul_comm]

lemma zero_not_mem_map (s : Finset ℕ) : 0 ∉ s.map sE := by
  simp [sE]

lemma f_build (P : Prop) [Decidable P] (s : Finset ℕ) :
    f (if P then insert 0 (s.map sE) else s.map sE) =
      (((if P then 1 else 0 : ℤ)) : GaussianInt) + b * f s := by
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, f, Finset.sum_insert (zero_not_mem_map s), ← f, f_map, pow_zero]
    simp
  · rw [if_neg hP, if_neg hP, f_map]
    simp

lemma split (s : Finset ℕ) :
    s = if 0 ∈ s then insert 0 ((s.preimage Nat.succ Nat.succ_injective.injOn).map sE)
      else (s.preimage Nat.succ Nat.succ_injective.injOn).map sE := by
  ext n
  by_cases h0 : 0 ∈ s
  · rw [if_pos h0]
    rcases n with _ | n
    · simp [h0]
    · simp [sE, Finset.mem_preimage]
  · rw [if_neg h0]
    rcases n with _ | n
    · simp [h0, sE]
    · simp [sE, Finset.mem_preimage]

/-- The last digit: the class modulo `-1 + i`. -/
def dg (z : GaussianInt) : ℤ := (z.re + z.im) % 2

/-- Remove the last digit and divide by `-1 + i`. -/
def step (z : GaussianInt) : GaussianInt :=
  ⟨(z.im - (z.re - dg z)) / 2, -((z.re - dg z) + z.im) / 2⟩

lemma decomp (z : GaussianInt) : z = ((dg z : ℤ) : GaussianInt) + b * step z := by
  ext <;> simp [b, step, dg, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

lemma dg_add (c : ℤ) (hc : c = 0 ∨ c = 1) (w : GaussianInt) :
    dg ((c : GaussianInt) + b * w) = c := by
  simp [dg, b, Zsqrtd.re_mul, Zsqrtd.im_mul]
  omega

lemma step_add (c : ℤ) (hc : c = 0 ∨ c = 1) (w : GaussianInt) :
    step ((c : GaussianInt) + b * w) = w := by
  ext <;> simp [step, dg, b, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

lemma mem_iff : ∀ (n : ℕ) (s : Finset ℕ) (z : GaussianInt), f s = z →
    (n ∈ s ↔ dg (step^[n] z) = 1) := by
  intro n
  induction n with
  | zero =>
    intro s z h
    rw [Function.iterate_zero, id]
    have hs := split s
    rw [hs, f_build] at h
    rw [← h, dg_add _ (by split_ifs <;> simp)]
    split_ifs with h0 <;> simp [h0]
  | succ n ih =>
    intro s z h
    rw [Function.iterate_succ_apply]
    have hs := split s
    rw [hs, f_build] at h
    have h2 : f (s.preimage Nat.succ Nat.succ_injective.injOn) = step z := by
      rw [← h, step_add _ (by split_ifs <;> simp)]
    rw [← ih _ _ h2, Finset.mem_preimage]

lemma exist : ∀ m : ℕ, ∀ z : GaussianInt, z.re ^ 2 + z.im ^ 2 ≤ m → ∃ s, f s = z := by
  intro m
  induction m with
  | zero =>
    intro z hz
    have hz' : z.re ^ 2 + z.im ^ 2 ≤ 0 := by exact_mod_cast hz
    have h1 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have h2 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    refine ⟨∅, ?_⟩
    ext <;> simp [f, h1, h2]
  | succ m ih =>
    intro z hz
    by_cases hle : z.re ^ 2 + z.im ^ 2 ≤ m
    · exact ih z hle
    · by_cases hex : (z.re + 1) ^ 2 + z.im ^ 2 ≤ 2 ∧ dg z = 1
      · obtain ⟨hex1, hex2⟩ := hex
        obtain ⟨x, y⟩ := z
        simp only at hex1
        simp only [dg] at hex2
        have hx1 : -2 ≤ x := by nlinarith [sq_nonneg y]
        have hx2 : x ≤ 0 := by nlinarith [sq_nonneg y]
        have hy1 : -1 ≤ y := by nlinarith [sq_nonneg (x + 1)]
        have hy2 : y ≤ 1 := by nlinarith [sq_nonneg (x + 1)]
        interval_cases x <;> interval_cases y <;> simp at hex2 <;>
          first
          | exact ⟨{0, 1}, by decide⟩
          | exact ⟨{0, 1, 2}, by decide⟩
          | exact ⟨{0, 2, 3, 4}, by decide⟩
          | exact ⟨{0, 1, 2, 3, 4}, by decide⟩
          | exact ⟨{0, 1, 3, 5, 6, 7}, by decide⟩
      · have hdg : dg z = 0 ∨ dg z = 1 := by unfold dg; omega
        have hu : 2 * (step z).re = z.im - (z.re - dg z) := by simp only [step, dg]; omega
        have hv : 2 * (step z).im = -((z.re - dg z) + z.im) := by simp only [step, dg]; omega
        have h4 : 4 * ((step z).re ^ 2 + (step z).im ^ 2) =
            2 * (z.re - dg z) ^ 2 + 2 * z.im ^ 2 := by
          have e : (2 * (step z).re) ^ 2 + (2 * (step z).im) ^ 2 =
              (z.im - (z.re - dg z)) ^ 2 + (-((z.re - dg z) + z.im)) ^ 2 := by rw [hu, hv]
          linear_combination e
        have hlt : (step z).re ^ 2 + (step z).im ^ 2 ≤ m := by
          push_cast at hz
          rcases hdg with hd | hd
          · rw [hd, sub_zero] at h4
            omega
          · rw [hd] at h4
            have e1 : (z.re - 1) ^ 2 = z.re ^ 2 - 2 * z.re + 1 := by ring
            have e2 : (z.re + 1) ^ 2 = z.re ^ 2 + 2 * z.re + 1 := by ring
            rw [e1] at h4
            have hn : ¬ ((z.re + 1) ^ 2 + z.im ^ 2 ≤ 2) := fun h => hex ⟨h, hd⟩
            rw [e2] at hn
            omega
        obtain ⟨s', hs'⟩ := ih (step z) hlt
        refine ⟨if dg z = 1 then insert 0 (s'.map sE) else s'.map sE, ?_⟩
        rw [f_build, hs']
        conv_rhs => rw [decomp z]
        congr 2
        split_ifs with h
        · exact h.symm
        · omega

end P434028

/-- Base `-1 + i` with digits `0, 1`: the last digit of `z` is forced to be its class modulo
`-1 + i` (the parity of `re z + im z`), and removing it and dividing by `-1 + i` gives the
rest; this proves uniqueness, and since the norm drops at each step except at five small
points (expanded by hand), it also proves existence. -/
theorem OMA.solution : type_of% @OMA.S_mo_434028.main := by
  intro z
  obtain ⟨s, hs⟩ := P434028.exist (z.re ^ 2 + z.im ^ 2).toNat z (by omega)
  refine ⟨s, hs, fun t ht => ?_⟩
  ext n
  rw [P434028.mem_iff n t z ht, P434028.mem_iff n s z hs]
