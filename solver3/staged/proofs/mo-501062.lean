import OMAStatements.S_mo_501062
import Mathlib

namespace OMA.S_mo_501062.Proof

universe u

theorem key {S : Type u} [LinearOrder S] (D : Set S) :
    ∃ g : S → ℕ, ∀ t : ℕ → S, StrictMono t → (∀ n, t n ∈ D) → (∀ x ∈ D, ∃ n, x ≤ t n) →
      ∀ M : ℕ, ∃ n, M ≤ g (t n) := by
  classical
  by_cases h : ∃ c : ℕ → S, (∀ n, c n ∈ D) ∧ ∀ x ∈ D, ∃ n, x ≤ c n
  · obtain ⟨c, hc1, hc2⟩ := h
    refine ⟨fun x => if hx : ∃ n, x ≤ c n then Nat.find hx else 0, ?_⟩
    intro t ht htD htc M
    by_contra hcon
    push Not at hcon
    have hM : 0 < M := by
      have := hcon 0
      omega
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image (Finset.range M) c
      ⟨0, Finset.mem_range.2 hM⟩
    have hle : ∀ n, t n ≤ c k₀ := by
      intro n
      have hx : ∃ m, t n ≤ c m := hc2 _ (htD n)
      have h1 : (if hx : ∃ m, t n ≤ c m then Nat.find hx else 0) < M := hcon n
      rw [dif_pos hx] at h1
      exact (Nat.find_spec hx).trans (hk₀ _ (Finset.mem_range.2 h1))
    obtain ⟨n', hn'⟩ := htc (c k₀) (hc1 k₀)
    have h2 : t n' < t (n' + 1) := ht (Nat.lt_succ_self n')
    exact absurd ((hle (n' + 1)).trans hn') (not_le.2 h2)
  · refine ⟨fun _ => 0, ?_⟩
    intro t _ htD htc
    exact absurd ⟨t, htD, htc⟩ h

theorem exists_strictMono_seq {S : Type u} [LinearOrder S] [WellFoundedLT S] (T : Set S)
    (hT : T.Infinite) : ∃ t : ℕ → S, StrictMono t ∧ ∀ n, t n ∈ T := by
  have hf : Function.Injective (fun n => (hT.natEmbedding T n : S)) :=
    fun a b h => (hT.natEmbedding T).injective (Subtype.ext h)
  obtain ⟨g, hg | hg⟩ :=
    exists_increasing_or_nonincreasing_subseq (· < ·) (fun n => (hT.natEmbedding T n : S))
  · exact ⟨fun n => (hT.natEmbedding T (g n) : S), fun a b hab => hg a b hab,
      fun n => (hT.natEmbedding T (g n)).2⟩
  · exfalso
    have hdec : ∀ m n, m < n →
        (hT.natEmbedding T (g n) : S) < (hT.natEmbedding T (g m) : S) := by
      intro m n hmn
      rcases lt_trichotomy (hT.natEmbedding T (g m) : S) (hT.natEmbedding T (g n) : S)
        with h | h | h
      · exact absurd h (hg m n hmn)
      · have := g.injective (hf h)
        omega
      · exact h
    obtain ⟨a, ⟨k, rfl⟩, hmin⟩ := wellFounded_lt.has_min
      (Set.range fun n => (hT.natEmbedding T (g n) : S)) ⟨_, ⟨0, rfl⟩⟩
    exact hmin _ ⟨k + 1, rfl⟩ (hdec k (k + 1) (Nat.lt_succ_self k))

theorem exL' (S : Type u) [LinearOrder S] [WellFoundedLT S] :
    ∃ F : S → S → ℕ, ∀ T : Set S, T.Infinite → ∃ i, ∀ M : ℕ, ∃ s ∈ T, M ≤ F i s := by
  choose G hG using fun D : Set S => key D
  refine ⟨fun i s => G (Set.Iio i) s + G Set.univ s, ?_⟩
  intro T hT
  obtain ⟨t, ht, htT⟩ := exists_strictMono_seq T hT
  by_cases hB : ∃ b, ∀ n, t n < b
  · obtain ⟨γ, hγ, hmin⟩ := wellFounded_lt.has_min {b | ∀ n, t n < b} hB
    refine ⟨γ, fun M => ?_⟩
    have hcof : ∀ x ∈ Set.Iio γ, ∃ n, x ≤ t n := by
      intro x hx
      by_contra hcon
      push Not at hcon
      exact hmin x hcon hx
    obtain ⟨n, hn⟩ := hG (Set.Iio γ) t ht hγ hcof M
    exact ⟨t n, htT n, le_trans hn (Nat.le_add_right _ _)⟩
  · push Not at hB
    refine ⟨t 0, fun M => ?_⟩
    obtain ⟨n, hn⟩ := hG Set.univ t ht (fun _ => Set.mem_univ _) (fun x _ => hB x) M
    exact ⟨t n, htT n, le_trans hn (Nat.le_add_left _ _)⟩

theorem exL (S : Type u) :
    ∃ F : S → S → ℕ, ∀ T : Set S, T.Infinite → ∃ i, ∀ M : ℕ, ∃ s ∈ T, M ≤ F i s := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  exact exL' S

theorem exR (S : Type u) : ∃ E : S × ℕ → S × ℕ → ℕ, (∀ p q, E p q = E q p) ∧
    ∀ A : Set (S × ℕ), A.Infinite → Aᶜ.Nonempty →
      ∃ p, p ∉ A ∧ ∀ M : ℕ, ∃ a ∈ A, M ≤ E p a := by
  obtain ⟨F, hF⟩ := exL S
  refine ⟨fun p q => p.2 + q.2 + F p.1 q.1 + F q.1 p.1, fun p q => ?_, ?_⟩
  · show p.2 + q.2 + F p.1 q.1 + F q.1 p.1 = q.2 + p.2 + F q.1 p.1 + F p.1 q.1
    omega
  intro A hA hAc
  by_cases hb : ∃ N, ∀ a ∈ A, a.2 ≤ N
  · obtain ⟨N, hN⟩ := hb
    have hT : (Prod.fst '' A).Infinite := by
      intro hfin
      apply hA
      refine (hfin.prod (Set.finite_Iic N)).subset ?_
      intro a ha
      exact ⟨Set.mem_image_of_mem _ ha, hN a ha⟩
    obtain ⟨i, hi⟩ := hF _ hT
    refine ⟨(i, N + 1), fun h => ?_, fun M => ?_⟩
    · have := hN _ h
      simp at this
    · obtain ⟨s, ⟨a, ha, rfl⟩, hs⟩ := hi M
      refine ⟨a, ha, ?_⟩
      show M ≤ (N + 1) + a.2 + F i a.1 + F a.1 i
      omega
  · push Not at hb
    obtain ⟨p, hp⟩ := hAc
    refine ⟨p, hp, fun M => ?_⟩
    obtain ⟨a, ha, haM⟩ := hb M
    refine ⟨a, ha, ?_⟩
    show M ≤ p.2 + a.2 + F p.1 a.1 + F a.1 p.1
    omega

theorem semimetric (Y : Type u) (isO : Set Y → Prop)
    (hO : ∀ s, isO s ↔ (s.Nonempty → sᶜ.Finite)) :
    ∃ d : Y → Y → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧
      ∀ U : Set Y, isO U ↔ ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  classical
  rcases finite_or_infinite Y with hfin | hinf
  · refine ⟨fun x y => if x = y then 0 else 1, fun x y => ?_, fun x y => ?_, fun x y => ?_,
      fun U => ?_⟩
    · show (0 : ℝ) ≤ if x = y then 0 else 1
      split_ifs <;> norm_num
    · show (if x = y then (0 : ℝ) else 1) = 0 ↔ x = y
      split_ifs with h <;> simp [h]
    · show (if x = y then (0 : ℝ) else 1) = if y = x then 0 else 1
      by_cases h : x = y
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    · rw [hO]
      constructor
      · intro _ x hx
        refine ⟨1, one_pos, fun y hy => ?_⟩
        have hy' : (if x = y then (0 : ℝ) else 1) < 1 := hy
        by_cases h : x = y
        · exact h ▸ hx
        · rw [if_neg h] at hy'
          exact absurd hy' (lt_irrefl _)
      · intro _ _
        exact Set.toFinite _
  · have hcard : Cardinal.mk (Y × ℕ) = Cardinal.mk Y := by
      rw [Cardinal.mk_prod]
      simp [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk Y)]
    obtain ⟨e⟩ := Cardinal.eq.1 hcard.symm
    obtain ⟨E, hsym, hR⟩ := exR Y
    have hpos : ∀ x y : Y, (0 : ℝ) < 1 / ((E (e x) (e y) : ℝ) + 1) := fun x y => by positivity
    refine ⟨fun x y => if x = y then 0 else 1 / ((E (e x) (e y) : ℝ) + 1),
      fun x y => ?_, fun x y => ?_, fun x y => ?_, fun U => ?_⟩
    · show (0 : ℝ) ≤ if x = y then 0 else 1 / ((E (e x) (e y) : ℝ) + 1)
      split_ifs
      · exact le_rfl
      · exact (hpos x y).le
    · show (if x = y then (0 : ℝ) else 1 / ((E (e x) (e y) : ℝ) + 1)) = 0 ↔ x = y
      constructor
      · intro h
        by_contra hne
        rw [if_neg hne] at h
        exact absurd h (hpos x y).ne'
      · intro h
        rw [if_pos h]
    · show (if x = y then (0 : ℝ) else 1 / ((E (e x) (e y) : ℝ) + 1)) =
        if y = x then 0 else 1 / ((E (e y) (e x) : ℝ) + 1)
      by_cases h : x = y
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), hsym]
    · rw [hO]
      constructor
      · intro hU x hx
        have hfin := hU ⟨x, hx⟩
        obtain ⟨M, hM⟩ := (hfin.image (fun a => E (e x) (e a))).bddAbove
        refine ⟨1 / ((M : ℝ) + 1), by positivity, fun y hy => ?_⟩
        by_contra hyU
        have hne : x ≠ y := fun h => hyU (h ▸ hx)
        have hy' : (if x = y then (0 : ℝ) else 1 / ((E (e x) (e y) : ℝ) + 1)) <
            1 / ((M : ℝ) + 1) := hy
        rw [if_neg hne] at hy'
        have hle : E (e x) (e y) ≤ M := hM (Set.mem_image_of_mem _ hyU)
        have hle' : (E (e x) (e y) : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle
        have := one_div_le_one_div_of_le (by positivity) hle'
        linarith
      · intro h hne
        by_contra hinfU
        have hA : (e '' Uᶜ).Infinite := Set.Infinite.image e.injective.injOn hinfU
        obtain ⟨x, hx⟩ := hne
        have hAc : (e '' Uᶜ)ᶜ.Nonempty := by
          refine ⟨e x, ?_⟩
          rintro ⟨z, hz, hzx⟩
          exact hz (e.injective hzx ▸ hx)
        obtain ⟨p, hp, hpM⟩ := hR _ hA hAc
        have hx' : e.symm p ∈ U := by
          by_contra hcon
          exact hp ⟨e.symm p, hcon, e.apply_symm_apply p⟩
        obtain ⟨ε, hε, hball⟩ := h _ hx'
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
        obtain ⟨a, ⟨y, hy, rfl⟩, hMa⟩ := hpM M
        apply hy
        apply hball
        have hne : e.symm p ≠ y := fun h => hy (h ▸ hx')
        show (if e.symm p = y then (0 : ℝ) else 1 / ((E (e (e.symm p)) (e y) : ℝ) + 1)) < ε
        rw [if_neg hne, e.apply_symm_apply]
        have hle' : (M : ℝ) + 1 ≤ (E p (e y) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hMa
        have := one_div_le_one_div_of_le (by positivity) hle'
        linarith

end OMA.S_mo_501062.Proof

open OMA.S_mo_501062.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_501062.main := by
  intro X
  exact semimetric (CofiniteTopology X) IsOpen (fun s => CofiniteTopology.isOpen_iff)
