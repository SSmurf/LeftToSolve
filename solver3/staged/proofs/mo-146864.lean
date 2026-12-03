import OMAStatements.S_mo_146864
import Mathlib

open OMA.S_mo_146864 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  intro X A _ d hps hsep hcomp f hcont hcontr
  have hself : ∀ α x, d α x x = 0 := fun α => (hps α).1
  have hsymm : ∀ α x y, d α x y = d α y x := fun α => (hps α).2.1
  have htri : ∀ α x y z, d α x z ≤ d α x y + d α y z := fun α => (hps α).2.2
  have hnn : ∀ α x y, 0 ≤ d α x y := by
    intro α x y
    have h1 := htri α x y x
    rw [hself, ← hsymm α x y] at h1
    linarith
  have huniq : ∀ x y, f x = x → f y = y → x = y := by
    intro x y hx hy
    by_contra hne
    obtain ⟨α, hα⟩ := hsep x y hne
    obtain ⟨γ, c, hc, h⟩ := hcontr α
    have h1 := h x y
    rw [hx, hy] at h1
    have h2 : c * d α x y ≤ 0 := by linarith
    have h3 : d α x y ≤ 0 := by
      by_contra h4
      rw [not_le] at h4
      have := mul_pos hc h4
      linarith
    exact hα (le_antisymm h3 (hnn α x y))
  obtain ⟨x0⟩ := ‹Nonempty X›
  set u : ℕ → X := fun n => f^[n] x0 with hu
  have hus : ∀ n, u (n + 1) = f (u n) := fun n => Function.iterate_succ_apply' f n x0
  have hcauchy : FamCauchySeq d u := by
    intro α ε hε
    obtain ⟨γ, c, hc, h⟩ := hcontr α
    set D : ℕ → ℝ := fun k => d γ (u k) (u (k + 1)) with hD
    have hstep : ∀ k, c * d α (u k) (u (k + 1)) ≤ D k - D (k + 1) := by
      intro k
      have := h (u k) (u (k + 1))
      rw [← hus, ← hus] at this
      simp only [hD]
      linarith
    have hanti : Antitone D := by
      refine antitone_nat_of_succ_le fun k => ?_
      have := hstep k
      have := mul_nonneg hc.le (hnn α (u k) (u (k + 1)))
      linarith
    have hkey : ∀ m n, m ≤ n → c * d α (u m) (u n) ≤ D m - D n := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => rw [hself, mul_zero, sub_self]
      | succ n hmn ih =>
        have h1 := htri α (u m) (u n) (u (n + 1))
        have h2 := hstep n
        have h3 := mul_le_mul_of_nonneg_left h1 hc.le
        rw [mul_add] at h3
        linarith
    have hbdd : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn γ _ _⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    have hL : ∀ n, (⨅ i, D i) ≤ D n := fun n => ciInf_le hbdd n
    have hev : ∀ᶠ n in atTop, D n < (⨅ i, D i) + c * ε :=
      hlim.eventually (gt_mem_nhds (by linarith [mul_pos hc hε]))
    obtain ⟨N, hN⟩ := hev.exists
    have hmain : ∀ m n, N ≤ m → m ≤ n → d α (u m) (u n) < ε := by
      intro m n hNm hmn
      have h1 := hkey m n hmn
      have h2 := hanti hNm
      have h3 := hL n
      have h4 : c * d α (u m) (u n) < c * ε := by linarith
      exact lt_of_mul_lt_mul_left h4 hc.le
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hmn
    · exact hmain m n hm hmn
    · rw [hsymm]
      exact hmain n m hn hmn
  obtain ⟨x, hx⟩ := hcomp u hcauchy
  have hfx : f x = x := by
    by_contra hne
    obtain ⟨α, hα⟩ := hsep (f x) x hne
    have hpos : 0 < d α (f x) x := lt_of_le_of_ne (hnn α _ _) (Ne.symm hα)
    obtain ⟨F, δ, hδ, hF⟩ := hcont x α (d α (f x) x / 2) (by linarith)
    choose Nf hNf using fun β => hx β δ hδ
    obtain ⟨N2, hN2⟩ := hx α (d α (f x) x / 2) (by linarith)
    set n := max (F.sup Nf) N2 with hn
    have h1 : d α (f x) (f (u n)) < d α (f x) x / 2 := by
      apply hF
      intro β hβ
      rw [hsymm]
      exact hNf β n (le_trans (Finset.le_sup hβ) (le_max_left _ _))
    have h2 : d α (u (n + 1)) x < d α (f x) x / 2 :=
      hN2 (n + 1) (le_trans (le_max_right _ _) (Nat.le_succ n))
    have h3 := htri α (f x) (u (n + 1)) x
    rw [hus] at h2 h3
    linarith
  exact ⟨x, hfx, fun y hy => huniq y x hy hfx⟩
