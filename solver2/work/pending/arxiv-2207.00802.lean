import OMAStatements.S_arxiv_2207_00802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_00802.main := by
  intro K _ n S hS hdiv
  classical
  have hiter : ∀ (j : ℕ) (p : Polynomial K), p ∈ S → (Polynomial.divX^[j] p) ∈ S := by
    intro j; induction j with
    | zero => intro p hp; exact hp
    | succ j ih => intro p hp; rw [Function.iterate_succ_apply']; exact hdiv _ (ih p hp)
  have hcoeff : ∀ (j : ℕ) (p : Polynomial K) (k : ℕ),
      (Polynomial.divX^[j] p).coeff k = p.coeff (k + j) := by
    intro j; induction j with
    | zero => intro p k; rfl
    | succ j ih =>
      intro p k
      rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih]; congr 1; omega
  have hzero : Polynomial.degreeLT K 0 ≤ S := by
    intro q hq
    have h0 := (Polynomial.degree_lt_iff_coeff_zero q 0).mp (Polynomial.mem_degreeLT.mp hq)
    have : q = 0 := Polynomial.ext fun k => by simpa using h0 k (Nat.zero_le k)
    rw [this]; exact S.zero_mem
  have key : ∀ m : ℕ, (∃ p ∈ S, p.natDegree = m ∧ p ≠ 0) → Polynomial.degreeLT K (m + 1) ≤ S := by
    rintro m ⟨p, hp, hm, hp0⟩
    have step : ∀ d, d ≤ m → Polynomial.degreeLT K d ≤ S → Polynomial.degreeLT K (d + 1) ≤ S := by
      intro d hd ih q hq
      have hgS : Polynomial.divX^[m - d] p ∈ S := hiter _ p hp
      have hgd : (Polynomial.divX^[m - d] p).coeff d = p.leadingCoeff := by
        rw [hcoeff, Polynomial.leadingCoeff, hm]; congr 1; omega
      have hgk : ∀ k, d < k → (Polynomial.divX^[m - d] p).coeff k = 0 := by
        intro k hk; rw [hcoeff]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hq' := (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).mp (Polynomial.mem_degreeLT.mp hq)
      have hr : q - (q.coeff d / p.leadingCoeff) • Polynomial.divX^[m - d] p ∈ Polynomial.degreeLT K d := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases hk.eq_or_lt with rfl | hk'
        · rw [hgd]; field_simp; ring
        · rw [hq' k (by omega), hgk k hk']; ring
      have := S.add_mem (ih hr) (S.smul_mem (q.coeff d / p.leadingCoeff) hgS)
      simpa using this
    have all : ∀ d, d ≤ m + 1 → Polynomial.degreeLT K d ≤ S := by
      intro d; induction d with
      | zero => intro _; exact hzero
      | succ d ih => intro hd; exact step d (by omega) (ih (by omega))
    exact all (m + 1) le_rfl
  have inj : ∀ a b : ℕ, a < b → Polynomial.degreeLT K a ≠ Polynomial.degreeLT K b := by
    intro a b hab he
    have h1 : (Polynomial.X ^ a : Polynomial K) ∈ Polynomial.degreeLT K b := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast hab
    rw [← he, Polynomial.mem_degreeLT, Polynomial.degree_X_pow] at h1
    exact lt_irrefl _ h1
  have hex : ∃ ℓ, S ≤ Polynomial.degreeLT K ℓ := ⟨n, hS⟩
  have hl := Nat.find_spec hex
  have hln : Nat.find hex ≤ n := Nat.find_min' hex hS
  have hge : Polynomial.degreeLT K (Nat.find hex) ≤ S := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; exact hzero
    · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hnot : ¬ S ≤ Polynomial.degreeLT K m := Nat.find_min hex (by omega)
      obtain ⟨p, hpS, hpm⟩ := Set.not_subset.mp hnot
      have hp1 := hl hpS
      rw [hm] at hp1
      rw [SetLike.mem_coe, Polynomial.mem_degreeLT, not_lt] at hpm
      rw [Polynomial.mem_degreeLT] at hp1
      have hp0 : p ≠ 0 := by
        rintro rfl; simp at hpm
      have hnd : p.natDegree = m := by
        rw [Polynomial.degree_eq_natDegree hp0] at hpm hp1
        have a : m ≤ p.natDegree := by exact_mod_cast hpm
        have b : p.natDegree < m + 1 := by exact_mod_cast hp1
        omega
      rw [hm]; exact key m ⟨p, hpS, hnd, hp0⟩
  refine ⟨Nat.find hex, ⟨hln, le_antisymm hl hge⟩, ?_⟩
  rintro ℓ' ⟨_, hS'⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact inj _ _ h (hS'.symm.trans (le_antisymm hl hge))
  · exact inj _ _ h ((le_antisymm hl hge).symm.trans hS')
