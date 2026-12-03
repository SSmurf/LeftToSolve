import OMAStatements.S_mo_351457
import Mathlib

namespace OMA.Aux351457
open OMA.S_mo_351457

def sAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sAux n k + n % (k + 1)

lemma sum_eq (n m : ℕ) : ∑ k ∈ Finset.Icc 1 m, n % k = sAux n m := by
  induction m with
  | zero => simp [sAux]
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, sAux]

lemma S_eq (n : ℕ) : S n = sAux n n := sum_eq n n

def noDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => noDiv p k && (decide (k < 2) || decide (p < k * k) || p % k != 0)

lemma noDiv_spec (p k : ℕ) :
    noDiv p k = true ↔ ∀ m < k, 2 ≤ m → m * m ≤ p → ¬ m ∣ p := by
  induction k with
  | zero => simp [noDiv]
  | succ k ih =>
    rw [noDiv, Bool.and_eq_true, ih]
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩ m hm h2m hmm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
      · exact h1 m h h2m hmm
      · subst h
        rcases h2 with (h | h) | h
        · omega
        · omega
        · intro hd
          exact h (Nat.mod_eq_zero_of_dvd hd)
    · intro h
      refine ⟨fun m hm => h m (by omega), ?_⟩
      by_cases h2 : k < 2
      · exact Or.inl (Or.inl h2)
      · by_cases h3 : p < k * k
        · exact Or.inl (Or.inr h3)
        · right
          intro hmod
          exact h k (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

def isP (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p 47

lemma isP_iff (p : ℕ) (hp : p ≤ 2161) : isP p = true ↔ p.Prime := by
  unfold isP
  rw [Bool.and_eq_true, decide_eq_true_eq, noDiv_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m h2m hm => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hm
    have hm47 : m < 47 := by
      by_contra hc
      push Not at hc
      have : 47 * 47 ≤ m * m := Nat.mul_le_mul hc hc
      omega
    exact h m hm47 h2m hmm
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m _ h2m hmm => h m h2m (Nat.le_sqrt.mpr hmm)⟩

def chk (p : ℕ) : Bool :=
  (isP p && decide (1 < Nat.gcd p (sAux p p))) == (p == 2 || p == 11 || p == 17 || p == 2161)

def allChk (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chk (a + k) && allChk a k

lemma allChk_spec (a k : ℕ) (h : allChk a k = true) :
    ∀ p, a ≤ p → p < a + k → chk p = true := by
  induction k with
  | zero => intro p h1 h2; omega
  | succ k ih =>
    rw [allChk, Bool.and_eq_true] at h
    intro p h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show p < (a + k) + 1 from h2) with h3 | h3
    · exact ih h.2 p h1 h3
    · rw [h3]; exact h.1

theorem c1 : allChk 0 1000 = true := by decide +kernel
theorem c2 : allChk 1000 500 = true := by decide +kernel
theorem c3 : allChk 1500 350 = true := by decide +kernel
theorem c4 : allChk 1850 312 = true := by decide +kernel

lemma chk_all (p : ℕ) (hp : p ≤ 2161) : chk p = true := by
  by_cases h1 : p < 1000
  · exact allChk_spec 0 1000 c1 p (by omega) (by omega)
  · by_cases h2 : p < 1500
    · exact allChk_spec 1000 500 c2 p (by omega) (by omega)
    · by_cases h3 : p < 1850
      · exact allChk_spec 1500 350 c3 p (by omega) (by omega)
      · exact allChk_spec 1850 312 c4 p (by omega) (by omega)

end OMA.Aux351457

open OMA.S_mo_351457 OMA.Aux351457 in
theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  have hc := chk_all p hp
  unfold chk at hc
  have hb : (isP p && decide (1 < Nat.gcd p (sAux p p)))
      = (p == 2 || p == 11 || p == 17 || p == 2161) := beq_iff_eq.mp hc
  rw [S_eq]
  constructor
  · rintro ⟨hprime, hg⟩
    have h1 : (isP p && decide (1 < Nat.gcd p (sAux p p))) = true := by
      rw [Bool.and_eq_true]
      exact ⟨(isP_iff p hp).mpr hprime, decide_eq_true hg⟩
    rw [hb] at h1
    have h2 : ((p = 2 ∨ p = 11) ∨ p = 17) ∨ p = 2161 := by simpa using h1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have h2 : ((p = 2 ∨ p = 11) ∨ p = 17) ∨ p = 2161 := by tauto
    have h1 : (p == 2 || p == 11 || p == 17 || p == 2161) = true := by simpa using h2
    rw [← hb, Bool.and_eq_true] at h1
    exact ⟨(isP_iff p hp).mp h1.1, of_decide_eq_true h1.2⟩
