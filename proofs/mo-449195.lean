import OMAStatements.S_mo_449195
import Mathlib

namespace OMA.S_mo_449195.Proof

open OMA.S_mo_449195

variable {E : Type} [DecidableEq E] (bar : E → E) {n : ℕ}

lemma sig_p (p q : Fin n) (x : Fin n → E) :
    sigma bar p q x p = (tau bar (x p) (x q)).1 := by
  simp [sigma]

lemma sig_q (p q : Fin n) (h : q ≠ p) (x : Fin n → E) :
    sigma bar p q x q = (tau bar (x p) (x q)).2 := by
  simp [sigma, h]

lemma sig_o (p q j : Fin n) (h1 : j ≠ p) (h2 : j ≠ q) (x : Fin n → E) :
    sigma bar p q x j = x j := by
  simp [sigma, h1, h2]

lemma braid (hb : ∀ a, bar (bar a) = a) (a b c : E) :
    (tau bar (tau bar a b).1 (tau bar (tau bar a b).2 c).1).1
        = (tau bar a (tau bar b c).1).1 ∧
    (tau bar (tau bar a b).1 (tau bar (tau bar a b).2 c).1).2
        = (tau bar (tau bar a (tau bar b c).1).2 (tau bar b c).2).1 ∧
    (tau bar (tau bar a b).2 c).2
        = (tau bar (tau bar a (tau bar b c).1).2 (tau bar b c).2).2 := by
  have hinj : ∀ x y, bar x = bar y → x = y := fun x y h => by rw [← hb x, ← hb y, h]
  have hsw : ∀ x y, x = bar y → y = bar x := fun x y h => by rw [h, hb]
  by_cases h1 : a = b <;> by_cases h2 : b = bar a <;> by_cases h3 : b = c <;>
    by_cases h4 : c = bar b <;> by_cases h5 : a = c <;> by_cases h6 : c = bar a <;>
    simp only [tau] <;> grind

end OMA.S_mo_449195.Proof

open OMA.S_mo_449195 OMA.S_mo_449195.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_449195.main := by
  intro E _ bar hbar n
  have hb : ∀ a, bar (bar a) = a := hbar
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq x
    have hpq' : p ≠ q := by intro h; rw [h] at hpq; omega
    funext j
    simp only [sigma, tau]
    grind
  · intro p q r hpq hqr x
    have hpq' : p ≠ q := by intro h; rw [h] at hpq; omega
    have hqr' : q ≠ r := by intro h; rw [h] at hqr; omega
    have hpr' : p ≠ r := by intro h; rw [h] at hpq; omega
    have hqp' := hpq'.symm
    have hrq' := hqr'.symm
    have hrp' := hpr'.symm
    obtain ⟨b1, b2, b3⟩ := braid bar hb (x p) (x q) (x r)
    funext j
    by_cases hjp : j = p
    · rw [hjp]
      simp only [sig_p, sig_q bar _ _ hqp', sig_o bar _ _ _ hpq' hpr',
        sig_o bar _ _ _ hrp' hrq']
      exact b1
    · by_cases hjq : j = q
      · rw [hjq]
        simp only [sig_p, sig_q bar _ _ hqp', sig_q bar _ _ hrq', sig_o bar _ _ _ hpq' hpr',
          sig_o bar _ _ _ hrp' hrq']
        exact b2
      · by_cases hjr : j = r
        · rw [hjr]
          simp only [sig_p, sig_q bar _ _ hqp', sig_q bar _ _ hrq', sig_o bar _ _ _ hpq' hpr',
            sig_o bar _ _ _ hrp' hrq']
          exact b3
        · simp only [sig_o bar _ _ _ hjp hjq, sig_o bar _ _ _ hjq hjr]
  · intro p q r s hpq hrs hqr x
    have h1 : p ≠ q := by intro h; rw [h] at hpq; omega
    have h2 : r ≠ s := by intro h; rw [h] at hrs; omega
    have h3 : p ≠ r := by intro h; rw [h] at hpq; omega
    have h4 : p ≠ s := by intro h; rw [h] at hpq; omega
    have h5 : q ≠ r := by intro h; rw [h] at hqr; omega
    have h6 : q ≠ s := by intro h; rw [h] at hqr; omega
    funext j
    by_cases hjp : j = p
    · rw [hjp]
      simp only [sig_p, sig_o bar _ _ _ h3 h4, sig_o bar _ _ _ h5 h6]
    · by_cases hjq : j = q
      · rw [hjq]
        simp only [sig_q bar _ _ h1.symm, sig_o bar _ _ _ h3 h4, sig_o bar _ _ _ h5 h6]
      · by_cases hjr : j = r
        · rw [hjr]
          simp only [sig_p, sig_o bar _ _ _ h3.symm h5.symm, sig_o bar _ _ _ h4.symm h6.symm]
        · by_cases hjs : j = s
          · rw [hjs]
            simp only [sig_q bar _ _ h2.symm, sig_o bar _ _ _ h3.symm h5.symm,
              sig_o bar _ _ _ h4.symm h6.symm]
          · simp only [sig_o bar _ _ _ hjp hjq, sig_o bar _ _ _ hjr hjs]
