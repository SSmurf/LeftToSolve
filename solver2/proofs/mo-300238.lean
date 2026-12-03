import OMAStatements.S_mo_300238
import Mathlib

namespace OMA.Aux300238

open OMA.S_mo_300238

abbrev M1 := Matrix (Fin 1) (Fin 1) (ZMod 6)

lemma e_mul (A B : M1) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

lemma e_pow (A : M1) (k : ℕ) : (A ^ k) 0 0 = (A 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, e_mul, ih]

lemma pow3 : ∀ a : ZMod 6, a ^ 3 = a := by decide

lemma pow_cases (a : ZMod 6) (k : ℕ) : a ^ k = 1 ∨ a ^ k = a ∨ a ^ k = a ^ 2 := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h | h
    · right; left; rw [h, one_mul]
    · right; right; rw [h, sq]
    · right; left; rw [h, ← pow_succ, pow3]

def P (a v : ZMod 6) : Prop :=
  v = 1 ∨ v = a ∨ v = a ^ 2 ∨ ∃ b, a * b = 1 ∧ (v = b ∨ v = b ^ 2)

instance (a v : ZMod 6) : Decidable (P a v) := by
  unfold P
  infer_instance

lemma P_of (s v : M1) (h : IsIntegerPower s v) : P (s 0 0) (v 0 0) := by
  rcases h with ⟨k, rfl⟩ | ⟨b, hsb, -, k, rfl⟩
  · rw [e_pow]
    rcases pow_cases (s 0 0) k with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
  · rw [e_pow]
    have hab : s 0 0 * b 0 0 = 1 := by
      rw [← e_mul, hsb]
      simp
    rcases pow_cases (b 0 0) k with h | h | h
    · left; exact h
    · right; right; right; exact ⟨b 0 0, hab, Or.inl h⟩
    · right; right; right; exact ⟨b 0 0, hab, Or.inr h⟩

def P3 (s u : ZMod 6) : Prop := ∃ s1 s2 s3 : ZMod 6, P s s1 ∧ P s s2 ∧ P s s3 ∧ u = s1 * s2 * s3

instance (s u : ZMod 6) : Decidable (P3 s u) := by
  unfold P3
  infer_instance

def P2 (t w : ZMod 6) : Prop := ∃ t1 t2 : ZMod 6, P t t1 ∧ P t t2 ∧ w = t1 * t2

instance (t w : ZMod 6) : Decidable (P2 t w) := by
  unfold P2
  infer_instance

lemma key : ∀ s t : ZMod 6, ∃ x : ZMod 6, ∀ u w : ZMod 6, P3 s u → P2 t w → x ≠ u * w := by
  decide +kernel

end OMA.Aux300238

open OMA.Aux300238 OMA.S_mo_300238 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro h
  have h' : ∃ s t : M1, ∀ x, HasRepresentation s t x :=
    h 2 3 1 Nat.prime_two Nat.prime_three one_pos
  obtain ⟨s, t, hst⟩ := h'
  obtain ⟨x, hx⟩ := key (s 0 0) (t 0 0)
  obtain ⟨s1, t1, s2, t2, s3, h1, h2, h3, h4, h5, he⟩ := hst (fun _ _ => x)
  apply hx (s1 0 0 * s2 0 0 * s3 0 0) (t1 0 0 * t2 0 0)
    ⟨_, _, _, P_of s s1 h1, P_of s s2 h3, P_of s s3 h5, rfl⟩ ⟨_, _, P_of t t1 h2, P_of t t2 h4, rfl⟩
  have h0 := congrFun (congrFun he 0) 0
  rw [e_mul, e_mul, e_mul, e_mul] at h0
  rw [show x = s1 0 0 * t1 0 0 * s2 0 0 * t2 0 0 * s3 0 0 from h0]
  ring
