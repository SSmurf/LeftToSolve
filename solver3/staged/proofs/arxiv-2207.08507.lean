import OMAStatements.S_arxiv_2207_08507
import Mathlib

namespace OMA.S_arxiv_2207_08507.Proof

theorem iter_formula {F : Type} [Field F] (a b : F) (x0 : F) (hx0 : a * x0 + b = x0) (k : ℕ) (x : F) :
    (fun y => a * y + b)^[k] x - x0 = a ^ k * (x - x0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    linear_combination a * ih + hx0

section
variable {F : Type} [Field F] [DecidableEq F] (a b : F) (S : Finset F)
  (h : S.image (fun x => a * x + b) = S)

def g : S → S := fun x => ⟨a * x + b, by
  have := Finset.mem_image_of_mem (fun x => a * x + b) x.2
  rwa [h] at this⟩

theorem g_iter_val (k : ℕ) (x : S) :
    (((g a b S h)^[k] x : S) : F) = (fun y => a * y + b)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (g a b S h), Function.iterate_succ_apply' (fun y => a * y + b), ← ih]
    rfl

open Classical in
theorem modp (hS : S.card = 17) (p : ℕ) [Fact p.Prime]
    (hp : ∀ x : F, (fun y => a * y + b)^[p] x = x) :
    17 ≡ Nat.card (Function.fixedPoints (g a b S h)) [MOD p] := by
  have hg : (show Function.End S from g a b S h) ^ p ^ 1 = 1 := by
    rw [pow_one]
    funext x
    apply Subtype.ext
    change (((g a b S h)^[p] x : S) : F) = x
    rw [g_iter_val, hp]
  have := Equiv.Perm.card_fixedPoints_modEq hg
  rw [Fintype.card_coe, hS, ← Nat.card_eq_fintype_card] at this
  exact this

end

end OMA.S_arxiv_2207_08507.Proof

open OMA.S_arxiv_2207_08507.Proof in
open Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F _ _ _ hF a b ha hsq hab S hS himg
  by_cases ha1 : a = 1
  · subst ha1
    have hb : b ≠ 0 := by
      rcases hab with h | h
      · exact absurd rfl h
      · exact h
    have h27 : ((Fintype.card F : ℕ) : F) = 0 := Nat.cast_card_eq_zero F
    rw [hF] at h27
    have h3 : (3 : F) = 0 := by
      have : (3 : F) ^ 3 = 0 := by
        rw [← h27]
        norm_num
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hm := modp 1 b S himg hS 3 (by
      intro x
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      linear_combination b * h3)
    have he : IsEmpty (Function.fixedPoints (g 1 b S himg)) := by
      constructor
      rintro ⟨x, hx⟩
      have := congrArg Subtype.val hx
      change (1 : F) * x + b = x at this
      apply hb
      linear_combination this
    rw [Nat.card_of_isEmpty] at hm
    exact absurd hm (by decide)
  · obtain ⟨c, hc⟩ := hsq
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact ha (by rw [hc, mul_zero])
    have h26 := FiniteField.pow_card_sub_one_eq_one c hc0
    rw [hF] at h26
    have ha13 : a ^ 13 = 1 := by
      rw [hc, ← pow_two, ← pow_mul]
      exact h26
    have h1a : (1 : F) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
    have hx0 : a * (b / (1 - a)) + b = b / (1 - a) := by
      field_simp
      ring
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have hm := modp a b S himg hS 13 (by
      intro x
      have := iter_formula a b _ hx0 13 x
      rw [ha13, one_mul] at this
      linear_combination this)
    have hs : Subsingleton (Function.fixedPoints (g a b S himg)) := by
      constructor
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have e1 := congrArg Subtype.val hx
      have e2 := congrArg Subtype.val hy
      change a * (x : F) + b = x at e1
      change a * (y : F) + b = y at e2
      apply Subtype.ext
      apply Subtype.ext
      have : (1 - a) * ((x : F) - y) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h1a
      · exact sub_eq_zero.1 h
    have hle := Finite.card_le_one_iff_subsingleton.2 hs
    unfold Nat.ModEq at hm
    omega
