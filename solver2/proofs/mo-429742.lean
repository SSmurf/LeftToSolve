import OMAStatements.S_mo_429742
import Mathlib

namespace OMA.Aux429742
open OMA.S_mo_429742

variable {X : Type} [CommGroup X]

lemma rep_eval (n : ℕ) (a : Fin (n+1) → X) (x : X) :
    a 0 * (List.ofFn fun i : Fin n => x * a i.succ).prod
      = a 0 * (∏ i : Fin n, a i.succ) * x ^ n := by
  rw [List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_comm (x ^ n) _, ← mul_assoc]

lemma isRep_iff (f : X → X) (n : ℕ) : IsRep f n ↔ ∃ c : X, ∀ x, f x = c * x ^ n := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a 0 * ∏ i : Fin n, a i.succ, fun x => by rw [ha x, rep_eval]⟩
  · rintro ⟨c, hc⟩
    refine ⟨Fin.cons c (fun _ => 1), fun x => ?_⟩
    rw [rep_eval, hc x]
    simp

end OMA.Aux429742

open OMA.S_mo_429742 OMA.Aux429742 in
theorem OMA.solution : type_of% @OMA.S_mo_429742.main := by
  intro X _ _
  have epos : 0 < Monoid.exponent X := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have part1 : ∀ f : X → X, IsPoly f → deg f ≤ Monoid.exponent X := by
    rintro f ⟨n, hn1, hrep⟩
    obtain ⟨c, hc⟩ := (isRep_iff f n).mp hrep
    obtain ⟨q, hq⟩ : ∃ q, q = (n - 1) / Monoid.exponent X := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (n - 1) % Monoid.exponent X := ⟨_, rfl⟩
    have hdm := Nat.div_add_mod (n - 1) (Monoid.exponent X)
    rw [← hq, ← hr] at hdm
    have hrlt : r < Monoid.exponent X := by rw [hr]; exact Nat.mod_lt _ epos
    have hn : n = Monoid.exponent X * q + (r + 1) := by omega
    have hmem : (r + 1) ∈ {n | 1 ≤ n ∧ IsRep f n} := by
      refine ⟨by omega, (isRep_iff f (r+1)).mpr ⟨c, fun x => ?_⟩⟩
      rw [hc x, hn, pow_add, pow_mul, Monoid.pow_exponent_eq_one, one_pow, one_mul]
    show sInf {n | 1 ≤ n ∧ IsRep f n} ≤ Monoid.exponent X
    exact (Nat.sInf_le hmem).trans (by omega)
  have hone : Monoid.exponent X ∈ {n | 1 ≤ n ∧ IsRep (fun _ : X => (1 : X)) n} :=
    ⟨epos, (isRep_iff _ _).mpr ⟨1, fun x => by rw [Monoid.pow_exponent_eq_one, mul_one]⟩⟩
  refine ⟨part1, le_antisymm ?_ ?_⟩
  · exact part1 _ ⟨Monoid.exponent X, hone.1, hone.2⟩
  · show Monoid.exponent X ≤ sInf {n | 1 ≤ n ∧ IsRep (fun _ : X => (1 : X)) n}
    apply le_csInf ⟨_, hone⟩
    rintro b ⟨hb1, hrep⟩
    obtain ⟨c, hc⟩ := (isRep_iff _ b).mp hrep
    have hc1 : c = 1 := by
      have := hc 1
      simpa using this.symm
    have hall : ∀ g : X, g ^ b = 1 := by
      intro g
      have := hc g
      rw [hc1, one_mul] at this
      exact this.symm
    exact Nat.le_of_dvd (by omega) (Monoid.exponent_dvd_of_forall_pow_eq_one hall)
