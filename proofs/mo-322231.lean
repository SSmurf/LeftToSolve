import OMAStatements.S_mo_322231
import Mathlib

namespace OMA.Aux322231
open OMA.S_mo_322231

theorem sq_mod5 (x : ℤ) :
    (x % 5 = 0 ∧ x ^ 2 % 5 = 0) ∨ (x % 5 ≠ 0 ∧ (x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4)) := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem bound (x : ℤ) : -(x ^ 2) ≤ x ∧ x ≤ x ^ 2 := by
  have h1 := Int.le_self_sq x
  have h2 := Int.le_self_sq (-x)
  rw [neg_sq] at h2
  constructor <;> linarith

theorem fin2 (n : ℕ) : (R2 n).Finite := by
  refine Set.Finite.subset ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)) ?_
  rintro ⟨x, y⟩ h
  have e : x ^ 2 + y ^ 2 = (n : ℤ) := h
  have hx := bound x
  have hy := bound y
  have := sq_nonneg x
  have := sq_nonneg y
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem fin25 (n : ℕ) : (R25 n).Finite := by
  refine Set.Finite.subset ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)) ?_
  rintro ⟨x, y⟩ h
  have e : x ^ 2 + 25 * y ^ 2 = (n : ℤ) := h
  have hx := bound x
  have hy := bound y
  have := sq_nonneg x
  have := sq_nonneg y
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

def A (n : ℕ) : Set (ℤ × ℤ) := {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.2}
def B (n : ℕ) : Set (ℤ × ℤ) := {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.1}
def f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
def g : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.1, p.2)

theorem hf : Function.Injective f := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : (a, 5 * b) = (c, 5 * d) := h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  have : b = d := by omega
  rw [h1, this]

theorem hg : Function.Injective g := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : (5 * a, b) = (5 * c, d) := h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  have : a = c := by omega
  rw [this, h2]

theorem hA (n : ℕ) : A n = f '' R25 n := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨e, k, hk⟩
    have e' : x ^ 2 + y ^ 2 = (n : ℤ) := e
    have hk' : y = 5 * k := hk
    refine ⟨(x, k), ?_, ?_⟩
    · show x ^ 2 + 25 * k ^ 2 = (n : ℤ)
      rw [← e', hk']; ring
    · show (x, 5 * k) = (x, y)
      rw [hk']
  · rintro ⟨⟨a, b⟩, e, h⟩
    have e' : a ^ 2 + 25 * b ^ 2 = (n : ℤ) := e
    have h' : (a, 5 * b) = (x, y) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    refine ⟨?_, ⟨b, rfl⟩⟩
    show a ^ 2 + (5 * b) ^ 2 = (n : ℤ)
    rw [← e']; ring

theorem hB (n : ℕ) : B n = Prod.swap '' A n := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨e, hd⟩
    have e' : x ^ 2 + y ^ 2 = (n : ℤ) := e
    refine ⟨(y, x), ⟨?_, hd⟩, rfl⟩
    show y ^ 2 + x ^ 2 = (n : ℤ)
    rw [← e']; ring
  · rintro ⟨⟨a, b⟩, ⟨e, hd⟩, h⟩
    have e' : a ^ 2 + b ^ 2 = (n : ℤ) := e
    have h' : (b, a) = (x, y) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    refine ⟨?_, hd⟩
    show b ^ 2 + a ^ 2 = (n : ℤ)
    rw [← e']; ring

theorem partA (n : ℕ) (hn : n % 5 = 1 ∨ n % 5 = 4) : 2 * (R25 n).ncard = (R2 n).ncard := by
  have hU : R2 n = A n ∪ B n := by
    ext ⟨x, y⟩
    constructor
    · intro e
      have e' : x ^ 2 + y ^ 2 = (n : ℤ) := e
      have hx := sq_mod5 x
      have hy := sq_mod5 y
      have hxy : (5 : ℤ) ∣ y ∨ (5 : ℤ) ∣ x := by omega
      rcases hxy with h | h
      · exact Or.inl ⟨e, h⟩
      · exact Or.inr ⟨e, h⟩
    · rintro (⟨e, _⟩ | ⟨e, _⟩) <;> exact e
  have hdisj : Disjoint (A n) (B n) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨e, h1⟩ ⟨_, h2⟩
    have e' : x ^ 2 + y ^ 2 = (n : ℤ) := e
    have h1' : (5 : ℤ) ∣ y := h1
    have h2' : (5 : ℤ) ∣ x := h2
    have hx := sq_mod5 x
    have hy := sq_mod5 y
    omega
  have fA : (A n).Finite := (fin2 n).subset (fun p hp => hp.1)
  have fB : (B n).Finite := (fin2 n).subset (fun p hp => hp.1)
  have cA : (A n).ncard = (R25 n).ncard := by rw [hA, Set.ncard_image_of_injective _ hf]
  have cB : (B n).ncard = (A n).ncard := by
    rw [hB, Set.ncard_image_of_injective _ Prod.swap_injective]
  rw [hU, Set.ncard_union_eq hdisj fA fB, cB, cA]
  ring

theorem partB (n : ℕ) (hn : n % 5 = 2 ∨ n % 5 = 3) : R25 n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ e
  have e' : x ^ 2 + 25 * y ^ 2 = (n : ℤ) := e
  have hx := sq_mod5 x
  omega

theorem partC (n : ℕ) (h5 : 5 ∣ n) (h25 : ¬ 25 ∣ n) : R25 n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ e
  have e' : x ^ 2 + 25 * y ^ 2 = (n : ℤ) := e
  have hx := sq_mod5 x
  have h : (5 : ℤ) ∣ x := by omega
  obtain ⟨k, rfl⟩ := h
  have e2 : (n : ℤ) = 25 * (k ^ 2 + y ^ 2) := by rw [← e']; ring
  omega

theorem partD (n : ℕ) (h : 25 ∣ n) : (R25 n).ncard = (R2 (n / 25)).ncard := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_div_cancel_left m (by norm_num)]
  have hI : R25 (25 * m) = g '' R2 m := by
    ext ⟨x, y⟩
    constructor
    · intro e
      have e' : x ^ 2 + 25 * y ^ 2 = ((25 * m : ℕ) : ℤ) := e
      push_cast at e'
      have hx := sq_mod5 x
      have h5 : (5 : ℤ) ∣ x := by omega
      obtain ⟨k, rfl⟩ := h5
      refine ⟨(k, y), ?_, rfl⟩
      show k ^ 2 + y ^ 2 = (m : ℤ)
      linarith
    · rintro ⟨⟨a, b⟩, e, h⟩
      have e' : a ^ 2 + b ^ 2 = (m : ℤ) := e
      have h' : (5 * a, b) = (x, y) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      show (5 * a) ^ 2 + 25 * b ^ 2 = ((25 * m : ℕ) : ℤ)
      push_cast
      rw [← e']; ring
  rw [hI, Set.ncard_image_of_injective _ hg]

end OMA.Aux322231

open OMA.Aux322231 in
theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  exact ⟨fin25 n, fin2 n, partA n, partB n, partC n, partD n⟩
