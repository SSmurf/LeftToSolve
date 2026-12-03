import OMAStatements.S_mo_312612

namespace P312612

open OMA.S_mo_312612

/-- Three translates of `{0,1}^2` cover `(ZMod 3)^2`: centers `(0,0)`, `(1,2)`, `(2,1)`. -/
def cen : Fin 3 → Fin 2 → ZMod 3 := ![![0, 0], ![1, 2], ![2, 1]]

/-- Two translates of `{0,1}` cover `ZMod 3`: centers `0` and `2`. -/
def sc : Fin 2 → ZMod 3 := ![0, 2]

def pick (a b : ZMod 3) : Fin 3 :=
  if (a - cen 0 0 = 0 ∨ a - cen 0 0 = 1) ∧ (b - cen 0 1 = 0 ∨ b - cen 0 1 = 1) then 0
  else if (a - cen 1 0 = 0 ∨ a - cen 1 0 = 1) ∧ (b - cen 1 1 = 0 ∨ b - cen 1 1 = 1) then 1
  else 2

def tpick (a : ZMod 3) : Fin 2 := if a - sc 0 = 0 ∨ a - sc 0 = 1 then 0 else 1

lemma pick_spec : ∀ a b : ZMod 3,
    (a - cen (pick a b) 0 = 0 ∨ a - cen (pick a b) 0 = 1) ∧
      (b - cen (pick a b) 1 = 0 ∨ b - cen (pick a b) 1 = 1) := by
  decide

lemma tpick_spec : ∀ a : ZMod 3, a - sc (tpick a) = 0 ∨ a - sc (tpick a) = 1 := by
  decide

/-- The vector with the chosen centers on each pair of coordinates (and on the last one when
`n` is odd). -/
def dec (n : ℕ) (c : (Fin (n / 2) → Fin 3) × (Fin (n % 2) → Fin 2)) : Fin n → ZMod 3 :=
  fun i => if h : i.val < 2 * (n / 2) then
      cen (c.1 ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩
    else sc (c.2 ⟨0, by have := i.isLt; omega⟩)

def enc (n : ℕ) (x : Fin n → ZMod 3) : (Fin (n / 2) → Fin 3) × (Fin (n % 2) → Fin 2) :=
  (fun j => pick (x ⟨2 * j.val, by have := j.isLt; omega⟩)
      (x ⟨2 * j.val + 1, by have := j.isLt; omega⟩),
    fun t => tpick (x ⟨2 * (n / 2), by have := t.isLt; omega⟩))

lemma cover (n : ℕ) (x : Fin n → ZMod 3) (i : Fin n) :
    x i - dec n (enc n x) i = 0 ∨ x i - dec n (enc n x) i = 1 := by
  have hi := i.isLt
  unfold dec
  split_ifs with h
  · simp only [enc]
    obtain ⟨hA, hB⟩ := pick_spec (x ⟨2 * (i.val / 2), by omega⟩) (x ⟨2 * (i.val / 2) + 1, by omega⟩)
    rcases Nat.mod_two_eq_zero_or_one i.val with h2 | h2
    · have e1 : (⟨i.val % 2, by omega⟩ : Fin 2) = 0 := Fin.ext h2
      have e2 : x i = x ⟨2 * (i.val / 2), by omega⟩ := congrArg x (Fin.ext (by simp only; omega))
      rw [e1, e2]
      exact hA
    · have e1 : (⟨i.val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext h2
      have e2 : x i = x ⟨2 * (i.val / 2) + 1, by omega⟩ :=
        congrArg x (Fin.ext (by simp only; omega))
      rw [e1, e2]
      exact hB
  · simp only [enc]
    have e2 : x i = x ⟨2 * (n / 2), by omega⟩ := congrArg x (Fin.ext (by simp only; omega))
    rw [e2]
    exact tpick_spec _

lemma card_le (n : ℕ) : (Finset.univ.image (dec n)).card ≤ 3 ^ (n / 2) * 2 ^ (n % 2) := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ, Fintype.card_prod]

lemma bound (n : ℕ) (hn : n ∈ Finset.Icc 2 20) :
    ((3 ^ (n / 2) * 2 ^ (n % 2) : ℕ) : ℝ) ≤ (n : ℝ) * (3 / 2 : ℝ) ^ n := by
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> norm_num

end P312612

/-- Pair up the coordinates: three translates of `{0,1}^2` cover `(ZMod 3)^2`, and two
translates of `{0,1}` cover `ZMod 3`, so `3^(n/2) 2^(n mod 2)` translates cover `(ZMod 3)^n`;
this is at most `n (3/2)^n` for `2 ≤ n ≤ 20`. -/
theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  refine ⟨Finset.univ.image (P312612.dec n), ?_, ?_⟩
  · intro x
    exact ⟨P312612.dec n (P312612.enc n x), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      P312612.cover n x⟩
  · have hc := P312612.card_le n
    have hb := P312612.bound n hn
    calc ((Finset.univ.image (P312612.dec n)).card : ℝ)
        ≤ ((3 ^ (n / 2) * 2 ^ (n % 2) : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ _ := hb
