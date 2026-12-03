import OMAStatements.S_mo_508621
import Mathlib

namespace OMA.Aux508621

theorem no_rep (p : ℕ) (hp : p < 500) (h : ∀ y < 3, ∀ x < 23, p ≠ x ^ 2 + 65 * y ^ 2) :
    ¬ ∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2 := by
  rintro ⟨x, y, e⟩
  have hy : y < 3 := by nlinarith
  have hx : x < 23 := by nlinarith
  exact h y hy x hx e

theorem L3 : ((∃ x y : ℕ, 3 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 3) ∧ IsSquare (13 : ZMod 3) ∧ ∃ s : ZMod 3, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 3 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 3, (5 : ZMod 3) = r * r := by decide +kernel
    exact this h5

theorem L7 : ((∃ x y : ℕ, 7 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 7) ∧ IsSquare (13 : ZMod 7) ∧ ∃ s : ZMod 7, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 7 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 7, (5 : ZMod 7) = r * r := by decide +kernel
    exact this h5

theorem L11 : ((∃ x y : ℕ, 11 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 11) ∧ IsSquare (13 : ZMod 11) ∧ ∃ s : ZMod 11, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 11 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 11, (13 : ZMod 11) = r * r := by decide +kernel
    exact this h13

theorem L17 : ((∃ x y : ℕ, 17 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 17) ∧ IsSquare (13 : ZMod 17) ∧ ∃ s : ZMod 17, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 17 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 17, (5 : ZMod 17) = r * r := by decide +kernel
    exact this h5

theorem L19 : ((∃ x y : ℕ, 19 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 19) ∧ IsSquare (13 : ZMod 19) ∧ ∃ s : ZMod 19, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 19 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 19, (13 : ZMod 19) = r * r := by decide +kernel
    exact this h13

theorem L23 : ((∃ x y : ℕ, 23 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 23) ∧ IsSquare (13 : ZMod 23) ∧ ∃ s : ZMod 23, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 23 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 23, (5 : ZMod 23) = r * r := by decide +kernel
    exact this h5

theorem L29 : ((∃ x y : ℕ, 29 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 29) ∧ IsSquare (13 : ZMod 29) ∧ ∃ s : ZMod 29, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 29 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 29, s ^ 2 = -1 ∧ ∃ r : ZMod 29, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L31 : ((∃ x y : ℕ, 31 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 31) ∧ IsSquare (13 : ZMod 31) ∧ ∃ s : ZMod 31, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 31 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 31, (13 : ZMod 31) = r * r := by decide +kernel
    exact this h13

theorem L37 : ((∃ x y : ℕ, 37 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 37) ∧ IsSquare (13 : ZMod 37) ∧ ∃ s : ZMod 37, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 37 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 37, (5 : ZMod 37) = r * r := by decide +kernel
    exact this h5

theorem L41 : ((∃ x y : ℕ, 41 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 41) ∧ IsSquare (13 : ZMod 41) ∧ ∃ s : ZMod 41, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 41 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 41, (13 : ZMod 41) = r * r := by decide +kernel
    exact this h13

theorem L43 : ((∃ x y : ℕ, 43 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 43) ∧ IsSquare (13 : ZMod 43) ∧ ∃ s : ZMod 43, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 43 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 43, (5 : ZMod 43) = r * r := by decide +kernel
    exact this h5

theorem L47 : ((∃ x y : ℕ, 47 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 47) ∧ IsSquare (13 : ZMod 47) ∧ ∃ s : ZMod 47, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 47 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 47, (5 : ZMod 47) = r * r := by decide +kernel
    exact this h5

theorem L53 : ((∃ x y : ℕ, 53 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 53) ∧ IsSquare (13 : ZMod 53) ∧ ∃ s : ZMod 53, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 53 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 53, (5 : ZMod 53) = r * r := by decide +kernel
    exact this h5

theorem L59 : ((∃ x y : ℕ, 59 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 59) ∧ IsSquare (13 : ZMod 59) ∧ ∃ s : ZMod 59, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 59 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 59, (13 : ZMod 59) = r * r := by decide +kernel
    exact this h13

theorem L61 : ((∃ x y : ℕ, 61 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 61) ∧ IsSquare (13 : ZMod 61) ∧ ∃ s : ZMod 61, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 61 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 61, s ^ 2 = -1 ∧ ∃ r : ZMod 61, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L67 : ((∃ x y : ℕ, 67 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 67) ∧ IsSquare (13 : ZMod 67) ∧ ∃ s : ZMod 67, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 67 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 67, (5 : ZMod 67) = r * r := by decide +kernel
    exact this h5

theorem L71 : ((∃ x y : ℕ, 71 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 71) ∧ IsSquare (13 : ZMod 71) ∧ ∃ s : ZMod 71, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 71 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 71, (13 : ZMod 71) = r * r := by decide +kernel
    exact this h13

theorem L73 : ((∃ x y : ℕ, 73 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 73) ∧ IsSquare (13 : ZMod 73) ∧ ∃ s : ZMod 73, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 73 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 73, (5 : ZMod 73) = r * r := by decide +kernel
    exact this h5

theorem L79 : ((∃ x y : ℕ, 79 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 79) ∧ IsSquare (13 : ZMod 79) ∧ ∃ s : ZMod 79, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 79 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 79, s ^ 2 = -1 ∧ ∃ r : ZMod 79, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L83 : ((∃ x y : ℕ, 83 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 83) ∧ IsSquare (13 : ZMod 83) ∧ ∃ s : ZMod 83, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 83 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 83, (5 : ZMod 83) = r * r := by decide +kernel
    exact this h5

theorem L89 : ((∃ x y : ℕ, 89 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 89) ∧ IsSquare (13 : ZMod 89) ∧ ∃ s : ZMod 89, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 89 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 89, (13 : ZMod 89) = r * r := by decide +kernel
    exact this h13

theorem L97 : ((∃ x y : ℕ, 97 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 97) ∧ IsSquare (13 : ZMod 97) ∧ ∃ s : ZMod 97, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 97 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 97, (5 : ZMod 97) = r * r := by decide +kernel
    exact this h5

theorem L101 : ((∃ x y : ℕ, 101 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 101) ∧ IsSquare (13 : ZMod 101) ∧ ∃ s : ZMod 101, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro _
    exact ⟨⟨45, by decide +kernel⟩, ⟨35, by decide +kernel⟩, 10, by decide +kernel, ⟨29, by decide +kernel⟩⟩
  · intro _; exact ⟨6, 1, by norm_num⟩

theorem L103 : ((∃ x y : ℕ, 103 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 103) ∧ IsSquare (13 : ZMod 103) ∧ ∃ s : ZMod 103, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 103 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 103, (5 : ZMod 103) = r * r := by decide +kernel
    exact this h5

theorem L107 : ((∃ x y : ℕ, 107 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 107) ∧ IsSquare (13 : ZMod 107) ∧ ∃ s : ZMod 107, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 107 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 107, (5 : ZMod 107) = r * r := by decide +kernel
    exact this h5

theorem L109 : ((∃ x y : ℕ, 109 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 109) ∧ IsSquare (13 : ZMod 109) ∧ ∃ s : ZMod 109, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 109 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 109, (13 : ZMod 109) = r * r := by decide +kernel
    exact this h13

theorem L113 : ((∃ x y : ℕ, 113 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 113) ∧ IsSquare (13 : ZMod 113) ∧ ∃ s : ZMod 113, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 113 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 113, (5 : ZMod 113) = r * r := by decide +kernel
    exact this h5

theorem L127 : ((∃ x y : ℕ, 127 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 127) ∧ IsSquare (13 : ZMod 127) ∧ ∃ s : ZMod 127, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 127 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 127, (5 : ZMod 127) = r * r := by decide +kernel
    exact this h5

theorem L131 : ((∃ x y : ℕ, 131 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 131) ∧ IsSquare (13 : ZMod 131) ∧ ∃ s : ZMod 131, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 131 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 131, s ^ 2 = -1 ∧ ∃ r : ZMod 131, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L137 : ((∃ x y : ℕ, 137 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 137) ∧ IsSquare (13 : ZMod 137) ∧ ∃ s : ZMod 137, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 137 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 137, (5 : ZMod 137) = r * r := by decide +kernel
    exact this h5

theorem L139 : ((∃ x y : ℕ, 139 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 139) ∧ IsSquare (13 : ZMod 139) ∧ ∃ s : ZMod 139, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 139 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 139, s ^ 2 = -1 ∧ ∃ r : ZMod 139, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L149 : ((∃ x y : ℕ, 149 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 149) ∧ IsSquare (13 : ZMod 149) ∧ ∃ s : ZMod 149, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 149 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 149, (13 : ZMod 149) = r * r := by decide +kernel
    exact this h13

theorem L151 : ((∃ x y : ℕ, 151 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 151) ∧ IsSquare (13 : ZMod 151) ∧ ∃ s : ZMod 151, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 151 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 151, (13 : ZMod 151) = r * r := by decide +kernel
    exact this h13

theorem L157 : ((∃ x y : ℕ, 157 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 157) ∧ IsSquare (13 : ZMod 157) ∧ ∃ s : ZMod 157, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 157 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 157, (5 : ZMod 157) = r * r := by decide +kernel
    exact this h5

theorem L163 : ((∃ x y : ℕ, 163 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 163) ∧ IsSquare (13 : ZMod 163) ∧ ∃ s : ZMod 163, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 163 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 163, (5 : ZMod 163) = r * r := by decide +kernel
    exact this h5

theorem L167 : ((∃ x y : ℕ, 167 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 167) ∧ IsSquare (13 : ZMod 167) ∧ ∃ s : ZMod 167, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 167 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 167, (5 : ZMod 167) = r * r := by decide +kernel
    exact this h5

theorem L173 : ((∃ x y : ℕ, 173 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 173) ∧ IsSquare (13 : ZMod 173) ∧ ∃ s : ZMod 173, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 173 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 173, (5 : ZMod 173) = r * r := by decide +kernel
    exact this h5

theorem L179 : ((∃ x y : ℕ, 179 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 179) ∧ IsSquare (13 : ZMod 179) ∧ ∃ s : ZMod 179, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 179 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 179, s ^ 2 = -1 ∧ ∃ r : ZMod 179, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L181 : ((∃ x y : ℕ, 181 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 181) ∧ IsSquare (13 : ZMod 181) ∧ ∃ s : ZMod 181, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 181 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 181, s ^ 2 = -1 ∧ ∃ r : ZMod 181, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L191 : ((∃ x y : ℕ, 191 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 191) ∧ IsSquare (13 : ZMod 191) ∧ ∃ s : ZMod 191, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 191 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 191, s ^ 2 = -1 ∧ ∃ r : ZMod 191, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L193 : ((∃ x y : ℕ, 193 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 193) ∧ IsSquare (13 : ZMod 193) ∧ ∃ s : ZMod 193, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 193 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 193, (5 : ZMod 193) = r * r := by decide +kernel
    exact this h5

theorem L197 : ((∃ x y : ℕ, 197 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 197) ∧ IsSquare (13 : ZMod 197) ∧ ∃ s : ZMod 197, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 197 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 197, (5 : ZMod 197) = r * r := by decide +kernel
    exact this h5

theorem L199 : ((∃ x y : ℕ, 199 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 199) ∧ IsSquare (13 : ZMod 199) ∧ ∃ s : ZMod 199, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 199 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 199, s ^ 2 = -1 ∧ ∃ r : ZMod 199, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L211 : ((∃ x y : ℕ, 211 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 211) ∧ IsSquare (13 : ZMod 211) ∧ ∃ s : ZMod 211, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 211 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 211, s ^ 2 = -1 ∧ ∃ r : ZMod 211, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L223 : ((∃ x y : ℕ, 223 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 223) ∧ IsSquare (13 : ZMod 223) ∧ ∃ s : ZMod 223, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 223 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 223, (5 : ZMod 223) = r * r := by decide +kernel
    exact this h5

theorem L227 : ((∃ x y : ℕ, 227 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 227) ∧ IsSquare (13 : ZMod 227) ∧ ∃ s : ZMod 227, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 227 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 227, (5 : ZMod 227) = r * r := by decide +kernel
    exact this h5

theorem L229 : ((∃ x y : ℕ, 229 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 229) ∧ IsSquare (13 : ZMod 229) ∧ ∃ s : ZMod 229, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 229 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 229, (13 : ZMod 229) = r * r := by decide +kernel
    exact this h13

theorem L233 : ((∃ x y : ℕ, 233 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 233) ∧ IsSquare (13 : ZMod 233) ∧ ∃ s : ZMod 233, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 233 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 233, (5 : ZMod 233) = r * r := by decide +kernel
    exact this h5

theorem L239 : ((∃ x y : ℕ, 239 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 239) ∧ IsSquare (13 : ZMod 239) ∧ ∃ s : ZMod 239, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 239 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 239, (13 : ZMod 239) = r * r := by decide +kernel
    exact this h13

theorem L241 : ((∃ x y : ℕ, 241 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 241) ∧ IsSquare (13 : ZMod 241) ∧ ∃ s : ZMod 241, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 241 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 241, (13 : ZMod 241) = r * r := by decide +kernel
    exact this h13

theorem L251 : ((∃ x y : ℕ, 251 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 251) ∧ IsSquare (13 : ZMod 251) ∧ ∃ s : ZMod 251, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 251 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 251, s ^ 2 = -1 ∧ ∃ r : ZMod 251, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L257 : ((∃ x y : ℕ, 257 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 257) ∧ IsSquare (13 : ZMod 257) ∧ ∃ s : ZMod 257, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 257 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 257, (5 : ZMod 257) = r * r := by decide +kernel
    exact this h5

theorem L263 : ((∃ x y : ℕ, 263 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 263) ∧ IsSquare (13 : ZMod 263) ∧ ∃ s : ZMod 263, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 263 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 263, (5 : ZMod 263) = r * r := by decide +kernel
    exact this h5

theorem L269 : ((∃ x y : ℕ, 269 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 269) ∧ IsSquare (13 : ZMod 269) ∧ ∃ s : ZMod 269, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro _
    exact ⟨⟨126, by decide +kernel⟩, ⟨33, by decide +kernel⟩, 82, by decide +kernel, ⟨66, by decide +kernel⟩⟩
  · intro _; exact ⟨3, 2, by norm_num⟩

theorem L271 : ((∃ x y : ℕ, 271 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 271) ∧ IsSquare (13 : ZMod 271) ∧ ∃ s : ZMod 271, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 271 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 271, (13 : ZMod 271) = r * r := by decide +kernel
    exact this h13

theorem L277 : ((∃ x y : ℕ, 277 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 277) ∧ IsSquare (13 : ZMod 277) ∧ ∃ s : ZMod 277, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 277 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 277, (5 : ZMod 277) = r * r := by decide +kernel
    exact this h5

theorem L281 : ((∃ x y : ℕ, 281 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 281) ∧ IsSquare (13 : ZMod 281) ∧ ∃ s : ZMod 281, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 281 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 281, (13 : ZMod 281) = r * r := by decide +kernel
    exact this h13

theorem L283 : ((∃ x y : ℕ, 283 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 283) ∧ IsSquare (13 : ZMod 283) ∧ ∃ s : ZMod 283, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 283 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 283, (5 : ZMod 283) = r * r := by decide +kernel
    exact this h5

theorem L293 : ((∃ x y : ℕ, 293 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 293) ∧ IsSquare (13 : ZMod 293) ∧ ∃ s : ZMod 293, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 293 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 293, (5 : ZMod 293) = r * r := by decide +kernel
    exact this h5

theorem L307 : ((∃ x y : ℕ, 307 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 307) ∧ IsSquare (13 : ZMod 307) ∧ ∃ s : ZMod 307, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 307 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 307, (5 : ZMod 307) = r * r := by decide +kernel
    exact this h5

theorem L311 : ((∃ x y : ℕ, 311 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 311) ∧ IsSquare (13 : ZMod 311) ∧ ∃ s : ZMod 311, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 311 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 311, s ^ 2 = -1 ∧ ∃ r : ZMod 311, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L313 : ((∃ x y : ℕ, 313 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 313) ∧ IsSquare (13 : ZMod 313) ∧ ∃ s : ZMod 313, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 313 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 313, (5 : ZMod 313) = r * r := by decide +kernel
    exact this h5

theorem L317 : ((∃ x y : ℕ, 317 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 317) ∧ IsSquare (13 : ZMod 317) ∧ ∃ s : ZMod 317, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 317 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 317, (5 : ZMod 317) = r * r := by decide +kernel
    exact this h5

theorem L331 : ((∃ x y : ℕ, 331 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 331) ∧ IsSquare (13 : ZMod 331) ∧ ∃ s : ZMod 331, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 331 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 331, (13 : ZMod 331) = r * r := by decide +kernel
    exact this h13

theorem L337 : ((∃ x y : ℕ, 337 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 337) ∧ IsSquare (13 : ZMod 337) ∧ ∃ s : ZMod 337, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 337 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 337, (5 : ZMod 337) = r * r := by decide +kernel
    exact this h5

theorem L347 : ((∃ x y : ℕ, 347 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 347) ∧ IsSquare (13 : ZMod 347) ∧ ∃ s : ZMod 347, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 347 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 347, (5 : ZMod 347) = r * r := by decide +kernel
    exact this h5

theorem L349 : ((∃ x y : ℕ, 349 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 349) ∧ IsSquare (13 : ZMod 349) ∧ ∃ s : ZMod 349, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 349 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 349, (13 : ZMod 349) = r * r := by decide +kernel
    exact this h13

theorem L353 : ((∃ x y : ℕ, 353 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 353) ∧ IsSquare (13 : ZMod 353) ∧ ∃ s : ZMod 353, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 353 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 353, (5 : ZMod 353) = r * r := by decide +kernel
    exact this h5

theorem L359 : ((∃ x y : ℕ, 359 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 359) ∧ IsSquare (13 : ZMod 359) ∧ ∃ s : ZMod 359, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 359 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 359, (13 : ZMod 359) = r * r := by decide +kernel
    exact this h13

theorem L367 : ((∃ x y : ℕ, 367 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 367) ∧ IsSquare (13 : ZMod 367) ∧ ∃ s : ZMod 367, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 367 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 367, (5 : ZMod 367) = r * r := by decide +kernel
    exact this h5

theorem L373 : ((∃ x y : ℕ, 373 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 373) ∧ IsSquare (13 : ZMod 373) ∧ ∃ s : ZMod 373, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 373 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 373, (5 : ZMod 373) = r * r := by decide +kernel
    exact this h5

theorem L379 : ((∃ x y : ℕ, 379 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 379) ∧ IsSquare (13 : ZMod 379) ∧ ∃ s : ZMod 379, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 379 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 379, (13 : ZMod 379) = r * r := by decide +kernel
    exact this h13

theorem L383 : ((∃ x y : ℕ, 383 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 383) ∧ IsSquare (13 : ZMod 383) ∧ ∃ s : ZMod 383, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 383 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 383, (5 : ZMod 383) = r * r := by decide +kernel
    exact this h5

theorem L389 : ((∃ x y : ℕ, 389 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 389) ∧ IsSquare (13 : ZMod 389) ∧ ∃ s : ZMod 389, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro _
    exact ⟨⟨86, by decide +kernel⟩, ⟨184, by decide +kernel⟩, 115, by decide +kernel, ⟨8, by decide +kernel⟩⟩
  · intro _; exact ⟨18, 1, by norm_num⟩

theorem L397 : ((∃ x y : ℕ, 397 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 397) ∧ IsSquare (13 : ZMod 397) ∧ ∃ s : ZMod 397, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 397 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 397, (5 : ZMod 397) = r * r := by decide +kernel
    exact this h5

theorem L401 : ((∃ x y : ℕ, 401 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 401) ∧ IsSquare (13 : ZMod 401) ∧ ∃ s : ZMod 401, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 401 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 401, (13 : ZMod 401) = r * r := by decide +kernel
    exact this h13

theorem L409 : ((∃ x y : ℕ, 409 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 409) ∧ IsSquare (13 : ZMod 409) ∧ ∃ s : ZMod 409, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 409 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 409, (13 : ZMod 409) = r * r := by decide +kernel
    exact this h13

theorem L419 : ((∃ x y : ℕ, 419 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 419) ∧ IsSquare (13 : ZMod 419) ∧ ∃ s : ZMod 419, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 419 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 419, s ^ 2 = -1 ∧ ∃ r : ZMod 419, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L421 : ((∃ x y : ℕ, 421 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 421) ∧ IsSquare (13 : ZMod 421) ∧ ∃ s : ZMod 421, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 421 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 421, (13 : ZMod 421) = r * r := by decide +kernel
    exact this h13

theorem L431 : ((∃ x y : ℕ, 431 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 431) ∧ IsSquare (13 : ZMod 431) ∧ ∃ s : ZMod 431, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 431 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 431, (13 : ZMod 431) = r * r := by decide +kernel
    exact this h13

theorem L433 : ((∃ x y : ℕ, 433 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 433) ∧ IsSquare (13 : ZMod 433) ∧ ∃ s : ZMod 433, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 433 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 433, (5 : ZMod 433) = r * r := by decide +kernel
    exact this h5

theorem L439 : ((∃ x y : ℕ, 439 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 439) ∧ IsSquare (13 : ZMod 439) ∧ ∃ s : ZMod 439, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 439 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 439, s ^ 2 = -1 ∧ ∃ r : ZMod 439, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L443 : ((∃ x y : ℕ, 443 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 443) ∧ IsSquare (13 : ZMod 443) ∧ ∃ s : ZMod 443, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 443 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 443, (5 : ZMod 443) = r * r := by decide +kernel
    exact this h5

theorem L449 : ((∃ x y : ℕ, 449 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 449) ∧ IsSquare (13 : ZMod 449) ∧ ∃ s : ZMod 449, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 449 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 449, (13 : ZMod 449) = r * r := by decide +kernel
    exact this h13

theorem L457 : ((∃ x y : ℕ, 457 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 457) ∧ IsSquare (13 : ZMod 457) ∧ ∃ s : ZMod 457, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 457 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 457, (5 : ZMod 457) = r * r := by decide +kernel
    exact this h5

theorem L461 : ((∃ x y : ℕ, 461 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 461) ∧ IsSquare (13 : ZMod 461) ∧ ∃ s : ZMod 461, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 461 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 461, (13 : ZMod 461) = r * r := by decide +kernel
    exact this h13

theorem L463 : ((∃ x y : ℕ, 463 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 463) ∧ IsSquare (13 : ZMod 463) ∧ ∃ s : ZMod 463, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 463 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 463, (5 : ZMod 463) = r * r := by decide +kernel
    exact this h5

theorem L467 : ((∃ x y : ℕ, 467 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 467) ∧ IsSquare (13 : ZMod 467) ∧ ∃ s : ZMod 467, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 467 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 467, (5 : ZMod 467) = r * r := by decide +kernel
    exact this h5

theorem L479 : ((∃ x y : ℕ, 479 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 479) ∧ IsSquare (13 : ZMod 479) ∧ ∃ s : ZMod 479, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 479 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 479, (13 : ZMod 479) = r * r := by decide +kernel
    exact this h13

theorem L487 : ((∃ x y : ℕ, 487 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 487) ∧ IsSquare (13 : ZMod 487) ∧ ∃ s : ZMod 487, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 487 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 487, (5 : ZMod 487) = r * r := by decide +kernel
    exact this h5

theorem L491 : ((∃ x y : ℕ, 491 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 491) ∧ IsSquare (13 : ZMod 491) ∧ ∃ s : ZMod 491, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 491 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ s : ZMod 491, s ^ 2 = -1 ∧ ∃ r : ZMod 491, -7 + 4 * s = r * r := by decide +kernel
    exact this h3

theorem L499 : ((∃ x y : ℕ, 499 = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod 499) ∧ IsSquare (13 : ZMod 499) ∧ ∃ s : ZMod 499, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  constructor
  · intro h
    exact absurd h (no_rep 499 (by norm_num) (by decide +kernel))
  · rintro ⟨h5, h13, h3⟩
    exfalso
    have : ¬ ∃ r : ZMod 499, (13 : ZMod 499) = r * r := by decide +kernel
    exact this h13

theorem tbl (p : ℕ) (h : p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨ p = 211 ∨ p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 233 ∨ p = 239 ∨ p = 241 ∨ p = 251 ∨ p = 257 ∨ p = 263 ∨ p = 269 ∨ p = 271 ∨ p = 277 ∨ p = 281 ∨ p = 283 ∨ p = 293 ∨ p = 307 ∨ p = 311 ∨ p = 313 ∨ p = 317 ∨ p = 331 ∨ p = 337 ∨ p = 347 ∨ p = 349 ∨ p = 353 ∨ p = 359 ∨ p = 367 ∨ p = 373 ∨ p = 379 ∨ p = 383 ∨ p = 389 ∨ p = 397 ∨ p = 401 ∨ p = 409 ∨ p = 419 ∨ p = 421 ∨ p = 431 ∨ p = 433 ∨ p = 439 ∨ p = 443 ∨ p = 449 ∨ p = 457 ∨ p = 461 ∨ p = 463 ∨ p = 467 ∨ p = 479 ∨ p = 487 ∨ p = 491 ∨ p = 499) :
    ((∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔ (IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧ ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [L3, L7, L11, L17, L19, L23, L29, L31, L37, L41, L43, L47, L53, L59, L61, L67, L71, L73, L79, L83, L89, L97, L101, L103, L107, L109, L113, L127, L131, L137, L139, L149, L151, L157, L163, L167, L173, L179, L181, L191, L193, L197, L199, L211, L223, L227, L229, L233, L239, L241, L251, L257, L263, L269, L271, L277, L281, L283, L293, L307, L311, L313, L317, L331, L337, L347, L349, L353, L359, L367, L373, L379, L383, L389, L397, L401, L409, L419, L421, L431, L433, L439, L443, L449, L457, L461, L463, L467, L479, L487, L491, L499]

end OMA.Aux508621

open OMA.Aux508621 in
theorem OMA.solution : type_of% @OMA.S_mo_508621.main := by
  intro p hp hlt h2 h5 h13
  interval_cases p <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h13 | (exfalso; revert hp; norm_num; done) | (refine tbl _ ?_; norm_num)
