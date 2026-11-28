import sys
which=sys.argv[1]
ns='OMA.S_oeis_a025%s'%which
a=open('partA.lean').read().replace("\nend TrinomialDiagonal\n","")
b=open('partB.lean').read().replace("; done)",")").replace("\nend TrinomialDiagonal\n","")
h=open('partC_head.lean').read()
c=open('partC_%s.lean'%which).read()
fz='''
theorem F_zero : F v A 0 = A * (1 - X * v) := by
  have g0 : G v A 0 = A := by simpa using G_nonpos v A 0
  have g1 : G v A (0 - 1) = A * v := by simpa using G_nonpos v A 1
  unfold F
  rw [g0, g1]
  ring

theorem F_neg_two : F v A (-2) = A * v ^ 2 * (1 - X * v) := by
  have g0 : G v A (-2) = A * v ^ 2 := by simpa using G_nonpos v A 2
  have g1 : G v A (-2 - 1) = A * v ^ 3 := by simpa using G_nonpos v A 3
  unfold F
  rw [g0, g1]
  ring

end Green
'''
b=b.replace("\nend Green\n",fz,1)
doc184='''/-!
# Mathar's recurrence for A025184, the diagonal `T(2n, n)` of the triangle A025177

Write `d = 2k - m` for the entry `T(m, k)`. In these coordinates the triangle counts walks on the
integers with steps `+1, -1, -3` read backwards, started at `d = 0`, with one correction in row 1.

* Let `v` be the power series with `v = X (1 + v^2 + v^4)` (built by iteration, `exists_v`), and
  `A = 1 / (1 - X (2 v + 4 v^3))`. The kernel `y - X (1 + y^2 + y^4)` has the root `y = v`; dividing
  it by `y - v` leaves a cubic whose recursion generates the columns right of the diagonal
  (`H`), while the columns on the left are `A v^(-d)` (`G`, `G_rec`).
* `F d = G d - X G (d - 1)` are the column series of the triangle (`F_rec`, `tri`), so the series
  of the sequence is the even part of `F 0 = A (1 - X v) = W (1 + v^4)`, `W = 1 / (1 - v^2 - 3 v^4)`.
* Everything is a polynomial in `v` and `W`, and `X d/dX` acts on such polynomials by
  `v ↦ v (1 + v^2 + v^4) W`, `W ↦ W^3 (2 v + 12 v^3) v (1 + v^2 + v^4)`. The recurrence is the
  coefficient form of a third order differential equation, which becomes a polynomial identity in
  `v`, `W` modulo `W (1 - v^2 - 3 v^4) = 1` (`ode`); the certificates were found by computer algebra.
-/
'''
doc187=doc184.replace("A025184, the diagonal `T(2n, n)`","A025187, the diagonal `T(2n, n-1)`").replace("the even part of `F 0 = A (1 - X v) = W (1 + v^4)`","the even part of `F (-2) = A v^2 (1 - X v) = W v^2 (1 + v^4)`").replace("a third order differential equation","a fourth order differential equation")
doc=doc184 if which=='184' else doc187
a=a.replace("import Mathlib\n","import Mathlib\n\n"+doc,1).replace("S_oeis_a025184","S_oeis_a025%s"%which)
if which=='184':
    fin='''
end TrinomialDiagonal

open PowerSeries OMA.S_oeis_a025184 TrinomialDiagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a025184.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨v, W, hv, hW, htri⟩ := series_facts
  have hB : ∀ j : ℕ, coeff (2 * j) (W * v ^ 4 + W) = ((a j : ℤ) : ℚ) := by
    intro j
    have h := htri (2 * j) j
    have e : 2 * (j : ℤ) - ((2 * j : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [e, F_zero, if_pos (by omega), Int.toNat_natCast] at h
    show coeff (2 * j) (W * v ^ 4 + W) = ((T (2 * j) j : ℤ) : ℚ)
    rw [← h]
    congr 1
    linear_combination (-(W * v)) * hv
  have h := ode v W hv hW k
  rw [hB, hB, hB, hB, hB] at h
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  have e4 : k + 4 - 4 = k := by omega
  rw [e1, e2, e3, e4]
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination h
'''
else:
    fin='''
end TrinomialDiagonal

open PowerSeries OMA.S_oeis_a025187 TrinomialDiagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a025187.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨v, W, hv, hW, htri⟩ := series_facts
  have hB : ∀ j : ℕ, coeff (2 * (j + 1)) (W * v ^ 6 + W * v ^ 2) = ((a (j + 1) : ℤ) : ℚ) := by
    intro j
    have h := htri (2 * (j + 1)) j
    have e : 2 * (j : ℤ) - ((2 * (j + 1) : ℕ) : ℤ) = -2 := by push_cast; ring
    rw [e, F_neg_two, if_pos (by omega), Int.toNat_natCast] at h
    show coeff (2 * (j + 1)) (W * v ^ 6 + W * v ^ 2) = ((T (2 * (j + 1)) (j + 1 - 1) : ℤ) : ℚ)
    rw [Nat.add_sub_cancel, ← h]
    congr 1
    linear_combination (-(W * v ^ 3)) * hv
  have h := ode v W hv hW (k + 1)
  have e0 : k + 1 + 3 = k + 3 + 1 := by omega
  have e1' : k + 1 + 2 = k + 2 + 1 := by omega
  have e2' : k + 1 + 0 = k + 0 + 1 := by omega
  rw [e0, e1', e2', hB, hB, hB, hB] at h
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  linear_combination h
'''
open('/tmp/claude-0/s3/oma/proofs/oeis-a025%s.lean'%which,'w').write(a+b+h+c+fin)
