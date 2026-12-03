import Mathlib

/-!
# A178520: ordered trees with no vertex of outdegree 2 whose two children are leaves (Mathar's recurrence)

Source: https://oeis.org/A178520
Credit: @SSmurf

A178520 (offset 0) is the number of ordered trees with `n` edges and with no vertex of outdegree 2
that has two leaves as its two children: 1, 1, 1, 4, 11, 32, 98, 309, 998, 3285, 10981, ….

The entry gives the generating function implicitly (E. Deutsch, FORMULA section):
`G = G(z)` satisfies `(G + z^2) * (1 - z*G) = 1`.

The conjecture formalized here (R. J. Mathar, Jan 28 2020, FORMULA section of A178520):

  D-finite with recurrence: (n+1)*a(n) + (n+2)*a(n-1) + (n+9)*a(n-2) + (-82*n+203)*a(n-3)
  + 5*(2*n-9)*a(n-4) + 21*(2*n-11)*a(n-5) + (n-8)*a(n-6) + 5*(n-9)*a(n-7) + 21*(n-10)*a(n-8) = 0.

Formalization notes.
* `a(n)` is the coefficient of `X^n` in the generating function `G`, a formal power series over
  `ℚ`. The equation `(G + X^2) * (1 - X*G) = 1` has exactly one power series solution (it reads
  `G = 1 - X^2 + X^3*G + X*G^2`, which determines the coefficients one after the other), so
  quantifying over all solutions `G` is the same as speaking about the generating function. Its
  first coefficients are 1, 1, 1, 4, 11, 32, 98, as in the entry.
* The recurrence involves `a(n-8)`, so it is stated for all `n ≥ 8`; it was checked numerically
  for `8 ≤ n ≤ 60`.
-/

namespace OMA.S_oeis_a178520

open PowerSeries

/-- Mathar's conjectured recurrence, for all `n ≥ 8`. -/
theorem main : ∀ G : PowerSeries ℚ, (G + X ^ 2) * (1 - X * G) = 1 →
    ∀ n : ℕ, 8 ≤ n →
      ((n : ℚ) + 1) * coeff n G +
        ((n : ℚ) + 2) * coeff (n - 1) G +
        ((n : ℚ) + 9) * coeff (n - 2) G +
        (-82 * (n : ℚ) + 203) * coeff (n - 3) G +
        (5 * (2 * (n : ℚ) - 9)) * coeff (n - 4) G +
        (21 * (2 * (n : ℚ) - 11)) * coeff (n - 5) G +
        ((n : ℚ) - 8) * coeff (n - 6) G +
        (5 * ((n : ℚ) - 9)) * coeff (n - 7) G +
        (21 * ((n : ℚ) - 10)) * coeff (n - 8) G = 0 := by
  sorry

end OMA.S_oeis_a178520
