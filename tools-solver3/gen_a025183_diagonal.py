import sympy as sp, sys
y,n,K=sp.symbols('y n K')
J=3
p=[9*n*(10833*n-26779)*(3*n-4)*(3*n-2), -3*(n-1)*(749757*n**3+509641*n**2-11324756*n+13648560), -2*(2*n-5)*(4152209*n**3-25903434*n**2+56589136*n-40818816), -36*(n-3)*(85207*n-129510)*(2*n-5)*(2*n-7)]
pl=['9 * N * (10833 * N - 26779) * (3 * N - 4) * (3 * N - 2)','3 * (N - 1) * (749757 * N ^ 3 + 509641 * N ^ 2 - 11324756 * N + 13648560)','2 * (2 * N - 5) * (4152209 * N ^ 3 - 25903434 * N ^ 2 + 56589136 * N - 40818816)','36 * (N - 3) * (85207 * N - 129510) * (2 * N - 5) * (2 * N - 7)']
signs=['','-','-','-']
Q=1+y+y**2
deg=4*J
rs=sp.symbols('r0:%d'%(deg+1))
Rg=sum(rs[i]*y**i for i in range(deg+1))
rhs=(1+y**2)*sum(p[i]*y**i*Q**(2*J-2*i) for i in range(J+1))
expr=sp.expand(y*sp.diff(Rg,y)*Q+(2*n-2*J-1)*y*Rg*sp.diff(Q,y)-n*Rg*Q-rhs)
sol=sp.solve(sp.Poly(expr,y).all_coeffs(),rs,dict=True)
assert sol
R=sp.together(Rg.subs(sol[0]))
mu=sp.Poly(sp.denom(R),n)
print('denominator of R:',sp.factor(mu.as_expr()))
mu=sp.expand(mu.as_expr()/mu.LC())
R=sp.expand(sp.cancel(R*mu))
p=[sp.expand(mu*q) for q in p]
muK=sp.expand(mu.subs(n,K+J+1))
print('muK',muK)
assert all(cc>0 for cc in sp.Poly(muK,K).all_coeffs()) or muK==1
Rk=sp.expand(R.subs(n,K+J+1)); Rp=sp.diff(Rk,y)
# sanity of the Lean identity: y*(Rp*Q^(2k+1)+R*(2k+1)Q^(2k)(1+2y)) - (k+4) R Q^(2k+1) = sum P_i y^i (1+y^2) Q^(2k+6-2i)
lhs=sp.expand(y*(Rp*Q+Rk*(2*K+1)*(1+2*y))-(K+J+1)*Rk*Q)
rr=sp.expand((1+y**2)*sum(p[i].subs(n,K+J+1)*y**i*Q**(2*J-2*i) for i in range(J+1)))
assert sp.expand(lhs-rr)==0
def lean(ex,vars_):
    pl_=sp.Poly(sp.expand(ex),*vars_)
    names={y:'X',K:'(k : PowerSeries ℚ)'}
    out=[]
    for mon,cc in sorted(pl_.terms(),reverse=True):
        cc=sp.Integer(cc); fs=[]
        for s,kk in zip(vars_,mon):
            if kk==1: fs.append(names[s])
            elif kk>1: fs.append('%s ^ %d'%(names[s],kk))
        aa=abs(cc)
        t=str(aa) if not fs else (' * '.join(fs) if aa==1 else str(aa)+' * '+' * '.join(fs))
        out.append((' - ' if cc<0 else ' + ')+t)
    s=''.join(out)
    return s[3:] if s.startswith(' + ') else '-'+s[3:]
def wrap(s,ind=6,width=98):
    words=s.split(' '); lines=[]; cur=' '*ind
    for w in words:
        if len(cur)+len(w)+1>width and cur.strip(): lines.append(cur.rstrip()); cur=' '*ind+w
        else: cur=cur+(' ' if cur.strip() else '')+w
    lines.append(cur.rstrip()); return '\n'.join(lines)
Rl=lean(Rk,(y,K)); Rpl=lean(Rp,(y,K))
print('R terms',len(sp.Poly(Rk,y,K).terms()))
ns='OMA.S_oeis_a025183'
mainlines=[]
for i in range(J+1):
    term=pl[i].replace('N','(n : ℤ)')+' * a '+('n' if i==0 else '(n - %d)'%i)
    mainlines.append(('      '+signs[i]+' ' if i else '    ')+term)
stmt=f'''import Mathlib

/-!
# A025183: T(2n-1, n), T given by A025177 (Mathar's recurrence)

Source: https://oeis.org/A025183 (array: https://oeis.org/A025177)
Credit: @SSmurf

A025177 is the array of first differences in the `(n, n)` direction of the trinomial array
A027907 (generating function `(1 - y z) / (1 - z (1 + y + y^2))`); it satisfies
`T(n, k) = T(n-1, k-2) + T(n-1, k-1) + T(n-1, k)`, starting with the rows `[1]` and `[1, 0, 1]`.

A025183 (offset 1) is `a(n) = T(2n-1, n)`: 0, 4, 20, 111, 616, 3465, 19668, 112476, ….

The conjecture formalized here (R. J. Mathar, Feb 25 2015, FORMULA section of A025183):

  9*n*(10833*n-26779)*(3*n-4)*(3*n-2)*a(n)
  - 3*(n-1)*(749757*n^3+509641*n^2-11324756*n+13648560)*a(n-1)
  - 2*(2*n-5)*(4152209*n^3-25903434*n^2+56589136*n-40818816)*a(n-2)
  - 36*(n-3)*(85207*n-129510)*(2*n-5)*(2*n-7)*a(n-3) = 0.

Formalization notes.
* `T` is the definition used in the merged statements of A025184 and A025187: the recursion with
  the two initial rows given in A025177; the terms with `k - 1 < 0` or `k - 2 < 0` are omitted.
* The offset is 1, so the recurrence is stated for every `n` for which all four terms lie in the
  sequence, i.e. `n ≥ 4`. Terms and coefficients are in `ℤ`.
* With the definition below `a(1), a(2), …` are 0, 4, 20, 111, 616, 3465, as in the entry, and the
  recurrence was checked numerically for `4 ≤ n ≤ 58`.
-/

namespace {ns}

/-- A025177: `T(n, k) = T(n-1, k-2) + T(n-1, k-1) + T(n-1, k)`, starting with the rows `[1]` and
`[1, 0, 1]`. Entries with `k < 0` are absent (they are `0`). -/
def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 ∨ k = 2 then 1 else 0
  | n + 2, k => T (n + 1) k + (if 1 ≤ k then T (n + 1) (k - 1) else 0) +
      (if 2 ≤ k then T (n + 1) (k - 2) else 0)

/-- A025183: `a(n) = T(2n-1, n)` for `n ≥ 1`. -/
def a (n : ℕ) : ℤ := T (2 * n - 1) n

/-- Mathar's conjectured recurrence, for all `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
{chr(10).join(mainlines)} = 0 := by
  sorry

end {ns}
'''
open('/tmp/claude-0/s3/oma/statements/oeis-a025183.lean','w').write(stmt)
NZ='((k : ℤ) + %d)'%(J+1)
muZ=str(muK).replace('K','(k : ℤ)').replace('**',' ^ ')
muQ=str(muK).replace('K','(k : ℚ)').replace('**',' ^ ')
P=['('+muZ+') * '+('-' if signs[i]=='-' else '')+'('+pl[i].replace('N',NZ)+')' for i in range(J+1)]
def xpow(i,inner):
    s=inner
    for _ in range(i): s='X * (%s)'%s
    return s
keyterms=[]
for i in range(J+1):
    keyterms.append('      ((%s : ℤ) : PowerSeries ℚ) * (%s)'%(P[i], xpow(i,'(1 + X + X ^ 2) ^ (2 * k + %d) * (1 + X ^ 2)'%(2*J-2*i))))
proof=f'''import OMAStatements.S_oeis_a025183
import Mathlib

/-!
# Mathar's recurrence for A025183, the diagonal `T(2n-1, n)` of the array A025177

Row `m + 1` of the array is the coefficient list of `Q^m (1 + X^2)` with `Q = 1 + X + X^2`
(`row`), so `a(n)` is the coefficient of `X^n` in `Q^(2n-2) (1 + X^2)`.

For every power series `G`, the coefficient of `X^n` in `X G' - n G` is zero. With
`G = R Q^(2n-7)` for an explicit polynomial `R` of degree 12 (found by solving a linear system),
`X G' - n G` equals the combination of the series `X^i Q^(2n-2-2i) (1 + X^2)`, `i = 0, …, 3`, with
the coefficients of the recurrence (times a nonzero factor). Reading off the coefficient of `X^n`
gives the claim.
-/

namespace A025177Diagonal

open PowerSeries {ns}

theorem cX (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * f) = if 1 ≤ k then coeff (k - 1) f else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_succ_X_mul]

theorem cX2 (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * (X * f)) = if 2 ≤ k then coeff (k - 2) f else 0 := by
  rcases k with _ | _ | k
  · simp
  · simp [coeff_succ_X_mul]
  · simp [coeff_succ_X_mul]

/-- The rows of the array. -/
theorem row (m : ℕ) : ∀ k : ℕ,
    coeff k ((1 + X + X ^ 2 : PowerSeries ℚ) ^ m * (1 + X ^ 2)) = ((T (m + 1) k : ℤ) : ℚ) := by
  induction m with
  | zero =>
    intro k
    have hT : T (0 + 1) k = if k = 0 ∨ k = 2 then 1 else 0 := rfl
    rw [hT, pow_zero, one_mul, map_add, coeff_one, coeff_X_pow]
    push_cast
    split_ifs <;> first | (exfalso; omega) | norm_num
  | succ m ih =>
    intro k
    have hT : T (m + 1 + 1) k = T (m + 1) k + (if 1 ≤ k then T (m + 1) (k - 1) else 0) +
        (if 2 ≤ k then T (m + 1) (k - 2) else 0) := rfl
    have e : (1 + X + X ^ 2 : PowerSeries ℚ) ^ (m + 1) * (1 + X ^ 2) =
        (1 + X + X ^ 2) ^ m * (1 + X ^ 2) + X * ((1 + X + X ^ 2) ^ m * (1 + X ^ 2)) +
        X * (X * ((1 + X + X ^ 2) ^ m * (1 + X ^ 2))) := by ring
    rw [e, map_add, map_add, cX, cX2, ih, ih, ih, hT]
    push_cast
    rfl

theorem coeff_theta (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem cnat (c : ℕ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem D_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The exact-derivative identity behind the recurrence. -/
theorem key (k : ℕ) :
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + {J+1} : ℕ) : PowerSeries ℚ) * G =
{(' +'+chr(10)).join(keyterms)} := by
  have hDQ : d⁄dX ℚ (1 + X + X ^ 2 : PowerSeries ℚ) = 1 + 2 * X := by
    simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hDR : d⁄dX ℚ
{wrap('('+Rl+') =',6)}
{wrap(Rpl+' := by',8)}
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  refine ⟨
{wrap('('+Rl+') * (1 + X + X ^ 2) ^ (2 * k + 1), ?_⟩',6)}
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDQ]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

end A025177Diagonal

open PowerSeries {ns} A025177Diagonal in
theorem OMA.solution : type_of% @{ns}.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + {J+1} := ⟨n - {J+1}, by omega⟩
  have ha : ∀ j : ℕ, ((a (j + 1) : ℤ) : ℚ) =
      coeff (j + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * j) * (1 + X ^ 2)) := by
    intro j
    rw [row]
    rfl
  obtain ⟨G, hG⟩ := key k
  have h := congrArg (coeff (k + 3 + 1)) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add, map_add, cn, cn, cn, cn,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul] at h
  have h3 : ((a (k + 3 + 1) : ℤ) : ℚ) =
      coeff (k + 3 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 6) * (1 + X ^ 2)) := ha (k + 3)
  have h2 : ((a (k + 2 + 1) : ℤ) : ℚ) =
      coeff (k + 2 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 4) * (1 + X ^ 2)) := ha (k + 2)
  have h1 : ((a (k + 1 + 1) : ℤ) : ℚ) =
      coeff (k + 1 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 2) * (1 + X ^ 2)) := ha (k + 1)
  have h0 : ((a (k + 0 + 1) : ℤ) : ℚ) =
      coeff (k + 0 + 1) ((1 + X + X ^ 2 : PowerSeries ℚ) ^ (2 * k + 0) * (1 + X ^ 2)) := ha k
  rw [← h3, ← h2, ← h1, ← h0] at h
  have e1 : k + 4 - 1 = k + 2 + 1 := by omega
  have e2 : k + 4 - 2 = k + 1 + 1 := by omega
  have e3 : k + 4 - 3 = k + 0 + 1 := by omega
  rw [e1, e2, e3]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  have hmu : ({muQ} : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination -h
'''
open('/tmp/claude-0/s3/oma/proofs/oeis-a025183.lean','w').write(proof)
print('written',len(proof))
