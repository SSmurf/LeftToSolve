import sympy as sp
y,n,K=sp.symbols('y n K')
J=4
p=[7168*n*(2*n-1)*(n-1), -64*(n-1)*(1759*n**2-5294*n+5112), 12*(7561*n**3-75690*n**2+165271*n-101070), 5*(110593*n**3-743946*n**2+1659971*n-1232778), 2680*(4*n-15)*(2*n-7)*(4*n-13)]
pl=['7168 * N * (2 * N - 1) * (N - 1)','64 * (N - 1) * (1759 * N ^ 2 - 5294 * N + 5112)','12 * (7561 * N ^ 3 - 75690 * N ^ 2 + 165271 * N - 101070)','5 * (110593 * N ^ 3 - 743946 * N ^ 2 + 1659971 * N - 1232778)','2680 * (4 * N - 15) * (2 * N - 7) * (4 * N - 13)']
signs=['','-','+','+','+']
def a(N): return sum(sp.binomial(2*N-2*k-1,N-2*k)*sp.binomial(N+k-1,k) for k in range(N//2+1)) if N>0 else 1
av=[a(i) for i in range(70)]
for N in range(5,70):
    assert sum(p[j].subs(n,N)*av[N-j] for j in range(J+1))==0, N
assert sum(p[j].subs(n,4)*av[4-j] for j in range(J+1))==2010
D=sp.expand((1-y)*(1-y**2)); Dp=sp.diff(D,y)
S=sum(p[j]*y**j*D**j for j in range(J+1))
deg=4*J
rs=sp.symbols('r0:%d'%(deg+1))
Rg=sum(rs[i]*y**i for i in range(deg+1))
expr=sp.expand(y*sp.diff(Rg,y)*D-n*y*Rg*Dp-n*Rg*D-D*S)
sol=sp.solve(sp.Poly(expr,y).all_coeffs(),rs,dict=True)
assert sol
R=sp.cancel(sp.together(Rg.subs(sol[0])))
mu=sp.Poly(sp.denom(R),n)
print('denominator of R:',sp.factor(mu.as_expr()))
mu=sp.expand(mu.as_expr()/mu.LC())
R=sp.expand(sp.cancel(R*mu))
N0=J+1
muK=sp.expand(mu.subs(n,K+N0))
print('muK',sp.factor(muK))
assert all(cc>0 for cc in sp.Poly(muK,K).all_coeffs())
Rk=sp.expand(R.subs(n,K+N0)); Rp=sp.diff(Rk,y)
lhs=sp.expand(y*Rp*D-(K+N0)*y*Rk*Dp-(K+N0)*Rk*D)
rr=sp.expand(D*muK*S.subs(n,K+N0))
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
ns='OMA.S_oeis_a348410'
mainlines=[]
for i in range(J+1):
    term=pl[i].replace('N','(n : ℤ)')+' * (a '+('n' if i==0 else '(n - %d)'%i)+' : ℤ)'
    mainlines.append(('      '+signs[i]+' ' if i else '    ')+term)
stmt=f'''import Mathlib

/-!
# A348410: solutions of n = Sum (a_i + b_i) with b_i even (Mathar's recurrence)

Source: https://oeis.org/A348410
Credit: @SSmurf

A348410 (offset 0) is the number of nonnegative integer solutions of
`n = Sum_{{i=1..n}} (a_i + b_i)` with every `b_i` even: 1, 1, 5, 19, 85, 376, 1715, 7890, 36693, ….

The conjecture formalized here (R. J. Mathar, Oct 19 2021, FORMULA section of A348410):

  D-finite with recurrence
  7168*n*(2*n-1)*(n-1)*a(n) - 64*(n-1)*(1759*n^2-5294*n+5112)*a(n-1)
  + 12*(7561*n^3-75690*n^2+165271*n-101070)*a(n-2)
  + 5*(110593*n^3-743946*n^2+1659971*n-1232778)*a(n-3)
  + 2680*(4*n-15)*(2*n-7)*(4*n-13)*a(n-4) = 0.

Formalization notes.
* `a` is defined by the formula of the entry (P. Bala, Feb 21 2022),
  `a(n) = Sum_{{k=0..floor(n/2)}} binomial(2n-2k-1, n-2k) * binomial(n+k-1, k)`:
  if the `b_i` sum to `2k`, there are `binomial(n+k-1, k)` choices for the `b_i` and
  `binomial(2n-2k-1, n-2k)` choices for the `a_i`, which sum to `n - 2k` (stars and bars).
  The subtractions are truncated subtractions in `ℕ`; they are exact for `n ≥ 1`, and for `n = 0`
  the formula gives `a(0) = 1`, as in the entry.
* The entry gives no range for the recurrence. It fails for `n = 4` with the entry's `a(0) = 1`
  (the left side is then `2010`), and it holds for `5 ≤ n ≤ 69` (checked numerically), so it is
  stated for all `n ≥ 5`. Coefficients and terms are cast to `ℤ`.
-/

namespace {ns}

/-- A348410, by the binomial sum of the entry:
`a(n) = Sum_{{k=0..floor(n/2)}} binomial(2n-2k-1, n-2k) * binomial(n+k-1, k)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k - 1).choose (n - 2 * k) * (n + k - 1).choose k

/-- Mathar's conjectured recurrence, for all `n ≥ 5`. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
{chr(10).join(mainlines)} = 0 := by
  sorry

end {ns}
'''
open('/tmp/claude-0/s3/oma/statements/oeis-a348410.lean','w').write(stmt)
NZ='((k : ℤ) + %d)'%N0
NP='((k : PowerSeries ℚ) + %d)'%N0
muf=sp.factor(muK)
muZ=str(muf).replace('K','(k : ℤ)').replace('**',' ^ ').replace('*',' * ')
muQ=str(muf).replace('K','(k : ℚ)').replace('**',' ^ ').replace('*',' * ')
muP=str(muf).replace('K','(k : PowerSeries ℚ)').replace('**',' ^ ').replace('*',' * ')
sg=lambda i: '-' if signs[i]=='-' else ''
P=['('+muZ+') * '+sg(i)+'('+pl[i].replace('N',NZ)+')' for i in range(J+1)]
PP=['('+muP+') * '+sg(i)+'('+pl[i].replace('N',NP)+')' for i in range(J+1)]
def xpow(i,inner):
    s=inner
    for _ in range(i): s='X * (%s)'%s
    return s
DL='((1 - X) * (1 - X ^ 2))'
keyterms=['      ((%s : ℤ) : PowerSeries ℚ) * (%s)'%(P[i], xpow(i,'E ^ (k + %d)'%(N0-i)) if i else 'E ^ (k + %d)'%N0) for i in range(J+1)]
hBterms=['        (%s) * (X * %s) ^ %d'%(PP[i],DL,i) for i in range(J+1)]
lcterms=['      (%s) * X ^ %d * E ^ (k + %d) * (%s)'%(PP[i],i,N0-i,' + '.join(['1']+['(E * %s) ^ %d'%(DL,t) for t in range(1,i+1)])) for i in range(J+1)]
hs=[]; rws=[]
for i in range(J+1):
    hs.append(f'''  have h{i} : ((a (k + {N0-i}) : ℕ) : ℚ) = coeff (k + {N0-i})
      ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (k + {N0-i})) := ha (k + {N0-1-i})''')
proof=f'''import OMAStatements.S_oeis_a348410
import Mathlib

/-!
# Mathar's recurrence for A348410

With `E = 1 / ((1 - X) (1 - X^2))`, the binomial sum `a(n)` is the coefficient of `X^n` in `E^n`
(`ha`): `1 / (1 - X)^n` has the coefficients `binomial(n-1+m, n-1)`, and `1 / (1 - X^2)^n` is its
expansion by `X ↦ X^2`.

For every power series `G`, the coefficient of `X^n` in `X G' - n G` is zero. With `G = R E^n` for
an explicit polynomial `R` of degree 16 (found by solving a linear system), `X G' - n G` equals
the combination of the series `X^i E^(n-i)`, `i = 0, …, 4`, with the coefficients of the
recurrence times `(n-2)(n-3)(n-4)`. Reading off the coefficient of `X^n` gives the claim.
-/

namespace A348410Proof

open PowerSeries {ns}

theorem evsum (h : ℕ → ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (if 2 ∣ j then h j else 0) =
      ∑ k ∈ Finset.range (n / 2 + 1), h (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have e1 : (2 * m + 1) / 2 = m := by omega
      have e2 : 2 * m / 2 = m := by omega
      have e3 : ¬ 2 ∣ 2 * m + 1 := by omega
      rw [e1, e2, if_neg e3, add_zero]
    · have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      have e3 : 2 ∣ 2 * m + 1 + 1 := by omega
      have e4 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [e1, e2, if_pos e3, Finset.sum_range_succ _ (m + 1), e4]

theorem hE0 :
    (mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) * ((1 - X) * (1 - X ^ 2)) = 1 := by
  have h1 : (mk 1 : PowerSeries ℚ) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ
  have h2 : expand 2 two_ne_zero (mk 1 : PowerSeries ℚ) * (1 - X ^ 2) = 1 := by
    have h := congrArg (expand 2 two_ne_zero) h1
    rwa [map_mul, map_sub, map_one, expand_X] at h
  linear_combination (expand 2 two_ne_zero (mk 1) * (1 - X ^ 2)) * h1 + h2

theorem coeffE (d m : ℕ) :
    coeff m ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (d + 1)) =
      ∑ k ∈ Finset.range (m / 2 + 1),
        ((d + (m - 2 * k)).choose d : ℚ) * ((d + k).choose d : ℚ) := by
  have h := evsum (fun j => ((d + (m - j)).choose d : ℚ) * ((d + j / 2).choose d : ℚ)) m
  rw [mul_pow, ← map_pow, mk_one_pow_eq_mk_choose_add, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, coeff_mk, ite_mul, zero_mul]
  simp only [mul_comm] at h ⊢
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.mul_div_cancel k two_pos]

theorem ha (d : ℕ) : ((a (d + 1) : ℕ) : ℚ) =
    coeff (d + 1) ((mk 1 * expand 2 two_ne_zero (mk 1) : PowerSeries ℚ) ^ (d + 1)) := by
  rw [coeffE]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 2 * k ≤ d + 1 := by
    have := Finset.mem_range.mp hk
    omega
  have e1 : 2 * (d + 1) - 2 * k - 1 = d + (d + 1 - 2 * k) := by omega
  have e2 : d + 1 + k - 1 = d + k := by omega
  rw [e1, e2, ← Nat.choose_symm_add (a := d) (b := d + 1 - 2 * k),
    ← Nat.choose_symm_add (a := d) (b := k)]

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
/-- The polynomial certificate: `R`, its derivative `R'`, and the polynomial identity. -/
theorem cert (k : ℕ) : ∃ R R' : PowerSeries ℚ, d⁄dX ℚ R = R' ∧
    X * R' * {DL} + ((k : PowerSeries ℚ) + {N0}) * X * R * (1 + 2 * X - 3 * X ^ 2)
      - ((k : PowerSeries ℚ) + {N0}) * R * {DL} =
      {DL} * (
{(' +'+chr(10)).join(hBterms)}) := by
  refine ⟨
{wrap(Rl+',',6)}
{wrap(Rpl+', ?_, ?_⟩',6)}
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  · ring

/-- The exact-derivative identity behind the recurrence. -/
theorem key (E : PowerSeries ℚ) (hE : E * {DL} = 1) (k : ℕ) :
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + {N0} : ℕ) : PowerSeries ℚ) * G =
{(' +'+chr(10)).join(keyterms)} := by
  have hDE : d⁄dX ℚ E = E ^ 2 * (1 + 2 * X - 3 * X ^ 2) := by
    have h := congrArg (d⁄dX ℚ) hE
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    linear_combination E * h - (d⁄dX ℚ E) * hE
  obtain ⟨R, R', hDR, hB⟩ := cert k
  refine ⟨R * E ^ (k + {N0}), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDE]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination (E ^ (k + {N0+1})) * hB + (-(X * R' - ((k : PowerSeries ℚ) + {N0}) * R) * E ^ (k + {N0}) +
{(' +'+chr(10)).join(lcterms)}) * hE

end A348410Proof

open PowerSeries {ns} A348410Proof in
theorem OMA.solution : type_of% @{ns}.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + {N0} := ⟨n - {N0}, by omega⟩
  obtain ⟨G, hG⟩ := key _ hE0 k
  have h := congrArg (coeff (k + {N0})) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add, map_add, map_add, cn, cn, cn, cn, cn,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul] at h
{chr(10).join(hs)}
  rw [← h0, ← h1, ← h2, ← h3, ← h4] at h
  have e1 : k + 5 - 1 = k + 4 := by omega
  have e2 : k + 5 - 2 = k + 3 := by omega
  have e3 : k + 5 - 3 = k + 2 := by omega
  have e4 : k + 5 - 4 = k + 1 := by omega
  rw [e1, e2, e3, e4]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  have hmu : ({muQ} : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination -h
'''
open('/tmp/claude-0/s3/oma/proofs/oeis-a348410.lean','w').write(proof)
print('written',len(proof))
