import sympy as sp, sys
y,n,e,K=sp.symbols('y n e K')   # K stands for the cast of k, n = K+2
which=sys.argv[1]
cfg={
 '838':dict(c=4, p=[5*n*(n+3)*(n-1), -2*(n-1)*(11*n+8)*(n+2), -3*(3*n-1)*(3*n-2)*(n+1)],
   lean=['5 * N * (N + 3) * (N - 1)','2 * (N - 1) * (11 * N + 8) * (N + 2)','3 * (3 * N - 1) * (3 * N - 2) * (N + 1)'], signs=['','-','-'],
   conj='5*n*(n+3)*(n-1)*a(n) - 2*(n-1)*(11*n+8)*(n+2)*a(n-1) - 3*(3*n-1)*(3*n-2)*(n+1)*a(n-2) = 0.', data='5, 30, 162, 850, 4425, 22995, 119560'),
 '836':dict(c=2, p=[5*n*(n+1)*(7*n-5), -n*(154*n**2+2*n-77), -3*(3*n-4)*(7*n+2)*(3*n-2)],
   lean=['5 * N * (N + 1) * (7 * N - 5)','N * (154 * N ^ 2 + 2 * N - 77)','3 * (3 * N - 4) * (7 * N + 2) * (3 * N - 2)'], signs=['','-','-'],
   conj='5*n*(n+1)*(7*n-5)*a(n) - n*(154*n^2+2*n-77)*a(n-1) - 3*(3*n-4)*(7*n+2)*(3*n-2)*a(n-2) = 0.', data=None),
 '837':dict(c=3, p=[5*n*(n+2)*(11*n-4), (-242*n**3-330*n**2+29*n+42), -3*(3*n-1)*(11*n+7)*(3*n-2)],
   lean=['5 * N * (N + 2) * (11 * N - 4)','(-242 * N ^ 3 - 330 * N ^ 2 + 29 * N + 42)','3 * (3 * N - 1) * (11 * N + 7) * (3 * N - 2)'], signs=['','+','-'],
   conj='5*n*(n+2)*(11*n-4)*a(n) + (-242*n^3-330*n^2+29*n+42)*a(n-1) - 3*(3*n-1)*(11*n+7)*(3*n-2)*a(n-2) = 0.', data=None),
}[which]
c=cfg['c']; p=cfg['p']
from functools import lru_cache
sys.setrecursionlimit(100000)
@lru_cache(None)
def T(nn,k):
    if nn==0 or nn==1: return 1 if k==0 else 0
    return (T(nn-1,k-1) if k>=1 else 0)+T(nn-1,k)+T(nn-2,k)
a=[T(2*i+c,i) for i in range(60)]
assert all(sum(p[i].subs(n,j)*a[j-i] for i in range(3))==0 for j in range(2,60)), 'recurrence fails'
cfg['data']=', '.join(str(x) for x in a[:7])
D=1-y-y**2
R=None
for deg in range(3,10):
    rs=sp.symbols('r0:%d'%(deg+1))
    Rg=sum(rs[i]*y**i for i in range(deg+1))
    expr=sp.expand(y*sp.diff(Rg,y)*D+n*y*Rg*(1+2*y)-(n+c-1)*Rg*D-(1+y)*(p[0]+p[1]*y*D+p[2]*y**2*D**2))
    sol=sp.solve(sp.Poly(expr,y).all_coeffs(),rs,dict=True)
    if sol:
        R=sp.expand(Rg.subs(sol[0])); break
assert R is not None
mu=sp.Poly(sp.denom(sp.together(R)),n)
mu=sp.expand(mu.as_expr()/mu.LC()) if mu.LC()>0 else sp.expand(-mu.as_expr()/abs(mu.LC()))
R=sp.expand(sp.cancel(R*mu))
assert sp.denom(sp.together(R))==1
p=[sp.expand(mu*q) for q in p]
muK=sp.expand(mu.subs(n,K+2))
assert all(cc>0 for cc in sp.Poly(muK,K).all_coeffs()), muK
print('mu =',mu,' R =',R)
Rk=sp.expand(R.subs(n,K+2)); Rp=sp.diff(Rk,y)
pk=[sp.expand(q.subs(n,K+2)) for q in p]
Delta=sp.expand(y*(Rk*(K+2)*e**2*(1+2*y)+e*Rp)-(K+c+1)*Rk*e-(pk[0]*(1+y)*e**2+pk[1]*y*(1+y)*e+pk[2]*y**2*(1+y)))
q,rem=sp.div(sp.Poly(Delta,e,y,K),sp.Poly(e*D-1,e,y,K))
assert rem.is_zero
q=q.as_expr()
def lean(ex,vars_):
    ex=sp.expand(ex)
    pl=sp.Poly(ex,*vars_)
    names={y:'X',e:'E',K:'(k : PowerSeries ℚ)'}
    out=[]
    for mon,cc in sorted(pl.terms(),reverse=True):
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
Rl=lean(Rk,(y,K)); Rpl=lean(Rp,(y,K)); ql=lean(q,(e,y,K))
id_='oeis-a055'+which
ns='OMA.S_oeis_a055'+which
A='A055'+which
def coefZ(i,N): return cfg['lean'][i].replace('N',N)
mainlines=[]
for i in range(3):
    N='(n : ℤ)'
    term=coefZ(i,N)+' * a '+('n' if i==0 else '(n - %d)'%i)
    mainlines.append(('      '+cfg['signs'][i]+' ' if i else '    ')+term)
stmt=f'''import Mathlib

/-!
# {A}: T(2n+{c}, n), T given by A055830 (Mathar's recurrence)

Source: https://oeis.org/{A} (triangle: https://oeis.org/A055830)
Credit: @SSmurf

The triangle A055830 (Kimberling; diagonal differences of A037027) is given in its FORMULA section
(Philippe Deléham, Nov 05 2006) by
`T(n,k) = 0 if k > n or if k < 0, T(0,0) = 1, T(1,1) = 0, T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k)`.
It begins 1; 1, 0; 2, 1, 0; 3, 3, 1, 0; 5, 7, 4, 1, 0; 8, 15, 12, 5, 1, 0.

{A} (offset 0) is `a(n) = T(2n+{c}, n)`: {cfg['data']}, ….

The conjecture formalized here (R. J. Mathar, Mar 13 2016, FORMULA section of {A}):

  {cfg['conj']}

Formalization notes.
* `T` is defined by the recursion above with rows 0 and 1 equal to `1` and `1, 0`; terms with a
  negative column index are omitted, and `T(n,k) = 0` for `k > n` then follows from the recursion.
* The recurrence is stated for every `n` for which all three terms are in the sequence, i.e.
  `n ≥ 2`. Terms and coefficients are in `ℤ`.
* With the definition below `a` starts {cfg['data']}, as in the entry, and the
  recurrence was checked numerically for `2 ≤ n ≤ 59`.
-/

namespace {ns}

/-- Kimberling's triangle A055830. -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | n + 2, k => (if 1 ≤ k then T (n + 1) (k - 1) else 0) + T (n + 1) k + T n k

/-- {A}: `a(n) = T(2n+{c}, n)`. -/
def a (n : ℕ) : ℤ := (T (2 * n + {c}) n : ℤ)

/-- Mathar's conjectured recurrence, for all `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
{chr(10).join(mainlines)} = 0 := by
  sorry

end {ns}
'''
open('/tmp/claude-0/s3/oma/statements/%s.lean'%id_,'w').write(stmt)
NZ='((k : ℤ) + 2)'
muZ=str(muK).replace('K','(k : ℤ)').replace('**',' ^ ')
muQ=str(muK).replace('K','(k : ℚ)').replace('**',' ^ ')
P=['('+muZ+') * '+('-' if cfg['signs'][i]=='-' else '')+'('+coefZ(i,NZ)+')' for i in range(3)]
m=c+1  # coefficient index k+m = n+c-1
proof=f'''import {ns.replace('OMA.','OMAStatements.')}
import Mathlib

/-!
# Mathar's recurrence for {A}, the diagonal `T(2n+{c}, n)` of Kimberling's triangle A055830

Let `E = 1 / (1 - X - X^2)`. Column `k` of the triangle has the generating function
`[k = 0] + X^(k+1) (1 + X) E^(k+1)` (`col`, `hC`), so `a(n)` is the coefficient of `X^(n+{c-1})` in
`(1 + X) E^(n+1)`.

For every power series `G`, the coefficient of `X^m` in `X G' - m G` is zero. With
`G = R E^n` for an explicit polynomial `R` of degree 5 (found by solving a linear system), the
series `X G' - (n+{c-1}) G` equals `p_0 (1 + X) E^(n+1) + p_1 X (1 + X) E^n + p_2 X^2 (1 + X) E^(n-1)`,
where `p_0, p_1, p_2` are the coefficients of the recurrence. Reading off the coefficient of
`X^(n+{c-1})` gives the claim.
-/

namespace A055830Diagonal

open PowerSeries {ns}

section Columns

variable (C : ℕ → PowerSeries ℚ)

theorem c0 (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (k : ℕ) : coeff 0 (C k) = if k = 0 then 1 else 0 := by
  have h := congrArg (coeff 0) (hC k)
  rw [h]
  split_ifs <;> simp

theorem c1 (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (k : ℕ) : coeff 1 (C k) = if k = 0 then 1 else 0 := by
  have h := congrArg (coeff (0 + 1)) (hC k)
  have hj : coeff (0 + 1) ((if k = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff 0 ((if k = 1 then 1 else 0) : PowerSeries ℚ) = if k = 1 then 1 else 0 := by
    split_ifs <;> simp
  have hk : coeff 0 ((if 1 ≤ k then C (k - 1) else 0) : PowerSeries ℚ) =
      if k = 1 then 1 else 0 := by
    split_ifs with h1 h2 h2
    · rw [c0 C hC, if_pos (by omega)]
    · rw [c0 C hC, if_neg (by omega)]
    · omega
    · simp
  rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_sub, hj, hi, hk,
    coeff_zero_X_mul, c0 C hC] at h
  rw [h]
  ring

theorem c2 (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (m k : ℕ) : coeff (m + 1 + 1) (C k) =
      (if 1 ≤ k then coeff (m + 1) (C (k - 1)) else 0) + coeff (m + 1) (C k) + coeff m (C k) := by
  have h := congrArg (coeff (m + 1 + 1)) (hC k)
  have hj : coeff (m + 1 + 1) ((if k = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff (m + 1) ((if k = 1 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hk : coeff (m + 1) ((if 1 ≤ k then C (k - 1) else 0) : PowerSeries ℚ) =
      if 1 ≤ k then coeff (m + 1) (C (k - 1)) else 0 := by
    split_ifs <;> simp
  rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_sub,
    hj, hi, hk] at h
  rw [h]
  ring

theorem col (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (m : ℕ) : ∀ k, coeff m (C k) = (T m k : ℚ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro k
    have hT : T 0 k = if k = 0 then 1 else 0 := rfl
    rw [c0 C hC, hT]
    split_ifs <;> simp
  | one =>
    intro k
    have hT : T 1 k = if k = 0 then 1 else 0 := rfl
    rw [c1 C hC, hT]
    split_ifs <;> simp
  | more m ih0 ih1 =>
    intro k
    have hT : T (m + 1 + 1) k =
        (if 1 ≤ k then T (m + 1) (k - 1) else 0) + T (m + 1) k + T m k := rfl
    rw [c2 C hC, ih1, ih1, ih0, hT]
    split_ifs <;> simp

end Columns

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

/-- The column series of the triangle. -/
theorem hC (E : PowerSeries ℚ) (hE : E * (1 - X - X ^ 2) = 1) (k : ℕ) :
    (if k = 0 then (1 : PowerSeries ℚ) else 0) + X ^ (k + 1) * (1 + X) * E ^ (k + 1) =
      (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then ((if k - 1 = 0 then (1 : PowerSeries ℚ) else 0) +
        X ^ (k - 1 + 1) * (1 + X) * E ^ (k - 1 + 1)) else 0) - (if k = 1 then 1 else 0) +
        ((if k = 0 then (1 : PowerSeries ℚ) else 0) + X ^ (k + 1) * (1 + X) * E ^ (k + 1))) +
      X * (X * ((if k = 0 then (1 : PowerSeries ℚ) else 0) + X ^ (k + 1) * (1 + X) * E ^ (k + 1))) := by
  rcases k with _ | _ | k
  · norm_num
    linear_combination (X * (1 + X)) * hE
  · norm_num
    linear_combination (X ^ 2 * (1 + X) * E) * hE
  · have e1 : ¬ (k + 1 + 1 = 0) := by omega
    have e2 : (1 ≤ k + 1 + 1) := by omega
    have e3 : ¬ (k + 1 + 1 - 1 = 0) := by omega
    have e4 : ¬ (k + 1 + 1 = 1) := by omega
    have e5 : k + 1 + 1 - 1 + 1 = k + 2 := by omega
    rw [if_neg e1, if_pos e2, if_neg e3, if_neg e4, e5]
    linear_combination (X ^ (k + 3) * (1 + X) * E ^ (k + 2)) * hE

/-- The exact-derivative identity behind the recurrence. -/
theorem key (E : PowerSeries ℚ) (hE : E * (1 - X - X ^ 2) = 1) (k : ℕ) :
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + {m} : ℕ) : PowerSeries ℚ) * G =
      (({P[0]} : ℤ) : PowerSeries ℚ) * ((1 + X) * E ^ (k + 3)) +
      (({P[1]} : ℤ) : PowerSeries ℚ) * (X * ((1 + X) * E ^ (k + 2))) +
      (({P[2]} : ℤ) : PowerSeries ℚ) * (X * (X * ((1 + X) * E ^ (k + 1)))) := by
  have hDE : d⁄dX ℚ E = E ^ 2 * (1 + 2 * X) := by
    have h := congrArg (d⁄dX ℚ) hE
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    linear_combination E * h - (d⁄dX ℚ E) * hE
  have hDR : d⁄dX ℚ
{wrap('('+Rl+') =',6)}
{wrap(Rpl+' := by',8)}
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  refine ⟨
{wrap('('+Rl+') * E ^ (k + 2), ?_⟩',6)}
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDE]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
{wrap('linear_combination (E ^ (k + 1) * ('+ql+')) * hE',4)[2:]}

end A055830Diagonal

open PowerSeries {ns} A055830Diagonal in
theorem OMA.solution : type_of% @{ns}.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hE : (1 - X - X ^ 2 : PowerSeries ℚ)⁻¹ * (1 - X - X ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  generalize (1 - X - X ^ 2 : PowerSeries ℚ)⁻¹ = E at hE
  have ha : ∀ j : ℕ, ((a j : ℤ) : ℚ) = coeff (j + {c-1}) ((1 + X) * E ^ (j + 1)) := by
    intro j
    have h := col _ (hC E hE) (2 * j + {c}) j
    have h0 : coeff (2 * j + {c}) ((if j = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
      split_ifs <;> simp [coeff_one]
    rw [map_add, h0, zero_add, mul_assoc, coeff_X_pow_mul', if_pos (by omega)] at h
    have e : 2 * j + {c} - (j + 1) = j + {c-1} := by omega
    rw [e] at h
    show (((T (2 * j + {c}) j : ℕ) : ℤ) : ℚ) = _
    rw [h]
    push_cast
    rfl
  obtain ⟨G, hG⟩ := key E hE k
  have h := congrArg (coeff (k + {m})) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add,
    cn, cn, cn, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul] at h
  have h2 : ((a (k + 2) : ℤ) : ℚ) = coeff (k + {m}) ((1 + X) * E ^ (k + 3)) := ha (k + 2)
  have h1 : ((a (k + 1) : ℤ) : ℚ) = coeff (k + {m-1}) ((1 + X) * E ^ (k + 2)) := ha (k + 1)
  have h0 : ((a k : ℤ) : ℚ) = coeff (k + {m-2}) ((1 + X) * E ^ (k + 1)) := ha k
  rw [← h2, ← h1, ← h0] at h
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1, e2]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  have hmu : ({muQ} : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination -h
'''
open('/tmp/claude-0/s3/oma/proofs/%s.lean'%id_,'w').write(proof)
print('written', id_, len(proof))
