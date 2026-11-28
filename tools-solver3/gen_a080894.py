import sympy as sp
y=sp.symbols('y')
A=1+y+y**2; B=1-y**2
V=sp.expand(2*A**3*(1+2*y)*B+2*y*A**4)
Vp=sp.expand(sp.diff(V,y))
Tp=sp.expand(Vp*A**2*B+6*y*A**2*V)
co=[(0,1,-2,0),(-1,4,-3,-2),(0,27,26,4),(0,42,39,6)]
def lp(ex):
    s=str(sp.Poly(ex,y).as_expr()).replace('**',' ^ ').replace('*',' * ')
    return s
AL='(1 + y + y ^ 2)'; BL='(1 - y ^ 2)'
VL='('+lp(V)+')'; VpL='('+lp(Vp)+')'; TL='('+lp(Tp)+')'
# Psi in Lean and grouped version
def psi():
    parts=[]
    for j,(al,be,ga,de) in enumerate(co):
        inner='(%d) + (%d) * (X * u) + (%d) * (X ^ 2 * (u ^ 2 + v)) + (%d) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))'%(al,be,ga,de)
        parts.append('X ^ %d * (%s)'%(j,inner))
    return ' +\n      '.join(parts)
XA='(X * %s)'%AL; UB='(u * %s)'%BL; VB='(v * %s ^ 3)'%BL; TB='(t * %s ^ 5)'%BL
def mono(c,a,b,cc,d):
    # c * X^a u^b v^cc t^d times A^6 B^5
    fs=['(%d)'%c]
    if a: fs.append('%s ^ %d'%(XA,a))
    if b: fs.append('%s ^ %d'%(UB,b))
    if cc: fs.append('%s ^ %d'%(VB,cc))
    if d: fs.append('%s ^ %d'%(TB,d))
    fs.append('%s ^ %d'%(AL,6-a)); fs.append('%s ^ %d'%(BL,5-b-3*cc-5*d))
    return ' * '.join(fs)
gm=[]
for j,(al,be,ga,de) in enumerate(co):
    if al: gm.append(mono(al,j,0,0,0))
    if be: gm.append(mono(be,j+1,1,0,0))
    if ga: gm.append(mono(ga,j+2,2,0,0)); gm.append(mono(ga,j+2,0,1,0))
    if de: gm.append(mono(de,j+3,3,0,0)); gm.append(mono(3*de,j+3,1,1,0)); gm.append(mono(de,j+3,0,0,1))
grouped=' +\n        '.join(gm)
def P(al,be,ga,de,G='F'):
    return '(((%d : ℤ) : PowerSeries ℚ) * %s + ((%d : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ %s) + ((%d : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ %s)) + ((%d : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ %s))))'%(al,G,be,G,ga,G,de,G)
def xn(i,s):
    for _ in range(i): s='X * (%s)'%s
    return s
ode=' +\n      '.join(xn(j,P(*co[j])) for j in range(4))
proof=f'''import OMAStatements.S_oeis_a080894
import Mathlib

/-!
# Mathar's recurrence for A080894, the coefficients of `exp(x M(x))`

Put `y = X M`, so `X (1 + y + y^2) = y`, and `F = exp(y)`. Then `dF = F dy`, and the first three
derivatives of `y` are rational functions of `y` with denominators powers of `1 - y^2`:
`dy (1 - y^2) = (1 + y + y^2)^2`, and so on. Substituting, the differential operator that
corresponds to the recurrence annihilates `F` (`core`, `ode`), and the recurrence is the
coefficient of `X^n` in that identity.
-/

namespace A080894Proof

open PowerSeries OMA.S_oeis_a080894

set_option maxHeartbeats 4000000 in
/-- The algebraic identity behind the differential equation. -/
theorem core (X y u v t : PowerSeries ℚ) (hX : X * {AL} = y)
    (hu : u * {BL} = {AL} ^ 2)
    (hv : v * {BL} ^ 3 = {VL})
    (ht : t * {BL} ^ 5 = {TL})
    (hA : {AL} ≠ 0) (hB : {BL} ≠ 0) :
    {psi()} = 0 := by
  have h : {AL} ^ 6 * {BL} ^ 5 * (
      {psi()}) = 0 := by
    have e : {AL} ^ 6 * {BL} ^ 5 * (
      {psi()}) =
        {grouped} := by
      ring
    rw [e, hX, hu, hv, ht]
    ring
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))
  · exact h

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem th1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem th2 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ f)) = (m : ℚ) * ((m : ℚ) - 1) * coeff m f := by
  rcases m with _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 - 2 = m := by omega
    rw [e, coeff_derivative, coeff_derivative]
    push_cast
    ring

theorem th3 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ f))) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * coeff m f := by
  rcases m with _ | _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 + 1 - 3 = m := by omega
    rw [e, coeff_derivative, coeff_derivative, coeff_derivative]
    push_cast
    ring

theorem cP (al be ga de : ℤ) (G : PowerSeries ℚ) (p : ℕ) :
    coeff p ((al : PowerSeries ℚ) * G + (be : PowerSeries ℚ) * (X * d⁄dX ℚ G) +
      (ga : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ G)) +
      (de : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) =
      ((al : ℚ) + be * p + ga * (p * ((p : ℚ) - 1)) + de * (p * ((p : ℚ) - 1) * ((p : ℚ) - 2))) *
        coeff p G := by
  rw [map_add, map_add, map_add, cn, cn, cn, cn, th1, th2, th3]
  ring

theorem D_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

set_option maxHeartbeats 2000000 in
/-- The differential equation for `F = exp(y)`. -/
theorem ode (y : PowerSeries ℚ) (hc : constantCoeff y = 0) (hy : X * {AL} = y) :
    ∀ F : PowerSeries ℚ, F = (exp ℚ).subst y →
      {ode} = 0 := by
  intro F hF
  have hs : HasSubst y := HasSubst.of_constantCoeff_zero' hc
  have hA : ({AL} : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [hc] at h'
  have hB : ({BL} : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [hc] at h'
  have hF1 : d⁄dX ℚ F = F * d⁄dX ℚ y := by
    rw [hF, derivative_subst hs, derivative_exp]
  have h1 := congrArg (d⁄dX ℚ) hy
  generalize hu0 : d⁄dX ℚ y = u at h1 hF1
  have hF2 : d⁄dX ℚ (d⁄dX ℚ F) = F * u ^ 2 + F * d⁄dX ℚ u := by
    rw [hF1, Derivation.leibniz, hF1]
    simp only [smul_eq_mul]
    ring
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    derivative_X, smul_eq_mul, nsmul_eq_mul, hu0, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h1
  have hu : u * {BL} = {AL} ^ 2 := by
    linear_combination (-{AL}) * h1 + (u * (1 + 2 * y)) * hy
  have h2 := congrArg (d⁄dX ℚ) hu
  generalize hv0 : d⁄dX ℚ u = v at h2 hF2
  have hF3 : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ F)) = F * u ^ 3 + 3 * F * u * v + F * d⁄dX ℚ v := by
    rw [hF2, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hF1, hv0]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hu0, hv0, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at h2
  have hv : v * {BL} ^ 3 = {VL} := by
    linear_combination {BL} ^ 2 * h2 +
      (2 * {AL} * (1 + 2 * y) * {BL} + 2 * y * (u * {BL} + {AL} ^ 2)) * hu
  have h3 := congrArg (d⁄dX ℚ) hv
  generalize ht0 : d⁄dX ℚ v = t at h3 hF3
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hu0, ht0, D_ofNat,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at h3
  have ht : t * {BL} ^ 5 = {TL} := by
    linear_combination {BL} ^ 2 * h3 +
      ({VpL} * {BL} + 6 * y * (v * {BL} ^ 3)) * hu + (6 * y * {AL} ^ 2) * hv
  have hcore := core X y u v t hy hu hv ht hA hB
  rw [hF3, hF2, hF1]
  push_cast
  linear_combination F * hcore

end A080894Proof

open PowerSeries OMA.S_oeis_a080894 A080894Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a080894.main := by
  intro M hM n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hc : constantCoeff (X * M : PowerSeries ℚ) = 0 := by simp
  have hy : X * (1 + X * M + (X * M) ^ 2) = X * M := by linear_combination (-X) * hM
  have hode := ode (X * M) hc hy _ rfl
  have h := congrArg (coeff (k + 3)) hode
  rw [map_add, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, cP, cP, cP, cP, map_zero] at h
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e2, e3]
  simp only [a, Nat.factorial_succ]
  push_cast
  push_cast at h
  linear_combination (((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ)) * h
'''
open('/tmp/claude-0/s3/oma/proofs/oeis-a080894.lean','w').write(proof)
print(len(proof))
