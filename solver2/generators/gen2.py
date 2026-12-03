import sys, json
from sympy import *
from sympy.functions.combinatorial.numbers import stirling
X,n,y=symbols('X n y')
def L4(ex):
    return str(expand(ex)).replace('**',' ^ ')
def P_(ex): return '('+L4(ex)+')'
def generate(spec):
    G=symbols('G'); roots=spec['roots']  # list of (sym, Delta)
    P=spec['P']; n0=spec['n0']; I=len(P)-1
    deg=max(Poly(p,n).degree() for p in P); r=deg
    e=[[Poly(expand(P[i].subs(n,y+i)),y).coeff_monomial(y**k) for k in range(r+1)] for i in range(I+1)]
    d0=spec['d0']; alpha=spec['alpha']; beta=spec['beta']  # beta: dict sym->poly
    Rs=[s for s,_ in roots]; Dl={s:expand(D) for s,D in roots}
    S1={s:symbols(str(s)+'1') for s in Rs}
    Gk=[G]+[symbols('G%d'%k) for k in range(1,r+2)]
    m=2*d0
    for s in Rs: m=m*Dl[s]
    m=expand(m)
    mstr='(2 * '+P_(d0)+''.join(' * '+P_(Dl[s]) for s in Rs)+')'
    d0s=P_(d0)
    def dk(k): return d0*m**k
    A=[expand(alpha)]; B=[{s:expand(beta.get(s,0)) for s in Rs}]
    prodD=1
    for s in Rs: prodD*=Dl[s]
    def Dt(F):
        res=diff(F,X)
        for s in Rs: res+=S1[s]*diff(F,s)
        for k in range(r+1): res+=Gk[k+1]*diff(F,Gk[k])
        return expand(res)
    def Qexpr(k): return expand(dk(k)*Gk[k]-A[k]-sum(B[k][s]*s for s in Rs))
    rS={s:expand(2*Dl[s]*S1[s]-diff(Dl[s],X)*s) for s in Rs}
    certs=[]
    for k in range(r):
        mu=expand(2*prodD*diff(d0,X)+k*diff(m,X))
        A.append(expand(m*diff(A[k],X)-mu*A[k]))
        B.append({s:expand(m*diff(B[k][s],X)+cancel(m/(2*Dl[s]))*diff(Dl[s],X)*B[k][s]-mu*B[k][s]) for s in Rs})
        cofs={s:expand(cancel(m*B[k][s]/(2*Dl[s]))) for s in Rs}
        chk=expand(Qexpr(k+1)-(m*Dt(Qexpr(k))-mu*Qexpr(k)+sum(cofs[s]*rS[s] for s in Rs)))
        assert chk==0, ('chain',k,chk)
        certs.append((mu,cofs))
    a=[expand(sum(X**i*sum(e[i][k]*stirling(k,j)*X**j for k in range(r+1)) for i in range(I+1))) for j in range(r+1)]
    tot=expand(sum(a[k]*m**(r-k)*(A[k]+sum(B[k][s]*s for s in Rs)) for k in range(r+1)))
    for s in Rs: assert expand(tot.coeff(s,1))==0, ('root part nonzero',s)
    Apart=tot
    for s in Rs: Apart=Apart.subs(s,0)
    p,rem=div(Poly(expand(Apart),X),Poly(expand(dk(r)),X))
    assert rem.is_zero, 'p not polynomial'
    p=p.as_expr(); pc=Poly(p,X).all_coeffs()[::-1] if p!=0 else []
    assert len(pc)<=n0, ('deg p',len(pc),n0)
    assert all(c.is_integer for c in pc), pc
    # ---------- Lean ----------
    simpset="map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD"+''.join(f", h{s}1" for s in Rs)+''.join(f", hG{k}" for k in range(1,r+1))
    out=[]
    w=out.append
    w(f"import OMAStatements.S_{spec['id'].replace('-','_')}\nimport Mathlib\n")
    w(spec.get('open',"open PowerSeries in")+"\nset_option maxHeartbeats 4000000 in")
    w(f"theorem OMA.solution : type_of% @OMA.S_{spec['id'].replace('-','_')}.main := by")
    w(spec['prelude'].rstrip('\n') if 'prelude' in spec else f"  intro {spec['intro']}")
    w("  have hD : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ =>\n    Derivation.map_natCast (d⁄dX ℚ) k")
    for s in Rs: w(f"  obtain ⟨{s}1, h{s}1⟩ : ∃ Z, d⁄dX ℚ {s} = Z := ⟨_, rfl⟩")
    prev='G'
    for k in range(1,r+1):
        w(f"  obtain ⟨G{k}, hG{k}⟩ : ∃ Z, d⁄dX ℚ {prev} = Z := ⟨_, rfl⟩"); prev=f'G{k}'
    w("  have ne0c : ∀ F : ℚ⟦X⟧, constantCoeff F ≠ 0 → F ≠ 0 := by\n    intro F hF h\n    rw [h] at hF\n    simp at hF")
    w("  have n2 : (2 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by rw [map_ofNat]; norm_num)")
    for s in Rs:
        w(f"  have d{s} : 2 * {s} * {s}1 = {P_(diff(Dl[s],X))} := by\n    have := congrArg (d⁄dX ℚ) {spec['hroot'][s]}\n    simp only [{simpset}] at this\n    push_cast at this\n    linear_combination this")
        w(f"  have r{s} : 2 * {P_(Dl[s])} * {s}1 - {P_(diff(Dl[s],X))} * {s} = 0 := by\n    linear_combination {s} * d{s} - 2 * {s}1 * {spec['hroot'][s]}")
        w(f"  have z{s} : ({L4(Dl[s])} : ℚ⟦X⟧) ≠ 0 := ne0c _ (by simp)")
    def Qstr(k):
        g='G' if k==0 else f'G{k}'
        rhs=P_(A[k])+''.join(f" + {P_(B[k][s])} * {s}" for s in Rs)
        return f"{d0s} * {mstr} ^ {k} * {g} = {rhs}"
    w(f"  have Q0 : {Qstr(0)} := by\n{spec['q0proof']}")
    for k in range(r):
        mu,cofs=certs[k]
        w(f"  have Q{k+1} : {Qstr(k+1)} := by\n    have := congrArg (d⁄dX ℚ) Q{k}\n    simp only [{simpset}] at this\n    push_cast at this\n    linear_combination {mstr} * this - {P_(mu)} * Q{k}"+''.join(f" + {P_(cofs[s])} * r{s}" for s in Rs))
    Lstr=' + '.join(f"{P_(a[k])} * {'G' if k==0 else 'G%d'%k}" for k in range(r+1))+f" - {P_(p)}"
    w(f"  have hd0 : ({L4(d0)} : ℚ⟦X⟧) ≠ 0 := {spec['d0ne']}")
    w(f"  have hm : ({mstr} : ℚ⟦X⟧) ≠ 0 := "+ "mul_ne_zero ("*len(Rs) + "mul_ne_zero n2 hd0" + ''.join(f") z{s}" for s in Rs))
    w(f"  have hL : {Lstr} = 0 := by\n    have h3 : ({d0s} * {mstr} ^ {r}) * ({Lstr}) = 0 := by\n      linear_combination "+' + '.join(f"({P_(a[k])} * {mstr} ^ {r-k}) * Q{k}" for k in range(r+1)))
    w(f"    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hd0 (pow_ne_zero {r} hm))")
    # theta forms
    th=['G','(X * G1)']
    for k in range(2,r+1): th.append(f"(X * d⁄dX ℚ {th[-1]})")
    hGs=''.join(f", hG{k}" for k in range(2,r+1))
    for k in range(2,r+1):
        rhs=' + '.join(f"{int(stirling(k,j))} * X ^ {j} * G{j}" for j in range(1,k+1))
        w(f"  have hθ{k} : {th[k][1:-1]} = {rhs} := by\n    simp only [Derivation.leibniz, map_add, derivative_X, smul_eq_mul, derivative_one{hGs}]\n    ring")
    w("  have θc : ∀ (F : ℚ⟦X⟧) (m : ℕ), coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by\n    intro F m\n    cases m with\n    | zero => simp\n    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring")
    rows=[]
    for i in range(I+1):
        terms=[f"C ({e[i][k]} : ℚ) * {th[k]}" for k in range(r+1) if e[i][k]!=0]
        if not terms: continue
        body=' + '.join(terms)
        rows.append(f"({body})" if i==0 else f"X ^ {i} * ({body})")
    prhs=' + '.join(f"C ({c} : ℚ) * X ^ {k}" for k,c in enumerate(pc) if c!=0) or '0'
    w(f"  have hLθ : "+' +\n      '.join(rows)+f" = {prhs} := by")
    if r>=2: w("    rw ["+', '.join(f"hθ{k}" for k in range(r,1,-1))+"]")
    w("    simp only [map_neg, map_ofNat, map_one]\n    linear_combination hL")
    w(f"  obtain ⟨j, rfl⟩ : ∃ j, n = j + {n0} := ⟨n - {n0}, by omega⟩")
    w(f"  have key := congrArg (coeff (j + {n0})) hLθ")
    w("  subst "+' '.join(f"hG{k}" for k in range(r,0,-1)))
    w("  simp only [map_add, map_zero, coeff_C_mul, coeff_X_pow_mul', θc, coeff_X_pow] at key")
    facts=[]
    for i in range(1,I+1):
        tgt=f"j + {n0-i}" if n0-i>0 else "j"
        w(f"  have e{i} : j + {n0} - {i} = {tgt} := by omega")
        w(f"  have c{i} : {i} ≤ j + {n0} := by omega")
        facts+= [f"if_pos c{i}", f"e{i}"]
    for k,c in enumerate(pc):
        if c!=0:
            w(f"  have d{k} : ¬ (j + {n0} = {k}) := by omega"); facts.append(f"if_neg d{k}")
    w("  simp only ["+', '.join(facts)+"] at key")
    w("  rw ["+', '.join(f"e{i}" for i in range(1,I+1))+"]")
    if 'final' in spec: w(spec['final'])
    else:
        w("  push_cast at key ⊢")
        w(f"  linear_combination ({spec.get('scale','1')} : ℚ) * key")
    return '\n'.join(out)+'\n', dict(p=p, r=r)
