# Statements and disproofs for Kimberling bound conjectures whose constant is given by decimals only
# ("where r = 1.3903..."): main is "exists r with those leading digits such that the bounds hold".
import sys, re, math
from fractions import Fraction as F
import gen, gen_dis
from specs import S, m, lim
from run_an import word
# id: (word, parity, letter, c1, c2, digits)
T={'A285126':('A285125',0,0,0,1,'1.3903'),'A285127':('A285125',0,1,-3,0,'3.5621'),
   'A285129':('A285128',1,0,-1,1,'1.3903'),'A285130':('A285128',1,1,-1,3,'3.5621')}
OUT='/tmp/claude-0/work/open-math-agents'
for A,(Wd,par,ell,c1,c2,dig) in T.items():
    sig=m('10','0000')
    sp=S(A,Wd,lim(sig,par),ell,17,(F(0),F(0)),(c1,0),(c2,0))
    lo=F(dig); hi=lo+F(1,10**len(dig.split('.')[1]))
    sp['rlean']='r'; sp['c1lean']=str(c1); sp['c2lean']=str(c2)
    gen.meta(sp)
    w=word(sp,3000); pos=[i+1 for i,y in enumerate(w) if y==ell]
    assert pos[:8]==sp['a8'], (A,pos[:8],sp['a8'])
    ce=None
    for N,a in enumerate(pos[:50],1):
        # fails for every r in [lo,hi): upper bound fails if N*lo-a >= c2 ; lower fails if N*hi-a <= c1
        if N*lo-a>=c2: ce=(N,a,'above the upper bound %d'%c2,'at least %s'%float(N*lo-a)); break
        if N*hi-a<=c1: ce=(N,a,'below the lower bound %d'%c1,'at most %s'%float(N*hi-a)); break
    assert ce, A
    N,a,side,val=ce; sp['ce']=(N,a)
    lim_true=len(w)/w.count(ell)
    st,_=gen.statement(sp)
    LO=f"{int(lo*10000)} / 10000"; HI=f"{int(hi*10000)} / 10000"
    old_note=st[st.index("* `main` states both strict"):st.index("-/\n\nnamespace")]
    new_note=f"""* The entry gives r only by its leading digits, "r = {dig}...". This is read as: r is a real
  number whose decimal expansion begins {dig}, that is {dig} <= r < {hi.numerator/hi.denominator:.4f}. `main` states that
  some such r satisfies both strict inequalities for every n >= 1; no closed form for r is assumed.
* For every r in that range the inequality already fails at n = {N}: a({N}) = {a} and
  {N}*r - a({N}) is {val}, {side}. `main` is the entry's literal text, so it is
  expected to be refuted, not proved.
"""
    st=st.replace(old_note,new_note)
    i=st.index("/-- Kimberling's conjecture. -/"); j=st.index("end OMA.S_oeis_")
    st=st[:i]+f"""/-- Kimberling's conjecture, for some real r whose decimal expansion begins {dig}. -/
theorem main : ∃ r : ℝ, {LO} ≤ r ∧ r < {HI} ∧ ∀ n : ℕ, 1 ≤ n →
    {c1} < (n : ℝ) * r - a n ∧ (n : ℝ) * r - a n < {c2} := by
  sorry

"""+st[j:]
    st=st.replace(' stays near n * r\n',': the conjectured bounds on n * r - a(n)\n',1)
    pf=gen_dis.disproof(sp)
    n=A.lower()
    i=pf.index("theorem s_lo"); j=pf.index(f"end OMA.S_oeis_{n}")
    pf=pf[:i]+pf[j:]
    i=pf.index("theorem OMA.disproof")
    pf=pf[:i]+f"""theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_{n}.main) := by
  rintro ⟨r, hlo, hhi, h⟩
  have h1 := h {N} (by norm_num)
  rw [OMA.S_oeis_{n}.a_ce] at h1
  obtain ⟨h2, h3⟩ := h1
  push_cast at h2 h3
  linarith
"""
    open(f'{OUT}/statements/oeis-{n}.lean','w').write(st)
    open(f'{OUT}/proofs/oeis-{n}.lean','w').write(pf)
    open(f'/tmp/claude-0/work/scratch/note-oeis-{n}.txt','w').write(f"Disproof: for every r whose decimal expansion begins {dig}, the inequality fails at n = {N} (a({N}) = {a}).\n")
    print(A,'ce',ce,'lim',lim_true)
