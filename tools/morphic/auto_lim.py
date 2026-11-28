# Statements + proofs for Kimberling's pure limit conjectures "a(n)/n -> r" (2-letter morphic words).
import json,re,os,sys,math
from fractions import Fraction as F
from q2 import Q
from auto import get, field, parse_r, lean_r
import gen_lim
OUT='/tmp/claude-0/work/limnew'
def wordof(sig,start,m,n):
    w=[start]
    while len(w)<n:
        for _ in range(m): w=[y for x in w for y in sig[x]]
    return w
def iters(sig,start,m,k,cap=3000):
    w=[start]; out=[w]
    for _ in range(k):
        for _ in range(m): w=[y for x in w for y in sig[x]][:cap]
        out.append(w)
    return out
def data(s): return [int(x) for l in s.splitlines() if l[:2] in('%S','%T','%U') for x in l[11:].split(',') if x.strip()]
def build(id_):
    A='A'+id_[6:]; s=get(A)
    if not s: return None,'no entry'
    name=field(s,'N')[0]
    mm=re.match(r'Positions of ([01]) in (A\d{6})',name)
    if not mm: return None,'name '+name
    ell=int(mm.group(1)); Wd=mm.group(2)
    cs=[c for c in field(s,'C') if re.search(r'a\(n\)/n\s*->',c)]
    if len(cs)!=1: return None,'conj count %d'%len(cs)
    conj=cs[0]
    mc=re.fullmatch(r'(?:a\(n\) - a\(n-1\) is in \{[0-9,]+\} for n>=2\.\s*)?Conjecture:\s*a\(n\)/n\s*->\s*(.+?)(?:\s*=\s*(?:golden ratio \(A001622\)|\d+\.\d+\.\.\.))?\.?',conj)
    if not mc: return None,'conj form: '+conj
    rt=mc.group(1).strip()
    if re.fullmatch(r'\d+(/\d+)?',rt):
        d=2; r=Q(F(rt),0,2); rlean=rt.replace('/',' / ')+' : ℝ'
    else:
        pr=parse_r(rt)
        if not pr: return None,'r form: '+rt
        d,r=pr; rlean=lean_r(rt)
    ws=get(Wd)
    if not ws: return None,'no word entry'
    wn=field(ws,'N')[0]; wd=data(ws)
    mf=re.match(r'Fixed point of the morphism 0\s*->\s*([01]+),\s*1\s*->\s*([01]+)\.?$',wn)
    ml=re.match(r'([01])-limiting word of the morphism 0\s*->\s*([01]+),\s*1\s*->\s*([01]+)\.?$',wn)
    if mf:
        sig={0:[int(c) for c in mf.group(1)],1:[int(c) for c in mf.group(2)]}; st=wd[0]; m=1
        if sig[st][0]!=st or len(sig[st])<2: return None,'fix start problem '+wn
        kind='fix'
    elif ml:
        sig={0:[int(c) for c in ml.group(2)],1:[int(c) for c in ml.group(3)]}; st=int(ml.group(1)); m=2
        if not (sig[0][0]==1 and sig[1][0]==0): return None,'lim not swapping '+wn
        kind='lim'
    else: return None,'word form: '+wn
    w=iters(sig,st,m,14,max(4000,len(wd)+10))[-1]
    if w[:len(wd)]!=wd: return None,'word data mismatch'
    its=iters(sig,st,m,12)
    for i in range(1,12):
        if len(its[i])<i+1 or its[i+1][:len(its[i])]!=its[i]: return None,'iter prefix problem'
    pos=[i+1 for i,y in enumerate(w) if y==ell]; ad=data(s)
    if pos[:len(ad)]!=ad: return None,'a data mismatch'
    return dict(id=id_,A=A,W=Wd,ell=ell,sig=sig,st=st,m=m,kind=kind,d=d,r=r,rlean=rlean,rt=rt,conj=conj,name=name,wn=wn,pos=pos[:8],w8=w[:8],
                author=(field(s,'A') or [''])[0], off=(field(s,'O') or ['1'])[0], its=its),'ok'
def sw(l): return ''.join(map(str,l))
def statement(sp):
    A,W,sig,st,m,ell=sp['A'],sp['W'],sp['sig'],sp['st'],sp['m'],sp['ell']
    ns='oeis_a'+A[1:]
    mor=f"0 -> {sw(sig[0])}, 1 -> {sw(sig[1])}"
    its=sp['its']
    if sp['kind']=='fix':
        wdesc=f"the fixed point of {mor}"; title=f"the fixed point of the morphism {mor}"
        itn=f"""* `iter k` is the k-th iterate of the morphism applied to the word {st}:
  {' -> '.join(sw(x) for x in its[:3])} -> ...
  Each iterate extends the previous one, and the fixed point is their limit (it starts
  {', '.join(map(str,sp['w8']))}, as the data of {W})."""
        itdoc=f"The k-th iterate of the morphism applied to the word {st}."
        itdef=f"def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [{st}]"
    else:
        wdesc=f"the {st}-limiting word of {mor}"; title=f"the {st}-limiting word of the morphism {mor}"
        full=iters(sig,0,1,4)
        itn=f"""* The iterates of the morphism on the word 0 are {' -> '.join(sw(x) for x in full[:4])} -> ...
  Those with an even number of steps start with 0 and each extends the previous even one; those
  with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comments of {W}, the {st}-limiting word is the limit of the iterates with an
  {'even' if st==0 else 'odd'} number of steps.
* `iter k` applies the morphism 2k times to the word {st}:
  {' -> '.join(sw(x) for x in its[:3])} -> ...
  {'These are the iterates with an even number of steps.' if st==0 else 'Since the morphism sends 0 to a word starting with 1, the iterates with an odd number of steps have the same limit as these words.'}
  The limit starts {', '.join(map(str,sp['w8']))}, as the data of {W}."""
        itdoc=f"The morphism applied 2k times to the word {st}."
        itdef=f"def iter (k : ℕ) : List ℕ :=\n  (fun w : List ℕ => (w.flatMap sigma).flatMap sigma)^[k] [{st}]"
    return f"""import Mathlib

/-!
# OEIS {A}: a(n)/n -> r for the n-th {ell} of {wdesc}

Source: https://oeis.org/{A} (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry ({sp['author'].replace('_','')}), offset 1: {sp['name']}
Comment: {sp['conj']}
{W} is {title}.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
{itn}
* `{W} i` is the i-th letter (i >= 1) of that word, read off `iter i`, which has more than i
  letters; any later iterate gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with {W}(i) = {ell}, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = {', '.join(map(str,sp['pos']))}, the entry's data.
* `main` states that a(n)/n converges to {sp['rt']} in the reals (`Filter.Tendsto` along
  `Filter.atTop`). The term at n = 0 (a division by zero, which is 0 in Lean) plays no role in the
  limit.
-/

namespace OMA.S_{ns}

/-- The morphism {mor} (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [{', '.join(map(str,sig[0]))}]
  | _ => [{', '.join(map(str,sig[1]))}]

/-- {itdoc} -/
{itdef}

/-- {W}(i) for i >= 1: the i-th letter of the word, read off `iter i`. -/
def {W} (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- {A}(n) for n >= 1: the position of the n-th {ell} in {W}. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ {W} i = {ell}) (n - 1)

/-- Kimberling's conjecture: a(n)/n tends to r. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds ({sp['rlean']})) := by
  sorry

end OMA.S_{ns}
"""
if __name__=='__main__':
    ok=[]; bad=[]
    for id_ in sys.argv[1:]:
        if not id_.startswith('oeis-'): id_='oeis-'+id_
        sp,why=build(id_)
        if sp is None: print(id_,'SKIP',why[:160]); continue
        ns='oeis_a'+sp['A'][1:]
        txt,info=gen_lim.build(ns,sp['sig'],sp['st'],sp['m'],sp['ell'],sp['d'],sp['r'],f"({sp['rlean']})")
        if txt is None:
            w=wordof(sp['sig'],sp['st'],1,200000) if sp['kind']=='fix' else iters(sp['sig'],sp['st'],2,12,200000)[-1]; c=w.count(sp['ell'])
            print(id_,'NOGEN',info,'claimed',float(sp['r']),'numeric',len(w)/c, sp['kind'], sp['sig']); bad.append(id_); continue
        open(f'{OUT}/st/{id_}.lean','w').write(statement(sp)); open(f'{OUT}/pf/{id_}.lean','w').write(txt)
        print(id_,'OK',sp['kind'],sp['sig'],'r',sp['rlean'],'mu %.3f'%info['mu']); ok.append(id_)
    open(f'{OUT}/ok.txt','w').write(' '.join(ok)+'\n'); open(f'{OUT}/bad.txt','w').write(' '.join(bad)+'\n')

# ---- disproofs for false limit claims: prove the true limit, then use uniqueness of limits ----
def true_r(sig, ell):
    o=1-ell
    cl,co=sig[ell].count(ell),sig[o].count(ell); Ll,Lo=len(sig[ell]),len(sig[o])
    B=Lo+co-cl; C=Ll-Lo
    if co==0: return None
    D=B*B+4*co*C
    s=1; d0=D; p=2
    while p*p<=d0:
        while d0%(p*p)==0: d0//=p*p; s*=p
        p+=1
    cands=[]
    for sg in (1,-1):
        if d0==1: cands.append(Q(F(B+sg*s,2*co),0,2))
        else: cands.append(Q(F(B,2*co),F(sg*s,2*co),d0))
    return cands
def sq_bounds(d,name):
    from gen import sqname
    d=F(d); s=math.isqrt(d.numerator*10**18//d.denominator)
    return f"""  have {name}lo : ({s} / 1000000000 : ℝ) < {sqname(d)} := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have {name}hi : {sqname(d)} < ({s+1} / 1000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
"""
def disproof(sp):
    from gen import LQ
    ns='oeis_a'+sp['A'][1:]
    w=iters(sp['sig'],sp['st'],sp['m'],14,200000)[-1]; num=len(w)/w.count(sp['ell'])
    cands=true_r(sp['sig'],sp['ell'])
    if not cands: return None,'no true r'
    rt=min(cands,key=lambda q:abs(float(q)-num))
    if abs(float(rt)-num)>0.05: return None,'true r not matched'
    if abs(float(rt)-float(sp['r']))<1e-7: return None,'claimed equals true?'
    Rt=LQ(rt)
    txt,info=gen_lim.build(ns,sp['sig'],sp['st'],sp['m'],sp['ell'],rt.d,rt,f"({Rt})")
    if txt is None: return None,'gen: '+str(info)
    head=f"theorem OMA.solution : type_of% @OMA.S_{ns}.main := by"
    assert head in txt
    txt=txt.replace(head,f"theorem OMA.S_{ns}.lim_true : Filter.Tendsto (fun n : ℕ => (OMA.S_{ns}.a n : ℝ) / n)\n    Filter.atTop (nhds ({Rt})) := by")
    extra=sq_bounds(sp['d'],'hc') if sp['r'].b!=0 else ''
    txt+=f"""
theorem OMA.disproof : ¬ (type_of% @OMA.S_{ns}.main) := by
  intro h
  have hu := tendsto_nhds_unique h OMA.S_{ns}.lim_true
  have h3 := OMA.S_{ns}.s_lo
  have h4 := OMA.S_{ns}.s_hi
{extra}  linarith
"""
    return txt,dict(true=float(rt),claimed=float(sp['r']),Rt=Rt)
def run_dis(ids):
    ok=[]
    for id_ in ids:
        if not id_.startswith('oeis-'): id_='oeis-'+id_
        sp,why=build(id_)
        if sp is None: print(id_,'SKIP',why[:160]); continue
        txt,info=disproof(sp)
        if txt is None: print(id_,'NODIS',info); continue
        open(f'{OUT}/st/{id_}.lean','w').write(statement(sp)); open(f'{OUT}/pf/{id_}.lean','w').write(txt)
        open(f'{OUT}/note-{id_}.txt','w').write(f"Disproof: the limit exists but equals {info['Rt'].replace(' : ℝ','')} = {info['true']:.6f}..., not the conjectured {sp['rt']} = {info['claimed']:.6f}...; the file proves the true limit and uses uniqueness of limits.\n")
        print(id_,'DIS',info); ok.append(id_)
    return ok
