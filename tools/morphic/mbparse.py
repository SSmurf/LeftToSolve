import re,sys,os,glob
from fractions import Fraction as F
from q2 import Q
import gen_lim
def parse(path):
    s=open(path).read()
    mns=re.search(r'namespace OMA\.S_(\w+)',s)
    if not mns: return None,'no ns'
    ns=mns.group(1)
    ms=re.search(r'def sigma : ℕ → List ℕ\n\s*\| 0 => \[([0-9, ]*)\]\n\s*\| _ => \[([0-9, ]*)\]',s)
    if not ms: return None,'no sigma'
    sig={0:[int(x) for x in ms.group(1).split(',')],1:[int(x) for x in ms.group(2).split(',')]}
    mi=re.search(r'def iter \(k : ℕ\) : List ℕ :=\s*\(fun w : List ℕ => (.*?)\)\^\[k\] \[(\d)\]',s,re.S)
    if not mi: return None,'no iter'
    body=mi.group(1).strip(); start=int(mi.group(2))
    if body=='(w.flatMap sigma).flatMap sigma': m=2
    elif body=='w.flatMap sigma': m=1
    else: return None,'iter body '+body
    mw=re.search(r'def (A\d+) \(i : ℕ\) : ℕ := \(iter i\)\.getD \(i - 1\) 0',s)
    if not mw: return None,'no word def'
    ma=re.search(r'noncomputable def a \(n : ℕ\) : ℕ := Nat\.nth \(fun i => 1 ≤ i ∧ '+mw.group(1)+r' i = (\d)\) \(n - 1\)',s)
    if not ma: return None,'no a def'
    ell=int(ma.group(1))
    mm=re.search(r'theorem main : Filter\.Tendsto \(fun n : ℕ => \(a n : ℝ\) / n\) Filter\.atTop\s*\(nhds \((.*)\)\) := by',s)
    if not mm: return None,'no main'
    R=mm.group(1)
    ds=set(re.findall(r'Real\.sqrt (\d+)',R))
    if len(ds)>1 or 'Real.sqrt (' in R: return None,'r form '+R
    d=int(ds.pop()) if ds else 2
    e=re.sub(r'Real\.sqrt \d+','SQ',R)
    if not re.fullmatch(r'[0-9+\-*/() SQ]+',e): return None,'r chars '+R
    v=eval(re.sub(r'(\d+)',r'F(\1)',e).replace('SQ','Q(0,1,DD)'),{'F':F,'Q':Q,'DD':d})
    if not isinstance(v,Q): v=Q(v,0,d)
    return dict(ns=ns,sig=sig,start=start,m=m,ell=ell,d=d,r=v,R=f"({R})"),'ok'
if __name__=='__main__':
    ok=0
    for p in sorted(glob.glob(sys.argv[1]+'/*.lean')):
        sp,why=parse(p)
        if sp is None:
            if 'Tendsto' in open(p).read(): print(os.path.basename(p),'PARSE-SKIP',why)
            continue
        try:
            txt,info=gen_lim.build(sp['ns'],sp['sig'],sp['start'],sp['m'],sp['ell'],sp['d'],sp['r'],sp['R'])
        except AssertionError as ex:
            txt,info=None,'assert'
        if txt is None: print(os.path.basename(p),'GEN-SKIP',info, sp['sig'], sp['R'])
        else:
            ok+=1; print(os.path.basename(p),'OK m=%d mu=%.3f'%(sp['m'],info['mu']),'rho',info['rho'],'th',info['th'],'A0',info['A0'])
            if len(sys.argv)>2: open(os.path.join(sys.argv[2],os.path.basename(p)),'w').write(txt)
    print('ok',ok)
