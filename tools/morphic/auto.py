# Build specs automatically from OEIS entries for the bounded form "c1 < n*r - a(n) < c2".
import json,re,os,subprocess,math,sys
from fractions import Fraction as F
from q2 import Q
from specs import fix, lim, fibt, S, m
OE='/tmp/claude-0/work/oeis'
def get(n):
    p=f'{OE}/{n}.seq'
    if not os.path.exists(p) or os.path.getsize(p)==0:
        subprocess.run(['curl','-s','-m','20','-o',p,f'https://raw.githubusercontent.com/oeis/oeisdata/main/seq/{n[:4]}/{n}.seq'])
    return open(p).read() if os.path.exists(p) else ''
def field(s,k): return [l[11:].strip() for l in s.splitlines() if l.startswith('%'+k)]
def parse_r(txt):
    txt=re.sub(r',\s*the golden ratio.*$','',txt).strip()
    ds=set(re.findall(r'sqrt\((\d+(?:/\d+)?)\)',txt))
    if len(ds)!=1: return None
    d=F(ds.pop())
    if d.denominator==1: d=int(d)
    e=txt.replace('^','**')
    if not re.fullmatch(r'[0-9+\-*/() sqrt]+',e): return None
    try:
        v=eval(re.sub(r'(\d+)',r'F(\1)',re.sub(r'sqrt\((\d+(?:/\d+)?)\)',r'SQ',e)).replace('SQ','Q(0,1,DD)'),{'F':F,'Q':Q,'DD':d})
    except Exception as ex: return None
    if not isinstance(v,Q): return None
    return d,v
def lean_r(txt):
    txt=re.sub(r',\s*the golden ratio.*$','',txt).strip()
    txt=re.sub(r'sqrt\((\d+)/(\d+)\)',r'SQRTFRAC_\1_\2_',txt)
    t=re.sub(r'sqrt\((\d+)\)',r'Real.sqrt \1',txt)
    t=re.sub(r'\s*([+\-/])\s*',r' \1 ',t).strip()
    t=re.sub(r'^\- ',r'-',t); t=re.sub(r'\(\s*\- ',r'(-',t)
    t=re.sub(r'SQRTFRAC_(\d+)_(\d+)_',r'Real.sqrt (\1 / \2)',t)
    return t
def parse_num(txt,d):
    txt=txt.strip()
    if re.fullmatch(r'-?\d+',txt): return Q(int(txt),0,d), txt
    if re.fullmatch(r'-?\d+/\d+',txt): return Q(F(txt),0,d), txt.replace('/',' / ')
    pr=parse_r(txt)
    if pr and pr[0]==d: return pr[1], lean_r(txt)
    return None
def build(id_):
    A='A'+id_[6:]
    s=get(A)
    if not s: return None,'no entry'
    name=field(s,'N')[0]
    mm=re.match(r'Positions of ([01]) in (A\d{6})',name)
    if not mm: return None,'name '+name
    ell=int(mm.group(1)); Wd=mm.group(2)
    conjs=[c for c in field(s,'C') if re.search(r'n\*(r|s|sqrt\(\d+\))\s*-\s*a\(n\)',c) and 'onjecture' in c]
    if not conjs: return None,'no bound conj'
    conj=conjs[0]
    mc=re.search(r'Conjecture:\s*(.+?)\s*<\s*n\*[rs]\s*-\s*a\(n\)\s*<\s*(.+?)(?:\s+for n\s*>=\s*1)?,\s*where [rs] = (.+?)\.*\s*$',conj)
    if mc: c1t,c2t,rt=mc.group(1),mc.group(2),mc.group(3)
    else:
        mc=re.fullmatch(r'Conjecture:\s*(.+?)\s*<\s*n\*(sqrt\(\d+\))\s*-\s*a\(n\)\s*<\s*(.+?)\s+for n\s*>=\s*1\.',conj)
        if not mc: return None,'conj form: '+conj
        c1t,c2t,rt=mc.group(1),mc.group(3),mc.group(2)
    if 'for n' in c2t: c2t=c2t.split('for n')[0].strip()
    pr=parse_r(rt)
    if not pr: return None,'r form: '+rt
    d,r=pr
    c2s=c2t.strip()
    if c2s=='r': c2=(r,'R')
    else:
        c2=parse_num(c2s,d)
    c1=parse_num(c1t,d)
    if c1 is None or c2 is None: return None,f'bounds form: {c1t} | {c2t}'
    ws=get(Wd)
    if not ws: return None,'no word entry'
    wn=field(ws,'N')[0]
    wd=[int(x) for l in ws.splitlines() if l[:2]=='%S' for x in l[11:].split(',') if x.strip()]
    mf=re.match(r'Fixed point of the morphism 0\s*->\s*([01]+),\s*1\s*->\s*([01]+)\.?$',wn)
    ml=re.match(r'([01])-limiting word of the morphism 0\s*->\s*([01]+),\s*1\s*->\s*([01]+)\.?$',wn)
    mt=re.match(r'\{0\s*->\s*([01]+),\s*1\s*->\s*([01]+)\}-transform of the (?:infinite )?Fibonacci word A003849\.?$',wn)
    if mf:
        sig=m(mf.group(1),mf.group(2)); st=wd[0]
        if sig[st][0]!=st or len(sig[st])<2: return None,'fix start problem '+wn
        base=fix(sig,st)
    elif ml:
        sig=m(ml.group(2),ml.group(3)); par=int(ml.group(1))
        if not (sig[0][0]==1 and sig[1][0]==0): return None,'lim not swapping '+wn
        base=lim(sig,par)
    elif mt:
        base=fibt(m(mt.group(1),mt.group(2)))
    else: return None,'word form: '+wn
    sp=S(A,Wd,base,ell,d,(r.a,r.b),(c1[0].a,c1[0].b),(c2[0].a,c2[0].b))
    sp['rlean']=lean_r(rt); sp['c1lean']=c1[1]; sp['c2lean']=c2[1] if c2[1]!='R' else lean_r(rt)
    sp['rtxt_auto']=rt
    sp['conj_line']=conj
    return sp,'ok'
if __name__=='__main__':
    cand=json.load(open('/tmp/claude-0/work/scratch/fam_all.json'))
    from analyze import analyze
    from run_an import word, data
    res_ok=[]; 
    for id_,t,c in cand:
        if 'n*r' not in c: continue
        sp,why=build(id_)
        if sp is None: print(id_,'SKIP',why[:150]); continue
        w=word(sp,200000); wd=data(sp['word']); okw=w[:len(wd)]==wd
        pos=[i+1 for i,y in enumerate(w) if y==sp['ell']]
        ad=data(sp['id']); oka=pos[:len(ad)]==ad
        res=analyze(sp)
        stt = ('HOLDS' if res['holds'] else 'FAILS') if res['ok'] else 'AN-FAIL '+res['why'][:60]
        rr=float(sp['r'][0])+float(sp['r'][1])*math.sqrt(sp['d'])
        df=[(i+1)*rr-p for i,p in enumerate(pos)]
        print(id_,sp['kind'],'w',okw,'a',oka,stt,'num[%.3f,%.3f]'%(min(df),max(df)),sp['c1lean'],'|',sp['c2lean'],'|',sp['rlean'])
        res_ok.append((id_,okw and oka,stt))
    json.dump(res_ok,open('/tmp/claude-0/work/scratch/auto_res.json','w'))
