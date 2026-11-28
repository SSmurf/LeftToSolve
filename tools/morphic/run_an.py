import sys, math, re
from specs import SPECS
from analyze import analyze
from q2 import Q
def flat(f,w): return [y for x in w for y in f[x]]
def word(spec,n):
    if spec['kind']=='fix':
        w=[spec['start']]
        while len(w)<n: w=flat(spec['sig'],w)
    elif spec['kind']=='lim':
        w=[0]; k=0
        while len(w)<n or k%2!=spec['par']: w=flat(spec['sig'],w); k+=1
    else:
        w=[0]
        while len(w)<n: w=flat({0:[0,1],1:[0]},w)
        w=flat(spec['phi'],w)
    return w[:n]
def data(n):
    s=open(f'/tmp/claude-0/work/oeis/{n}.seq').read()
    return [int(x) for l in s.splitlines() if l[:2] in('%S','%T','%U') for x in l[11:].split(',') if x.strip()]
if __name__=="__main__":
 for sp in SPECS:
     w=word(sp,300000)
     wd=data(sp['word'])
     okw = w[:len(wd)]==wd
     pos=[i+1 for i,y in enumerate(w) if y==sp['ell']]
     ad=data(sp['id']); oka = pos[:len(ad)]==ad
     r=sp['r'][0]+sp['r'][1]*math.sqrt(sp['d']); r=float(sp['r'][0])+float(sp['r'][1])*math.sqrt(sp['d'])
     df=[(i+1)*r-p for i,p in enumerate(pos)]
     res=analyze(sp)
     if res['ok']:
         L,la,H,ha=res['range']
         print(sp['id'],sp['kind'],'word',okw,'a',oka,'num[%.4f,%.4f]'%(min(df),max(df)),'exact[%.4f%s,%.4f%s]'%(float(L),'*' if la else '',float(H),'*' if ha else ''),'conj',[float(Q(*sp['c1'],sp['d'])),float(Q(*sp['c2'],sp['d']))],'HOLDS' if res['holds'] else 'FAILS','tight',res['tight'], L, H)
     else:
         print(sp['id'],sp['kind'],'word',okw,'a',oka,'num[%.4f,%.4f]'%(min(df),max(df)),'ANALYSIS FAIL',res['why'])
