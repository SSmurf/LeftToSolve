import os,re,sys,json
sys.path.insert(0,'/home/user/open-math-agents/tools')
from prooflen import length
P='/home/user/full/proofs'
L={}
for f in os.listdir(P):
    if not f.endswith('.lean') or re.search(r'\.R\d+\.H\d+\.lean$',f): continue
    L[f[:-5]]=length(f'{P}/{f}')
json.dump(L,open('lens.json','w'))
v=sorted(L.values())
import statistics
print(len(v),v[0],v[len(v)//10],v[len(v)//4],v[len(v)//2],v[3*len(v)//4],v[9*len(v)//10],v[-1])
from collections import Counter
c=Counter(k.split('-')[0] for k in L)
print(c)
