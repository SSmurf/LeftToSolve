import os,re,sys
sys.path.insert(0,'/home/user/open-math-agents/tools')
from prooflen import length
S='/home/user/full/statements'; P='/home/user/full/proofs'
TAC='''(first
    | decide +kernel
    | (intros; norm_num)
    | (intros; simp)
    | (intros; constructor <;> decide)
    | (intros; positivity)
    | (intros; simp; omega)
    | (intros; ring_nf)
    | (intros; linarith)
    )'''
ids=[]
for f in sorted(os.listdir(P)):
    m=re.match(r'oeis-a(\d+)\.lean$',f)
    if not m or int(m.group(1))%3!=1: continue
    i=f[:-5]
    if not os.path.exists(f'{S}/{i}.lean'): continue
    mine=len(re.sub(r'\s','',f'import OMAStatements.S_{i.replace("-","_")} theorem OMA.solution : type_of% @OMA.S_{i.replace("-","_")}.main := by decide'))
    L=length(f'{P}/{f}')
    if L-mine<25 or mine>0.95*L: continue
    ids.append(i)
print(len(ids))
chunk=[];k=0
def flush():
    global chunk,k
    if not chunk: return
    open(f'/tmp/claude-0/auto7/c{k:02d}.lean','w').write('import Mathlib\nset_option maxHeartbeats 40000\n\n'+'\n'.join(chunk)); k+=1; chunk=[]
for i in ids:
    src=open(f'{S}/{i}.lean').read()
    src='\n'.join(l for l in src.split('\n') if not l.startswith('import '))
    j=src.rfind('sorry')
    if j<0: continue
    src=src[:j]+TAC+src[j+5:]
    chunk.append(f'-- BEGIN {i}\n{src}\n-- END {i}\n')
    if len(chunk)==100: flush()
flush(); print(k)
