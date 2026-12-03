import os,re,sys,json
sys.path.insert(0,'/home/user/open-math-agents/tools')
from prooflen import length
P='/home/user/full/proofs'; R='/home/user/full/reductions'
TAC='''(first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)'''
def mangle(x): return re.sub(r'[^A-Za-z0-9]','_',x)
groups={}
for f in os.listdir(P):
    m=re.match(r'(.+\.R\d+)\.H(\d+)\.lean$',f)
    if not m: continue
    red,k=m.group(1),int(m.group(2))
    rp=f'{R}/{red}.lean'
    if not os.path.exists(rp): continue
    if os.path.getsize(rp)>8000: continue
    L=length(f'{P}/{f}')
    ns='OMA.R_'+mangle(red)
    mine=len(f'importOMAReductions.R_{mangle(red)}theoremOMA.solution:{ns}.H{k}:=bydecide')
    if L-mine<25 or mine>0.95*L: continue
    groups.setdefault(red,[]).append((k,L))
print('reductions',len(groups),'steps',sum(len(v) for v in groups.values()))
blocks=[];skipped=0
for red,ks in sorted(groups.items()):
    src=open(f'{R}/{red}.lean').read()
    imps=[l.strip() for l in src.split('\n') if l.startswith('import ')]
    lines=[l for l in src.split('\n') if not l.startswith('import ')]
    cut=None
    for i,l in enumerate(lines):
        if re.match(r'\s*(private |protected )?(theorem|lemma) main\b',l): cut=i; break
    if cut is None: skipped+=1; continue
    head=lines[:cut]
    # drop trailing docstring / modifiers before main
    while head and (head[-1].strip()=='' or re.match(r'\s*(open .* in|set_option .* in|@\[.*\]|omit .* in)\s*$',head[-1])): head.pop()
    txt='\n'.join(head)
    # dangling docstring at the end
    j=txt.rfind('/--'); 
    if j>=0 and txt.find('-/',j)>=0 and txt[txt.find('-/',j)+2:].strip()=='' : txt=txt[:j]
    # close open namespaces/sections
    stack=[]
    for l in txt.split('\n'):
        m=re.match(r'\s*(namespace|section)\b\s*(\S*)',l)
        if m: stack.append(m.group(2)); continue
        m=re.match(r'\s*end\b\s*(\S*)\s*$',l)
        if m and stack: stack.pop()
    closers='\n'.join('end '+s for s in reversed(stack))
    ns='OMA.R_'+mangle(red)
    ex='\n'.join(f'-- STEP {red}.H{k}\nexample : {ns}.H{k} := by\n  unfold {ns}.H{k}\n  {TAC}\n-- ENDSTEP {red}.H{k}' for k,_ in sorted(ks))
    blocks.append(f'-- BEGIN {red}\n{txt}\n{closers}\n{ex}\n-- END {red}\n')
print('blocks',len(blocks),'skipped',skipped)
n=0
for i in range(0,len(blocks),30):
    open(f'/tmp/claude-0/sw1/c{n:03d}.lean','w').write('import Mathlib\nset_option maxHeartbeats 40000\n\n'+'\n'.join(blocks[i:i+30])); n+=1
print('files',n)
