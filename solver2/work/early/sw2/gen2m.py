import os,re,sys,json,bisect
sys.path.insert(0,'/home/user/open-math-agents/tools')
from prooflen import length
P='/home/user/full/proofs'; R='/home/user/full/reductions'; S='/home/user/full/statements'
FC='/home/user/open-math-agents/.oma/formal-conjectures'
TAC='''(first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)'''
def mangle(x): return re.sub(r'[^A-Za-z0-9]','_',x)
redmap={mangle(f[:-5]):f[:-5] for f in sorted(os.listdir(R),reverse=True) if f.endswith('.lean')}
stmap={mangle(f[:-5]):f[:-5] for f in sorted(os.listdir(S),reverse=True) if f.endswith('.lean')}
def premain(src):
    lines=[l for l in src.split('\n') if not l.startswith('import ')]
    cut=None
    for i,l in enumerate(lines):
        if re.match(r'\s*(private |protected )?(theorem|lemma) main\b',l): cut=i; break
    if cut is None: return None
    head=lines[:cut]
    while head and (head[-1].strip()=='' or re.match(r'\s*(open .* in|set_option .* in|@\[.*\]|omit .* in)\s*$',head[-1])): head.pop()
    txt='\n'.join(head)
    j=txt.rfind('/--')
    if j>=0 and txt.find('-/',j)>=0 and txt[txt.find('-/',j)+2:].strip()=='' : txt=txt[:j]
    return txt+'\n'+closers(txt)
def closers(txt):
    stack=[]
    for l in txt.split('\n'):
        m=re.match(r'\s*(namespace|section)\b\s*(\S*)',l)
        if m: stack.append(m.group(2)); continue
        m=re.match(r'\s*end\b\s*(\S*)\s*$',l)
        if m and stack: stack.pop()
    return '\n'.join('end '+s for s in reversed(stack))
def imports(src): return [l.strip()[7:].strip() for l in src.split('\n') if l.startswith('import ')]
cache={}
def chain(kind,name):
    """returns (ordered list of (key,text)), set of external imports) or None"""
    key=(kind,name)
    if key in cache: return cache[key]
    path=f'{R}/{name}.lean' if kind=='R' else f'{S}/{name}.lean'
    src=open(path).read()
    items=[]; ext=set(); ok=True
    for imp in imports(src):
        if imp.startswith('OMAReductions.R_'):
            n=redmap.get(imp[len('OMAReductions.R_'):])
            if n is None: ok=False; break
            c=chain('R',n)
        elif imp.startswith('OMAStatements.S_'):
            n=stmap.get(imp[len('OMAStatements.S_'):])
            if n is None: ok=False; break
            c=chain('S',n)
        else:
            ext.add(imp); continue
        if c is None: ok=False; break
        for it in c[0]:
            if it not in items: items.append(it)
        ext|=c[1]
    if ok:
        if kind=='R':
            t=premain(src)
            if t is None: ok=False
        else:
            t='\n'.join(l for l in src.split('\n') if not l.startswith('import '))
            t=t+'\n'+closers(t)
    if not ok: cache[key]=None; return None
    res=(items+[(key,t)],ext); cache[key]=res; return res
want=[l.strip() for l in open(sys.argv[1]) if l.strip()]
groups={}
for f in os.listdir(P):
    m=re.match(r'(.+\.R\d+)\.H(\d+)\.lean$',f)
    if not m: continue
    red,k=m.group(1),int(m.group(2))
    groups.setdefault(red,[]).append(k)
blocks=[]; fcblocks=[]; skipped=0; extall={}
for red in want:
    c=chain('R',red)
    if c is None: skipped+=1; continue
    items,ext=c
    if sum(len(t) for _,t in items)>60000: skipped+=1; continue
    ns='OMA.R_'+mangle(red)
    ex='\n'.join(f'-- STEP {red}.H{k}\nexample : {ns}.H{k} := by\n  unfold {ns}.H{k}\n  {TAC}\n-- ENDSTEP {red}.H{k}' for k in sorted(groups[red]))
    (blocks if all(e.startswith('Mathlib') for e in ext) else fcblocks).append((red,items,ext,ex))
    for e in ext: extall[e]=extall.get(e,0)+1
open('fcwant.txt','w').write('\n'.join(b[0] for b in fcblocks)) if False else None
print('fcblocks',len(fcblocks)); print('blocks',len(blocks),'skipped',skipped,'ext modules',len(extall))
json.dump(sorted(extall),open('ext.json','w'))
# group blocks by root (first item) so shared ancestors are emitted once
blocks.sort(key=lambda b:(b[1][0][0],b[0]))
n=0; i=0; PER=int(sys.argv[2]) if len(sys.argv)>2 else 15
while i<len(blocks):
    part=blocks[i:i+PER]; i+=PER
    ext=set(); 
    for b in part: ext|=b[2]
    ext.discard('Mathlib')
    out=['import Mathlib']+['import '+e for e in sorted(ext)]+['set_option maxHeartbeats 40000','']
    seen=set()
    for red,items,_,ex in part:
        for key,t in items[:-1]:
            if key in seen: continue
            seen.add(key)
            out.append(f'-- ANC {key[0]} {key[1]}\nsection\n{t}\nend\n')
        key,t=items[-1]
        if key in seen:
            out.append(f'-- BEGIN {red}\n\n{ex}\n-- END {red}\n')
        else:
            seen.add(key)
            out.append(f'-- BEGIN {red}\nsection\n{t}\nend\n{ex}\n-- END {red}\n')
    open(f'/tmp/claude-0/sw2/m{n:03d}.lean','w').write('\n'.join(out)); n+=1
print('files',n)
