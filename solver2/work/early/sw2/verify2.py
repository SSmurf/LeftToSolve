import os,re,sys,subprocess,json
steps=sys.argv[1:]
P='/home/user/full/proofs'; OM='/home/user/open-math-agents'
FC=OM+'/.oma/formal-conjectures'
def mangle(x): return re.sub(r'[^A-Za-z0-9]','_',x)
BASE=['decide','aesop','rfl','omega','simp_all','intros;rfl','intros;omega','positivity','intros;simp_all','intros;positivity','norm_num[*] at*','intros;norm_num[*] at*']
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']; env['OMA_FC']=FC
os.makedirs('/tmp/claude-0/sw2/v',exist_ok=True)
for st in steps:
    m=re.match(r'(.+\.R\d+)\.H(\d+)$',st); red,k=m.group(1),m.group(2)
    mod='OMAReductions.R_'+mangle(red); H=f'OMA.R_{mangle(red)}.H{k}'
    src=f'{OM}/reductions/{red}.lean'; dst=f'{FC}/OMAReductions/R_{mangle(red)}.lean'
    if not os.path.exists(dst): print(st,'NOLIBFILE',flush=True); continue
    b=subprocess.run(['lake','build',mod],cwd=FC,env=env,capture_output=True,text=True,timeout=2400)
    if b.returncode: print(st,'BUILDFAIL',b.stdout[-200:].replace('\n',' '),flush=True); continue
    cands=BASE+[f'intro;{t}' for t in BASE]+[f'unfold {H[4:]};{t}' for t in BASE]+[f'unfold {H};{t}' for t in BASE]
    out=[f'import {mod}','import Mathlib','set_option maxHeartbeats 200000']
    for c in cands: out.append(f'example : {H} := by {c}')
    fn=f'/tmp/claude-0/sw2/v/{mangle(st)}.lean'
    open(fn,'w').write('\n'.join(out)+'\n')
    r=subprocess.run(['lake','env','lean','-DmaxErrors=100000',fn],cwd=FC,env=env,capture_output=True,text=True,timeout=1800)
    errl={int(x.group(1)) for x in re.finditer(re.escape(fn)+r':(\d+):\d+: error',r.stdout)}
    if 1 in errl or 2 in errl or r.returncode not in (0,1): print(st,'TESTFAIL',r.returncode,flush=True); continue
    good=[c for i,c in enumerate(cands) if (i+4) not in errl]
    if not good: print(st,'NOCAND',flush=True); continue
    best=min(good,key=lambda c:len(c.replace(' ','')))
    pf=f'{OM}/proofs/{st}.lean'
    open(pf,'w').write(f'import {mod}\n\ntheorem OMA.solution : {H} := by {best}\n')
    r2=subprocess.run(['python3',OM+'/tools/prooflen.py',f'{P}/{st}.lean',pf],capture_output=True,text=True)
    if not r2.stdout.startswith('shorter'): print(st,'|',best,'|',r2.stdout.strip(),'| NOTSHORTER',flush=True); continue
    oj=f'/tmp/claude-0/sw2/v/{mangle(st)}.json'
    subprocess.run(['tools/check.sh',f'proofs/{st}.lean',oj],cwd=OM,env=env,capture_output=True,text=True,timeout=2400)
    try: v=json.load(open(oj)).get('verdict')
    except Exception as ex: v='noverdict'
    print(st,'|',best,'|',r2.stdout.strip(),'|',v,flush=True)
