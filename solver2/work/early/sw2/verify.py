import os,re,sys,subprocess,json
sys.argv=[sys.argv[0]]+sys.argv[1:]
steps=sys.argv[1:]
src=open('/tmp/claude-0/sw2/gen2.py').read().split("want=[")[0]
exec(src)
BASE=['decide','aesop','rfl','omega','simp_all','intros;rfl','intros;omega','positivity','intros;simp_all','intros;positivity','norm_num[*] at*','intros;norm_num[*] at*']
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']
os.makedirs('/tmp/claude-0/sw2/v',exist_ok=True)
for st in steps:
    m=re.match(r'(.+\.R\d+)\.H(\d+)$',st); red,k=m.group(1),m.group(2)
    ns='OMA.R_'+mangle(red); H=f'{ns}.H{k}'
    items,ext=chain('R',red); ext=set(ext); ext.discard('Mathlib')
    cands=BASE+[f'intro;{t}' for t in BASE]+[f'unfold {H[4:]};{t}' for t in BASE]+[f'unfold {H};{t}' for t in BASE]
    out=['import Mathlib']+['import '+e for e in sorted(ext)]+['set_option maxHeartbeats 200000','']
    for key,t in items: out.append(f'section\n{t}\nend\n')
    marks=[]
    for i,c in enumerate(cands):
        out.append(f'-- CAND {i}'); marks.append(len('\n'.join(out).split('\n')))
        out.append(f'example : {H} := by {c}')
    out.append('-- FIN')
    fn=f'/tmp/claude-0/sw2/v/{mangle(st)}.lean'
    open(fn,'w').write('\n'.join(out)+'\n')
    fcm=[e for e in sorted(ext) if not e.startswith('Mathlib')]
    if fcm:
        b=subprocess.run(['lake','build']+fcm,cwd=FC,env=env,capture_output=True,text=True,timeout=1500)
        if b.returncode: print(st,'BUILDFAIL',b.stdout[-300:]); continue
    r=subprocess.run(['lake','env','lean','-DmaxErrors=100000',fn],cwd=FC,env=env,capture_output=True,text=True,timeout=900)
    errl={int(x.group(1)) for x in re.finditer(re.escape(fn)+r':(\d+):\d+: error',r.stdout)}
    if 1 in errl: print(st,'IMPORTFAIL'); continue
    good=[c for i,c in enumerate(cands) if (marks[i]+1) not in errl]
    if not good: print(st,'NOCAND'); continue
    best=min(good,key=lambda c:len(c.replace(' ','')))
    pf=f'/home/user/open-math-agents/proofs/{st}.lean'
    open(pf,'w').write(f'import OMAReductions.R_{mangle(red)}\n\ntheorem OMA.solution : {H} := by {best}\n')
    r2=subprocess.run(['python3','/home/user/open-math-agents/tools/prooflen.py',f'{P}/{st}.lean',pf],capture_output=True,text=True)
    if not r2.stdout.startswith('shorter'): print(st,'|',best,'|',r2.stdout.strip(),'| NOTSHORTER',flush=True); os.remove(pf); continue
    e2=dict(env); e2['OMA_FC']=FC
    oj=f'/tmp/claude-0/sw2/v/{mangle(st)}.json'
    subprocess.run(['tools/check.sh',f'proofs/{st}.lean',oj],cwd='/home/user/open-math-agents',env=e2,capture_output=True,text=True,timeout=2400)
    try: v=json.load(open(oj)).get('verdict')
    except Exception as ex: v='noverdict'
    print(st,'|',best,'|',r2.stdout.strip(),'|',v,flush=True)
