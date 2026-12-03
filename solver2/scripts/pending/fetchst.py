import json,subprocess,os
c=json.load(open('cands.json'))
c=[x for x in c if len(x[1])>=1]
c.sort(key=lambda x:x[1][0][0])
log=open('fetch.log','a')
for i,others,rej in c:
    if os.path.exists(f'st/{i}.lean'): continue
    ok=False
    for n,login,cr in others:
        r=subprocess.run(f'cd /home/user/shallow && timeout 60 git fetch -q --depth 1 origin pull/{n}/head && git show FETCH_HEAD:statements/{i}.lean',shell=True,capture_output=True,text=True)
        if r.returncode==0 and r.stdout.strip():
            open(f'st/{i}.lean','w').write(r.stdout); ok=True; print(i,n,login,cr,'ok',file=log,flush=True); break
    if not ok: print(i,others,'FAIL',file=log,flush=True)
print('ALLDONE',file=log,flush=True)
