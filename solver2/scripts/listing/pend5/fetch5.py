import json,subprocess,os,sys
ids=json.load(open('ids.json'))
main=set(subprocess.run('cd /home/user/shallow && timeout 120 git fetch -q --depth 1 origin main && git ls-tree --name-only FETCH_HEAD statements/',shell=True,capture_output=True,text=True).stdout.split())
main={m.split('/')[-1][:-5] for m in main}
json.dump(sorted(main),open('main.json','w'))
for i in sys.argv[1:]:
    if i in main: print(i,'IN MAIN'); continue
    if os.path.exists(f'st/{i}.lean'): continue
    ok=False
    for n,login,cr,t in ids[i]:
        r=subprocess.run(f'cd /home/user/shallow && timeout 60 git fetch -q --depth 1 origin pull/{n}/head && git show FETCH_HEAD:statements/{i}.lean',shell=True,capture_output=True,text=True)
        if r.returncode==0 and r.stdout.strip():
            open(f'st/{i}.lean','w').write(r.stdout); ok=True; print(i,n,login,'ok',len(r.stdout.splitlines())); break
    if not ok: print(i,'FAIL')
