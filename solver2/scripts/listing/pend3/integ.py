import json,subprocess,os
cl=json.load(open('class.json'))
gp='/tmp/claude-0/pend/good.json'; cp='/tmp/claude-0/pend/cands.json'
good=json.load(open(gp)); cands=json.load(open(cp))
have={g[0] for g in good}
try: meta=json.load(open('meta.json'))
except Exception: meta={}
n=0
for i,v in cl.items():
    if i in have: continue
    st=sorted([x for x in v['st'] if x[3] is None], key=lambda x:x[2])
    prlive=[x for x in v['pr'] if x[3] is None]
    if not st or prlive: continue
    ok=False
    for s in st:
        r=subprocess.run(f'cd /home/user/shallow && timeout 60 git fetch -q --depth 1 origin pull/{s[0]}/head && git show FETCH_HEAD:statements/{i}.lean',shell=True,capture_output=True,text=True)
        if r.returncode==0 and r.stdout.strip():
            open(f'/tmp/claude-0/pend/st/{i}.lean','w').write(r.stdout); ok=True; break
    if not ok: print('FAIL',i); continue
    good.append([i,s[0],s[1],s[2],True,None]); cands.append([i,[[x[0],x[1],x[2]] for x in st],[x[0] for x in v['pr']]])
    meta[i]={'st':s[0],'stauthor':s[1],'proofauthors':sorted({x[1] for x in v['pr']}),'lines':len(r.stdout.splitlines())}
    n+=1
json.dump(good,open(gp,'w')); json.dump(cands,open(cp,'w')); json.dump(meta,open('meta.json','w'))
print('added',n,'total meta',len(meta))
