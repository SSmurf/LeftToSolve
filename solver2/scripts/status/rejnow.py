import json,subprocess,time,collections
ready=[l.split(' | ')[0] for l in open('/mnt/project-files/lefttosolve/solver2/open_ready.txt') if ' | ' in l]
rej={}
for d in ['pend2','pend3','pend4','pend6','pend7']:
    try:
        r=json.load(open(f'/tmp/claude-0/{d}/rejected.json'))
        for k,v in r.items(): rej.setdefault(k,[]).extend(v)
    except Exception as e: pass
authors=collections.Counter(x[1] for i in ready for x in {(y[0],y[1]) for y in rej.get(i,[])})
print(authors.most_common())
now={}
for a in authors:
    url=f"https://lefttosolve.com/api/pending?handle={a}&view=open-rejections"; pages=0
    while url and pages<60:
        r=subprocess.run(['curl','-s','-m','40',url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: print('ERR',a,r[:100]); break
        for k in d:
            if isinstance(d[k],list):
                for x in d[k]:
                    if x.get('id') in ready: now.setdefault(x['id'],[]).append((a,x.get('pr'),x.get('at'),x.get('reason','')[:60]))
        nx=d.get('next'); url=('https://lefttosolve.com'+nx if nx and nx.startswith('/') else nx); pages+=1; time.sleep(1.5)
    print(a,pages,len(now),flush=True)
json.dump(now,open('rejnow.json','w'))
print('still rejected now:',len(now),'of',len(ready))
print(collections.Counter(v[0][3] for v in now.values()).most_common(5))
print('not in any open-rejection list:',[i for i in ready if i not in now])
