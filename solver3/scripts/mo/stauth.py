import json,subprocess,time,collections,glob,sys
good=json.load(open('fut/good.json'))
auth=collections.Counter()
for i,e in good.items():
    for s in e['st']: auth[s[1]]+=1
for f in glob.glob('fut*/prs.json'):
    for r in json.load(open(f)):
        if r[5]: auth[r[2]]+=1
handles=[a for a,_ in auth.most_common()]
try: out=json.load(open('futS/pending.json'))
except Exception: out={}
states=collections.Counter()
for a in handles:
    if a in out: continue
    url='/api/pending?handle=%s'%a; subs=[]; n=0; stop=False
    while url and n<60 and not stop:
        r=subprocess.run(['curl','-s','-m','40','https://lefttosolve.com'+url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: time.sleep(3); n+=1; continue
        page=d.get('submissions',[])
        for s in page:
            states[s.get('state')]+=1
            if s.get('state') not in ('accepted','rejected'): subs.append(s)
        if page and all((s.get('at') or '9')<'2026-11-29T12:30' for s in page): stop=True
        url=d.get('next'); n+=1; time.sleep(0.15)
    out[a]=subs
    json.dump(out,open('futS/pending.json','w'))
print(len(out), sum(len(v) for v in out.values()), states.most_common())
