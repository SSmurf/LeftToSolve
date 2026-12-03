import json,subprocess,time
auth=json.load(open('auth.json'))
out={}
for a in auth:
    url='/api/pending?handle=%s&view=open-rejections'%a; subs=[]; n=0
    while url and n<40:
        r=subprocess.run(['curl','-s','-m','40','https://lefttosolve.com'+url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: time.sleep(3); n+=1; continue
        subs+=d.get('submissions',[]); url=d.get('next'); n+=1; time.sleep(0.2)
    out[a]=subs
json.dump(out,open('rej_all.json','w'))
mine=set(open('ids.txt').read().split()[:822])
dead={}
for a,subs in out.items():
    for s in subs:
        if s['id'] in mine and s['id'] in auth[a]:
            dead.setdefault(s['id'],[]).append((a,s['pr'],s['at'],s.get('reason','')[:150]))
json.dump(dead,open('dead.json','w'))
print(len(dead))
for k,v in sorted(dead.items()): print(k,v)
