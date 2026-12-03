import json,subprocess,time,sys
auth=set(a for a in json.load(open('pool_by_author.json')) if a!='None')
for l in open('r2/scan.jsonl'):
    d=json.loads(l)
    for n,state,user,title,at,merged in d['items']:
        if state=='open': auth.add(user)
try: out=json.load(open('rej_pool2.json'))
except Exception: out={}
for a in sorted(auth):
    if a in out: continue
    url='/api/pending?handle=%s&view=open-rejections'%a; subs=[]; n=0
    while url and n<60:
        r=subprocess.run(['curl','-s','-m','40','https://lefttosolve.com'+url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: time.sleep(3); n+=1; continue
        subs+=d.get('submissions',[]); url=d.get('next'); n+=1; time.sleep(0.15)
    out[a]=subs
    json.dump(out,open('rej_pool2.json','w'))
print(len(out))
