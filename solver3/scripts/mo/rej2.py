import json,subprocess,time,sys
by=json.load(open('oeis_by_author.json'))
auth=[a for a in by if a and a!='None']
try: out=json.load(open('rej_oeis.json'))
except Exception: out={}
for a in auth:
    if a in out: continue
    url='/api/pending?handle=%s&view=open-rejections'%a; subs=[]; n=0
    while url and n<60:
        r=subprocess.run(['curl','-s','-m','40','https://lefttosolve.com'+url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: time.sleep(3); n+=1; continue
        subs+=d.get('submissions',[]); url=d.get('next'); n+=1; time.sleep(0.15)
    out[a]=subs
    json.dump(out,open('rej_oeis.json','w'))
    print(a,len(subs),flush=True)
