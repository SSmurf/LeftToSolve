import json,subprocess,time
old={}
for f in ['rej_all.json','rej_oeis.json','rej_pool2.json','rej_new.json','rej_new3.json','rej_new4.json','rej_new5.json','rej_new6.json','rej_new7.json','rej_new8.json']:
    for a,v in json.load(open(f)).items():
        old.setdefault(a,set()).update(s['pr'] for s in v)
try: out=json.load(open('rej_new9.json'))
except Exception: out={}
for a in sorted(old):
    if a in out: continue
    url='/api/pending?handle=%s&view=open-rejections'%a; subs=[]; n=0; stop=False
    while url and n<40 and not stop:
        r=subprocess.run(['curl','-s','-m','40','https://lefttosolve.com'+url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: time.sleep(3); n+=1; continue
        page=d.get('submissions',[])
        new=[s for s in page if s['pr'] not in old[a]]
        subs+=new
        if len(new)<len(page)/2: stop=True
        url=d.get('next'); n+=1; time.sleep(0.15)
    out[a]=subs
    json.dump(out,open('rej_new9.json','w'))
print(len(out), sum(len(v) for v in out.values()))
