import json,subprocess,time,sys
ids=[l.split()[1] for l in open('/tmp/claude-0/pend/staged.txt')]
try: out=json.load(open('status.json'))
except Exception: out={}
for i in ids:
    if i in out: continue
    r=subprocess.run(['curl','-s','-m','30','-w','\n%{http_code}','https://lefttosolve.com/api/problems/'+i],capture_output=True,text=True).stdout
    body,_,code=r.rpartition('\n')
    try:
        d=json.loads(body); s=d.get('solution')
        out[i]={'code':code,'points':d.get('points'),'kind':d.get('kind'),'sol':(None if not s else [s.get('handle'),s.get('pr_url','').split('/')[-1],s.get('created_at'),s.get('polarity')])}
    except Exception:
        out[i]={'code':code,'err':body[:80]}
    json.dump(out,open('status.json','w')); print(i,out[i],flush=True); time.sleep(1.5)
print('ALLDONE',flush=True)
