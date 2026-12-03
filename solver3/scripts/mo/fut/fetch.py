import json,subprocess,os,time
rejpr=set()
for f in ['rej_all.json','rej_oeis.json','rej_pool2.json']:
    for a,v in json.load(open(f)).items():
        for s in v: rejpr.add(s['pr'])
os.makedirs('fut/st',exist_ok=True)
meta={}
try: meta=json.load(open('fut/meta.json'))
except Exception: pass
for l in open('fut/scan.jsonl'):
    d=json.loads(l)
    for i in d['ids']:
        if i in meta: continue
        prs=sorted([it for it in d['items'] if it[3].replace('statement:','').strip().split(':')[0].split()[0]==i and it[1]=='open'])
        found=None
        for it in prs:
            n=it[0]
            url='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/refs/pull/%d/head/statements/%s.lean'%(n,i)
            r=subprocess.run(['curl','-s','-m','30','-w','%{http_code}','-o','fut/st/%s.lean.tmp'%i,url],capture_output=True,text=True).stdout
            if r.strip()=='200':
                os.rename('fut/st/%s.lean.tmp'%i,'fut/st/%s.lean'%i); found=it; break
        others=[(it[0],it[2],it[4][11:16],it[0] in rejpr) for it in prs]
        meta[i]={'stpr':found,'prs':others}
        json.dump(meta,open('fut/meta.json','w'))
print(len(meta), sum(1 for v in meta.values() if v['stpr']))
