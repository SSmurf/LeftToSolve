import json,subprocess,os,hashlib
from concurrent.futures import ThreadPoolExecutor
rejpr={}
for f in ['rej_all.json','rej_oeis.json','rej_pool2.json']:
    for a,v in json.load(open(f)).items():
        for s in v: rejpr[s['pr']]=(s.get('reason') or '')[:60]
os.makedirs('fut/st2',exist_ok=True)
jobs=[]
for l in open('fut/scan.jsonl'):
    d=json.loads(l)
    for i in d['ids']:
        for it in d['items']:
            t=it[3].replace('statement:','').strip().split(':')[0].split()
            if t and t[0]==i and it[1]=='open': jobs.append((i,it[0],it[2],it[4][11:16],it[3]))
def get(j):
    i,n,u,at,title=j
    res={}
    for kind in ('statements','proofs'):
        url='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/refs/pull/%d/head/%s/%s.lean'%(n,kind,i)
        out='fut/st2/%s.%d.%s'%(i,n,kind)
        r=subprocess.run(['curl','-s','-m','30','-w','%{http_code}','-o',out,url],capture_output=True,text=True).stdout.strip()
        if r=='200':
            res[kind]=hashlib.sha1(open(out,'rb').read()).hexdigest()[:10]
        else:
            if os.path.exists(out): os.remove(out)
            res[kind]=None
        if kind=='proofs' and os.path.exists(out): os.remove(out)   # never keep rival proofs
    return (i,n,u,at,title,res['statements'],res['proofs'] is not None,rejpr.get(n))
with ThreadPoolExecutor(8) as ex: rows=list(ex.map(get,jobs))
json.dump(rows,open('fut/prs.json','w'))
print(len(rows))
