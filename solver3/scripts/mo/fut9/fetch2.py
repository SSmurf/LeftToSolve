import json,subprocess,os,hashlib
from concurrent.futures import ThreadPoolExecutor
rejpr={}
for f in ['rej_all.json','rej_oeis.json','rej_pool2.json','rej_new.json','rej_new3.json','rej_new4.json','rej_new5.json','rej_new6.json','rej_new7.json','rej_new8.json','rej_new9.json']:
    for a,v in json.load(open(f)).items():
        for s in v: rejpr[s['pr']]=(s.get('reason') or '')[:60]
jobs=[]
for l in open('fut9/scan.jsonl'):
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
        out='fut9/st2/%s.%d.%s'%(i,n,kind)
        if kind=='proofs': out='/dev/null'
        import time
        for _try in range(8):
            r=subprocess.run(['curl','-s','-m','30','-w','%{http_code}','-o',out,url],capture_output=True,text=True).stdout.strip()
            if r in ('200','404'): break
            time.sleep(15)
        else: r='ERR'
        time.sleep(0.4)
        if kind=='statements':
            if r=='200': res[kind]=hashlib.sha1(open(out,'rb').read()).hexdigest()[:10]
            else:
                if os.path.exists(out): os.remove(out)
                res[kind]=None
        else: res[kind]=(r=='200') if r!='ERR' else 'ERR'
    return (i,n,u,at,title,res['statements'],res['proofs'],rejpr.get(n))
with ThreadPoolExecutor(2) as ex: rows=list(ex.map(get,jobs))
json.dump(rows,open('fut9/prs.json','w'))
print(len(rows))
# good: id has a non-rejected statement PR and no non-rejected proof PR
by={}
for r in rows: by.setdefault(r[0],[]).append(r)
good=[]
for i,rs in by.items():
    st=[r for r in rs if r[5] and not r[6] and r[7] is None]
    liveproof=[r for r in rs if r[6] and r[7] is None]
    if st and not liveproof:
        s=min(st,key=lambda r:r[1])
        os.system('cp fut9/st2/%s.%d.statements fut9/g/%s.lean'%(i,s[1],i))
        good.append((s[1],i,s[2],s[3],[r[1] for r in rs if r[6]]))
good.sort()
json.dump(good,open('fut9/good.json','w'))
print(len(by),len(good))
import collections
print(collections.Counter((bool(r[5]),bool(r[6]),r[7] is None) for r in rows))
print('ERR' in open('fut9/prs.json').read())
