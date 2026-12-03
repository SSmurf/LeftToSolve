import json,subprocess,os,sys,time
from concurrent.futures import ThreadPoolExecutor
mine=json.load(open('unf_mine.json'))
F=('Number Theory','Combinatorics','Real Functions','Uncategorised','Convex & Discrete Geometry','Approximation','Geometry')
ids=[r['id'] for r in mine if r['id'].startswith(('mo','mse')) and r['fields'] and r['fields'][0] in F]
os.makedirs('q',exist_ok=True)
def get(i):
    p='q/%s.json'%i
    if os.path.exists(p) and os.path.getsize(p)>50: return
    for _ in range(3):
        r=subprocess.run(['curl','-s','-m','40','https://lefttosolve.com/api/problems/'+i],capture_output=True,text=True).stdout
        try:
            json.loads(r); open(p,'w').write(r); return
        except Exception: time.sleep(5)
with ThreadPoolExecutor(3) as ex: list(ex.map(get,ids))
print('done',len(ids))
