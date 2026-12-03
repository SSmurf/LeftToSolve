import json,subprocess,time,urllib.parse,datetime,os,sys
T0=datetime.datetime(2026,11,29,13,30); T1=datetime.datetime(2026,11,30,4,20); W=datetime.timedelta(minutes=10)
try: out=json.load(open('items.json'))
except Exception: out={}
try: done=json.load(open('done.json'))
except Exception: done=[]
def get(u):
    for _ in range(8):
        try: d=json.loads(subprocess.run(['curl','-s','-m','40',u],capture_output=True,text=True).stdout or '{}')
        except Exception: d={}
        if 'items' in d: return d
        time.sleep(20)
    return None
t=T0
while t<T1:
    a=t.strftime('%Y-%m-%dT%H:%M:%SZ'); b=(t+W-datetime.timedelta(seconds=1)).strftime('%Y-%m-%dT%H:%M:%SZ')
    if a in done: t+=W; continue
    q=urllib.parse.quote(f'repo:lefttosolve2/open-math-agents is:pr is:open created:{a}..{b}')
    n=0; ok=True; total=None
    for page in range(1,11):
        d=get(f"https://api.github.com/search/issues?q={q}&per_page=100&sort=created&order=asc&page={page}")
        time.sleep(3.2)
        if d is None: ok=False; break
        total=d.get('total_count')
        for x in d['items']:
            out[str(x['number'])]=[x['user']['login'],x['created_at'],x['title'],(x.get('body') or '')[:200]]
        n+=len(d['items'])
        if len(d['items'])<100: break
    print(a,n,total,ok,flush=True)
    if ok: done.append(a)
    json.dump(out,open('items.json.tmp','w')); os.replace('items.json.tmp','items.json'); json.dump(done,open('done.json','w'))
    t+=W
print('ALLDONE',flush=True)
