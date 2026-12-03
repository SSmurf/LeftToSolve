import json,subprocess,time,urllib.parse
ids=json.load(open('ids.json')); unk=json.load(open('unk.json'))
try: out=json.load(open('found.json'))
except Exception: out={}
for i in sorted(unk, key=lambda k:ids[k][0][2]):
    if i in out: continue
    q=urllib.parse.quote(f'repo:lefttosolve2/open-math-agents is:pr "{i}" in:title')
    u="https://api.github.com/search/issues?q="+q+"&per_page=100"
    d={}
    for _ in range(6):
        try: d=json.loads(subprocess.run(['curl','-s','-m','30',u],capture_output=True,text=True).stdout or '{}')
        except Exception: d={}
        if 'items' in d: break
        time.sleep(25)
    if 'items' not in d: print('FAIL',i,str(d)[:120],flush=True); continue
    out[i]=[(x['number'],x['user']['login'],x['created_at'],x['title'],x['state']) for x in d['items']]
    json.dump(out,open('found.json','w')); print(i,len(out[i]),flush=True); time.sleep(6.5)
print('ALLDONE',flush=True)
