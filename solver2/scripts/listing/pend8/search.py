import json,subprocess,time,urllib.parse
new=json.load(open('new.json'))
try: out=json.load(open('found.json'))
except Exception: out={}
PRI={'DanielZagaynov':0,'Genbox':0,'ChaloupeMusic':0,'qdrs':0,'zarnab222-dev':3,'julianibarz':1,'SulkBash':4,'mjkang-estrella':1,'max-otc':1,'caa1982':3,'dogaozden':3,'yhay81':4,'xor2k':5,'marcusbuffett':6}
for i in sorted(new, key=lambda k:(PRI.get(new[k][0][0],2),new[k][0][2])):
    if i in out: continue
    q=urllib.parse.quote(f'repo:lefttosolve2/open-math-agents is:pr is:open "{i}" in:title')
    u="https://api.github.com/search/issues?q="+q+"&per_page=100"
    d={}
    for _ in range(6):
        try: d=json.loads(subprocess.run(['curl','-s','-m','30',u],capture_output=True,text=True).stdout or '{}')
        except Exception: d={}
        if 'items' in d: break
        time.sleep(25)
    if 'items' not in d: print('FAIL',i,str(d)[:120],flush=True); continue
    out[i]=[(x['number'],x['user']['login'],x['created_at'],x['title']) for x in d['items']]
    json.dump(out,open('found.json','w')); print(i,len(out[i]),flush=True); time.sleep(6.5)
print('ALLDONE',flush=True)
