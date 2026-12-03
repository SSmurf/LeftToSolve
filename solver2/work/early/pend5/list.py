import json,subprocess,urllib.parse,time,re
allx=[]
for p in range(1,8):
    q=urllib.parse.quote('repo:lefttosolve2/open-math-agents is:pr is:open statement in:title')
    u="https://api.github.com/search/issues?q="+q+f"&per_page=100&sort=created&order=asc&page={p}"
    d={}
    for _ in range(6):
        try: d=json.loads(subprocess.run(['curl','-s','-m','30',u],capture_output=True,text=True).stdout or '{}')
        except Exception: d={}
        if 'items' in d: break
        time.sleep(25)
    its=d.get('items',[])
    allx+=[(x['number'],x['user']['login'],x['created_at'],x['title']) for x in its]
    print(p,len(its),flush=True)
    if len(its)<100: break
    time.sleep(7)
json.dump(allx,open('stprs.json','w'))
