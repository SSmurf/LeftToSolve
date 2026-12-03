PFX=__import__("sys").argv[1]
import json,subprocess,time,datetime as dt,sys
def get(q,page):
    u="https://api.github.com/search/issues?q="+q+f"&per_page=100&page={page}"
    for _ in range(5):
        d=json.loads(subprocess.run(['curl','-s','-m','30',u],capture_output=True,text=True).stdout or '{}')
        if 'items' in d: time.sleep(6.5); return d
        time.sleep(20)
    raise SystemExit('fail '+str(d)[:200])
out={}
def win(a,b):
    q="repo:lefttosolve2/open-math-agents+is:pr+is:open+"+PFX+f"+in:title+created:{a.strftime('%Y-%m-%dT%H:%M:%SZ')}..{b.strftime('%Y-%m-%dT%H:%M:%SZ')}"
    d=get(q,1); n=d['total_count']
    if n>950:
        m=a+(b-a)/2; win(a,m); win(m+dt.timedelta(seconds=1),b); return
    items=d['items']; p=2
    while len(items)<n and p<=10:
        items+=get(q,p)['items']; p+=1
    for x in items: out.setdefault(x['title'].strip(),[]).append((x['number'],x['user']['login'],x['created_at']))
    print(a,b,n,len(items),flush=True)
win(dt.datetime(2026,11,20),dt.datetime(2026,11,30))
json.dump(out,open('openprs_'+PFX+'.json','w'))
print('titles',len(out))
