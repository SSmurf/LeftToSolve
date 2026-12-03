import json,subprocess,time,sys,re
from datetime import datetime,timedelta
t0=datetime.fromisoformat(sys.argv[1]); t1=datetime.fromisoformat(sys.argv[2]); step=int(sys.argv[3])
out=[]
t=t0
def get(q,page):
    for a in range(6):
        r=subprocess.run(['curl','-s','https://api.github.com/search/issues?q='+q+'&per_page=100&page=%d'%page],capture_output=True,text=True).stdout
        try:
            d=json.loads(r)
            if 'items' in d: return d
        except Exception: pass
        time.sleep(15)
    return {'items':[],'total_count':0}
while t<t1:
    u=t+timedelta(minutes=step)
    q='repo:lefttosolve2/open-math-agents+is:pr+created:%s..%s'%(t.strftime('%Y-%m-%dT%H:%M:%SZ'),(u-timedelta(seconds=1)).strftime('%Y-%m-%dT%H:%M:%SZ'))
    page=1
    while True:
        d=get(q,page)
        for x in d['items']:
            out.append((x['number'],x['state'],x['user']['login'],x['created_at'][11:19],(x.get('closed_at') or '')[5:16],x['title'][:80]))
        tc=d.get('total_count',0)
        print(t.strftime('%H:%M'),'page',page,'total',tc,len(d['items']),file=sys.stderr)
        time.sleep(6.5)
        if page*100>=min(tc,1000) or not d['items']: break
        page+=1
    t=u
json.dump(out,open(sys.argv[4],'w'))
print(len(out))
