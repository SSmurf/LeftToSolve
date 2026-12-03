import subprocess,json,time
fut=json.load(open('future.json'))
ids=[i for i,_ in sorted(fut['2'], key=lambda x: min(int(k) for k,_ in x[1]))]
out=open('fut/scan.jsonl','a')
done=set()
try:
    for l in open('fut/scan.jsonl'): done.update(json.loads(l)['ids'])
except Exception: pass
ids=[i for i in ids if i not in done]
i=0
while i<len(ids):
    chunk=ids[i:i+6]
    q="repo:lefttosolve2/open-math-agents is:pr "+" OR ".join('"%s"'%c for c in chunk)
    r=subprocess.run(["curl","-s","-m","30","-G","https://api.github.com/search/issues","--data-urlencode","q="+q,"--data-urlencode","per_page=100"],capture_output=True,text=True).stdout
    try: d=json.loads(r)
    except Exception: d={}
    if 'items' not in d:
        time.sleep(20); continue
    items=[(it['number'],it['state'],it['user']['login'],it['title'],it['created_at'],bool(it.get('pull_request',{}).get('merged_at'))) for it in d['items']]
    out.write(json.dumps({'ids':chunk,'total':d.get('total_count'),'items':items})+"\n"); out.flush()
    i+=6
    time.sleep(6.5)
