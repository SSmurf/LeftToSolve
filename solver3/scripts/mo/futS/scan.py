import subprocess,json,time
d0=json.load(open('futS/new_mine.json'))
ids=sorted(d0['mine'], key=lambda i: min((p or 0) for p,_,_ in d0['mine'][i]))
done=set()
try:
    for l in open('futS/scan.jsonl'): done.update(json.loads(l)['ids'])
except Exception: pass
out=open('futS/scan.jsonl','a')
ids=[i for i in ids if i not in done]
i=0; fails=0
while i<len(ids) and fails<40:
    chunk=ids[i:i+6]
    q="repo:lefttosolve2/open-math-agents is:pr "+" OR ".join('"%s"'%c for c in chunk)
    r=subprocess.run(["curl","-s","-m","30","-G","https://api.github.com/search/issues","--data-urlencode","q="+q,"--data-urlencode","per_page=100"],capture_output=True,text=True).stdout
    try: d=json.loads(r)
    except Exception: d={}
    if 'items' not in d:
        fails+=1; time.sleep(20); continue
    items=[(it['number'],it['state'],it['user']['login'],it['title'],it['created_at'],bool(it.get('pull_request',{}).get('merged_at'))) for it in d['items']]
    out.write(json.dumps({'ids':chunk,'total':d.get('total_count'),'items':items})+"\n"); out.flush()
    i+=6
    time.sleep(6.5)
print('done',i,len(ids),fails)
