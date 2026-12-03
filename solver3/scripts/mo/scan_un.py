import subprocess,json,time
ids=[l.strip() for l in open('ids_un.txt') if l.strip()]
out=open('scan_un.jsonl','a')
i=0
base="repo:lefttosolve2/open-math-agents is:pr "
while i<len(ids):
    chunk=[];j=i
    while j<len(ids) and len(chunk)<5:
        q=base+" OR ".join('"%s"'%x for x in chunk+[ids[j]])
        if len(q)>250 and chunk: break
        chunk.append(ids[j]); j+=1
    q=base+" OR ".join('"%s"'%x for x in chunk)
    r=subprocess.run(["curl","-s","-m","30","-G","https://api.github.com/search/issues","--data-urlencode","q="+q,"--data-urlencode","per_page=100"],capture_output=True,text=True).stdout
    try: d=json.loads(r)
    except Exception: d={}
    if 'items' not in d:
        time.sleep(30); continue
    items=[(it['number'],it['state'],it['user']['login'],it['title'],it['created_at'],bool(it.get('pull_request',{}).get('merged_at'))) for it in d['items']]
    out.write(json.dumps({'ids':chunk,'total':d.get('total_count'),'items':items})+"\n"); out.flush()
    i=j
    time.sleep(6.5)
print('done')
