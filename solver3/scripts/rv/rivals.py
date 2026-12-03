import json,subprocess,time,sys,urllib.parse
ids=[l.split()[1] for l in open(sys.argv[1])]
out=open(sys.argv[2],'a')
for i in range(0,len(ids),6):
    chunk=ids[i:i+6]
    q='repo:lefttosolve2/open-math-agents is:pr '+' OR '.join(chunk)
    for attempt in range(5):
        r=subprocess.run(['curl','-s','-m','30','-G','https://api.github.com/search/issues','--data-urlencode','q='+q,'--data-urlencode','per_page=100'],capture_output=True,text=True)
        try: d=json.loads(r.stdout)
        except Exception: d={}
        if 'items' in d: break
        time.sleep(30)
    titles=[(it['title'],it['state'],it['user']['login'],it['number']) for it in d.get('items',[])]
    for c in chunk:
        hits=[t for t in titles if c in t[0]]
        out.write(json.dumps({'id':c,'hits':hits,'total':d.get('total_count')})+'\n'); out.flush()
    time.sleep(6.5)
