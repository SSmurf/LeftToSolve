import json,subprocess,time,sys,collections
mine={l.strip() for l in open('/tmp/claude-0/sw2/mine.txt')}
authors=collections.Counter()
for pfx in ['mo','mse','arxiv','wp','opg','wpc']:
    try: o=json.load(open(f'/tmp/claude-0/opr/openprs_{pfx}.json'))
    except Exception: continue
    for t,v in o.items():
        if t in mine:
            for n,login,cr in v: authors[login]+=1
out={}
for a,_ in authors.most_common():
    url=f"https://lefttosolve.com/api/pending?handle={a}&view=open-rejections"; rows=[]; pages=0
    while url and pages<40:
        r=subprocess.run(['curl','-s','-m','40',url],capture_output=True,text=True).stdout
        try: d=json.loads(r)
        except Exception: print('ERR',a,r[:100],flush=True); break
        key=[k for k in d if isinstance(d[k],list)]
        for k in key: rows+=d[k]
        nx=d.get('next'); url=('https://lefttosolve.com'+nx if nx and nx.startswith('/') else nx); pages+=1
        time.sleep(2.5)
    out[a]=rows; print(a,len(rows),pages,flush=True)
    json.dump(out,open('rej.json','w'))
print('ALLDONE')
