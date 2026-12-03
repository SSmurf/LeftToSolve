import json,subprocess,sys
rows=[json.loads(l) for l in open(sys.argv[1])]
cache={}
def pend(h):
    if h in cache: return cache[h]
    res={}
    for v in ['','&view=open-rejections']:
        r=subprocess.run(['curl','-s','-m','30',f'https://lefttosolve.com/api/pending?handle={h}{v}'],capture_output=True,text=True)
        try: d=json.loads(r.stdout)
        except Exception: continue
        for it in d.get('submissions',[]):
            res.setdefault(it['pr'],it['state'])
    cache[h]=res; return res
out=[]
for x in rows:
    openp=[h for h in x['hits'] if h[1]=='open']
    st=[]
    for t,s,u,num in openp:
        st.append((num,u,pend(u).get(num,'?')))
    free = all(s=='rejected' for _,_,s in st)
    print(('FREE ' if free else 'TAKEN'), x['id'], st)
