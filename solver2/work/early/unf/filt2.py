import json,glob,re,sys
items={}
for f in glob.glob('p_*.json'):
    try:
        for i in json.load(open(f))['items']: items[i['id']]=i
    except Exception: pass
op=set()
for p in ['mo','mse']:
    try: op|=set(json.load(open(f'/tmp/claude-0/opr/openprs_{p}.json')).keys())
    except Exception as e: pass
st={l.strip() for l in open('/tmp/claude-0/sw2/st_fresh.txt')}
fields=set(sys.argv[1].split(','))
kw=re.compile(sys.argv[2],re.I)
res=int(sys.argv[5]) if len(sys.argv)>5 else 1
n=0;out=[]
for k,i in sorted(items.items()):
    if not k.startswith(('mo-','mse-')): continue
    if k in st or k in op or i.get('claimed'): continue
    if int(re.findall(r'\d+',k)[-1])%3!=res: continue
    if not (fields & set(i.get('fields',[]))): continue
    txt=i['title']+' | '+i['excerpt']
    if kw.search(txt): out.append(k+' | '+txt[:int(sys.argv[4])])
print(len(items),len(out))
a,b=map(int,sys.argv[3].split(':'))
for l in out[a:b]: print(l)
