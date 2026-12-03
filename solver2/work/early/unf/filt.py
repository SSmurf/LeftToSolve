import json,glob,re,sys
items={}
for f in glob.glob('p_*.json'):
    try:
        for i in json.load(open(f))['items']: items[i['id']]=i
    except Exception: pass
op=set()
try: op=set(json.load(open('/tmp/claude-0/opr/openprs_mo.json')).keys())
except Exception as e: print('noop',e)
st={l.strip() for l in open('/tmp/claude-0/sw2/st_fresh.txt')}
kw=re.compile(sys.argv[1],re.I)
n=0
for k,i in sorted(items.items()):
    if not k.startswith(('mo-','mse-')): continue
    if k in st or k in op or any(t.endswith(k) or k+' ' in t+' ' for t in ()): continue
    txt=i['title']+' | '+i['excerpt']
    if kw.search(txt):
        n+=1
        if n<=int(sys.argv[2]): print(k,'|',txt[:int(sys.argv[3])])
print(len(items),n)
