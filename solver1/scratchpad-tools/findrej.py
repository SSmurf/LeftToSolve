import json,subprocess,sys
# usage: findrej.py handle pr1 pr2 ...  -> prints the open-rejection entry for each PR, paging back
h=sys.argv[1]; want=set(int(x) for x in sys.argv[2:])
url='https://lefttosolve.com/api/pending?handle=%s&view=open-rejections'%h
seen=0
for page in range(40):
    r=subprocess.run(['curl','-s',url],capture_output=True,text=True).stdout
    d=json.loads(r)
    items=d.get('submissions') or d.get('items') or d.get('rejections') or []
    if page==0 and not items: print('keys',list(d.keys()))
    for x in items:
        seen+=1
        if x.get('pr') in want:
            print(h, x.get('pr'), x.get('id'), x.get('state'), (x.get('reason') or x.get('meaning') or '')[:150]); want.discard(x.get('pr'))
    nxt=d.get('next')
    if not want or not nxt: break
    url='https://lefttosolve.com'+nxt
print(h,'not found:',sorted(want),'scanned',seen)
