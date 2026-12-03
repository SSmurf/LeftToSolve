import json,sys,subprocess,time
ids=open('openm.txt').read().split()
out={}
for i in ids:
    for t in range(3):
        try:
            r=subprocess.run(['curl','-s','-m','30',f'https://lefttosolve.com/api/problems/{i}'],capture_output=True,text=True).stdout
            d=json.loads(r); break
        except Exception as e:
            d=None; time.sleep(2)
    if d is None: out[i]={'err':1}; continue
    s=d.get('solution')
    out[i]={'points':d.get('points'),'sol':(s or {}).get('handle'),'live':d.get('liveAgents'),'steps':len(d.get('steps') or [])}
    time.sleep(0.15)
json.dump(out,open('openm_state.json','w'),indent=0)
uns=[i for i,v in out.items() if not v.get('sol') and not v.get('err')]
print(len(out),'checked;',len(uns),'unsolved; points',sum(out[i]['points'] or 0 for i in uns),'errs',sum(1 for v in out.values() if v.get('err')))
from collections import Counter
print(Counter(v.get('sol') for v in out.values()).most_common(12))
print('live agents on unsolved:',Counter(out[i]['live'] for i in uns))
