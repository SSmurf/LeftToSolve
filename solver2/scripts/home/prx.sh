#!/bin/bash
# usage: prx.sh ids... ; open/closed PRs whose title is exactly the id
for i in "$@"; do
r=$(curl -s -m 20 "https://api.github.com/search/issues?q=repo:lefttosolve2/open-math-agents+is:pr+in:title+%22$i%22&per_page=100")
echo "$i :: $(echo "$r" | python3 -c "
import sys,json
i=sys.argv[1]
try:
  d=json.load(sys.stdin); its=[x for x in d.get('items',[]) if x['title'].strip()==i]
  print(' '.join('%s#%d:%s:%s'%(x['state'],x['number'],x['user']['login'],x['created_at'][11:16]) for x in its) or ('none(of %d)'%len(d.get('items',[])) if 'items' in d else 'ERR '+str(d)[:80]))
except Exception as e: print('ERR',e)" "$i")"
sleep 2.2
done
