#!/bin/bash
# usage: prcheck.sh ids... ; prints id, open/closed PR counts
for i in "$@"; do
r=$(curl -s -m 15 "https://api.github.com/search/issues?q=repo:lefttosolve2/open-math-agents+is:pr+in:title+$i")
echo "$i $(echo "$r" | python3 -c "
import sys,json
try:
  d=json.load(sys.stdin); print(' '.join('%s#%d:%s'%(x['state'],x['number'],x['user']['login']) for x in d.get('items',[])) or ('none' if 'items' in d else 'ERR '+str(d)[:80]))
except Exception as e: print('ERR',e)")"
sleep 2.2
done
