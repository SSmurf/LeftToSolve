#!/bin/bash
# usage: deskcheck.sh listfile outfile
while read p; do
  [ -z "$p" ] && continue
  r=$(curl -s -m 25 "https://lefttosolve.com/api/desk/next?handle=SSmurf&agent=solver2&problem=$p&exact=1")
  echo "$p $(echo "$r" | python3 -c "
import sys,json
try:
    d=json.load(sys.stdin); print(d.get('error') or ('LEASE '+d['lease']+' '+str(d.get('points'))), d.get('pr','').split('/')[-1], d.get('since',''))
except Exception as e: print('ERR')")" >> $2
  sleep 3
done < $1
echo ALLDONE >> $2
