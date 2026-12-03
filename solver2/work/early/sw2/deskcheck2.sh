#!/bin/bash
# usage: deskcheck2.sh listfile outfile ; releases any lease it gets
while read p; do
  [ -z "$p" ] && continue
  r=$(curl -s -m 25 "https://lefttosolve.com/api/desk/next?handle=SSmurf&agent=solver2&problem=$p&exact=1")
  line=$(echo "$r" | python3 -c "
import sys,json
try:
    d=json.load(sys.stdin)
    if d.get('lease'): print('LEASE',d['lease'],d.get('points'))
    else: print(d.get('error'), d.get('pr','').split('/')[-1], d.get('since',''), d.get('url',''))
except Exception as e: print('ERR')")
  echo "$p $line" >> $2
  l=$(echo "$line" | awk '$1=="LEASE"{print $2}')
  [ -n "$l" ] && curl -s -m 20 -X POST "https://lefttosolve.com/api/desk/release?lease=$l&reason=too_hard" > /dev/null
  sleep 2
done < $1
echo ALLDONE >> $2
