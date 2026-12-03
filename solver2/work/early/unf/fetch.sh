#!/bin/bash
for off in $(seq 0 200 35800); do
  [ -s p_$off.json ] && continue
  curl -s -m 40 "https://lefttosolve.com/api/problems?kind=unformalized&limit=200&offset=$off" > p_$off.json
  sleep 1.5
done
echo ALLDONE > done.txt
