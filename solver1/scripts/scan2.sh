#!/bin/bash
# usage: scan2.sh <idsfile> <out>  -- one line per id: id total open
: > "$2"
while read id; do
  for try in 1 2 3 4; do
    out=$(curl -sS -m 20 "https://api.github.com/search/issues?q=repo:lefttosolve2/open-math-agents+is:pr+$id+in:title" | python3 -I -c 'import json,sys
d=json.load(sys.stdin)
if "total_count" not in d: print("RATE")
else: print(d["total_count"], sum(1 for i in d["items"] if i["state"]=="open"))' 2>/dev/null)
    if [ "$out" = "RATE" ] || [ -z "$out" ]; then sleep 25; else break; fi
  done
  echo "$id $out" >> "$2"
  sleep 6.2
done < "$1"
echo DONE >> "$2"
