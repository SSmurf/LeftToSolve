#!/bin/bash
# usage: scan.sh <idsfile> <out>
: > "$2"
while read id; do
  for try in 1 2 3; do
    out=$(sh /tmp/claude-0/work/scratch/prcheck.sh "$id" 2>&1)
    if echo "$out" | grep -q 'rate limit\|PRs: None'; then sleep 20; else break; fi
  done
  echo "$out" >> "$2"
  sleep 6.5
done < "$1"
echo DONE >> "$2"
