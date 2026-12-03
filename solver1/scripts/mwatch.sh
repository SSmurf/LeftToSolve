#!/bin/bash
# wait until a statement of mine that is not in sent.txt appears on upstream main; print the new ids
cd /tmp/claude-0/work/open-math-agents
S=/tmp/claude-0/work/scratch
while true; do
  timeout 90 git fetch -q --depth 800 origin main 2>/dev/null
  new=""
  for i in $(cat $S/mine_all.txt); do
    grep -qx "$i" $S/sent.txt && continue
    if git cat-file -e origin/main:statements/oeis-$i.lean 2>/dev/null && ! git cat-file -e origin/main:proofs/oeis-$i.lean 2>/dev/null; then new="$new oeis-$i"; fi
  done
  if [ -n "$new" ]; then echo "MERGED:$new"; date -u; exit 0; fi
  sleep 70
done
