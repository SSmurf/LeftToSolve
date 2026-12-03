#!/bin/bash
# no fetch here (mwatch.sh fetches); exits when a watched statement by someone else is on main
cd /tmp/claude-0/work/open-math-agents
S=/tmp/claude-0/work/scratch
while true; do
  new=""
  for i in $(cat $S/other_lim.txt); do
    grep -qx "$i" $S/sent2.txt && continue
    if git cat-file -e origin/main:statements/$i.lean 2>/dev/null; then new="$new $i"; fi
  done
  if [ -n "$new" ]; then echo "MERGED:$new"; date -u; git log origin/main -1 --format='%ci %s'; exit 0; fi
  sleep 40
done
