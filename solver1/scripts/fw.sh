#!/bin/bash
# fast watcher: usage fw.sh <ids file> <sent file> ; exits printing ids whose statement is on upstream main, unproved, and not in the sent file
W=/tmp/claude-0/work/watch.git
cd $W
while true; do
  if timeout 60 git fetch -q --depth 1 --filter=blob:none origin main 2>/dev/null; then
    git ls-tree --name-only FETCH_HEAD statements/ > /tmp/claude-0/work/scratch/fw_st_$$.txt
    git ls-tree --name-only FETCH_HEAD proofs/ > /tmp/claude-0/work/scratch/fw_pf_$$.txt
    new=""
    for i in $(cat $1); do
      case $i in oeis-*) id=$i;; *) id=oeis-$i;; esac
      grep -qx "$i" $2 && continue
      if grep -qx "statements/$id.lean" /tmp/claude-0/work/scratch/fw_st_$$.txt && ! grep -qx "proofs/$id.lean" /tmp/claude-0/work/scratch/fw_pf_$$.txt; then new="$new $id"; fi
    done
    if [ -n "$new" ]; then echo "MERGED:$new"; date -u; git log FETCH_HEAD -1 --format='%ci %s'; exit 0; fi
  fi
  sleep 8
done
