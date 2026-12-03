#!/bin/bash
# reduction watcher: usage rw.sh <step ids file> <sent file>; exits printing step ids whose parent reduction is on upstream main
# (MERGED when the file on main is byte-identical to ours, LOST when someone else's reduction took the id), unproved, not sent
W=/tmp/claude-0/work/watch.git; SUMS=/home/user/LeftToSolve/submit/sha256-reductions.txt
cd $W
for pass in 1; do
  if timeout 60 git fetch -q --depth 1 --filter=blob:none origin main 2>/dev/null; then
    git ls-tree --name-only FETCH_HEAD reductions/ > /tmp/claude-0/work/scratch/rw_r_$$.txt
    git ls-tree --name-only FETCH_HEAD proofs/ > /tmp/claude-0/work/scratch/rw_p_$$.txt
    new=""; lost=""
    for id in $(cat $1); do
      grep -qx "$id" $2 && continue
      red=${id%.H*}
      if grep -qxF "reductions/$red.lean" /tmp/claude-0/work/scratch/rw_r_$$.txt && ! grep -qxF "proofs/$id.lean" /tmp/claude-0/work/scratch/rw_p_$$.txt; then
        ms=$(timeout 60 git show FETCH_HEAD:reductions/$red.lean | sha256sum | cut -d' ' -f1); os=$(grep "  $red.lean$" $SUMS | cut -d' ' -f1)
        if [ "$ms" = "$os" ]; then new="$new $id"; else lost="$lost $id"; echo "$id" >> $2; fi
      fi
    done
    if [ -n "$new$lost" ]; then echo "MERGED:$new"; echo "LOST:$lost"; else echo "no reduction merged yet"; fi; date -u
  fi
  :
done
