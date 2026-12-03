#!/bin/bash
# sw2.sh <sent file> <manifest>...: like sw.sh, but after the first merge it keeps polling for BATCH seconds (default 240)
# so that several merges come back in one exit. Stages each merged id with s3full.sh; prints MERGED/TAKEN lines.
W=/tmp/claude-0/work/watch.git; SENT=$1; shift; BATCH=${BATCH:-240}
touch $SENT; OUT=/tmp/claude-0/work/scratch/sw2_out.txt; : > $OUT; first=0
while true; do
  if timeout 60 git -C $W fetch -q --depth 1 --filter=blob:none origin +main:refs/remotes/origin/sw 2>/dev/null; then
    git -C $W ls-tree --name-only refs/remotes/origin/sw statements/ > /tmp/claude-0/work/scratch/sw_s.txt
    git -C $W ls-tree --name-only refs/remotes/origin/sw proofs/ > /tmp/claude-0/work/scratch/sw_p.txt
    for m in "$@"; do
      grep -v '^#' $m | while IFS='|' read -r id pr rej bytes sha file; do
        id=$(echo $id); sha=$(echo $sha); file=$(echo $file)
        [ -z "$id" ] && continue
        grep -qx "$id" $SENT && continue
        if grep -qxF "proofs/$id.lean" /tmp/claude-0/work/scratch/sw_p.txt; then echo "$id" >> $SENT; echo "TAKEN $id (a proof is already on main)"; continue; fi
        if grep -qxF "statements/$id.lean" /tmp/claude-0/work/scratch/sw_s.txt; then
          echo "$id" >> $SENT
          r=$(/tmp/claude-0/work/scratch/s3full.sh $id $sha $file 2>&1 | tr '\n' ' ')
          echo "MERGED $id $(date -u +%H:%M): $r"
        fi
      done
    done >> $OUT
    if [ -s $OUT ] && [ $first = 0 ]; then first=$(date +%s); fi
    if [ $first != 0 ] && [ $(( $(date +%s) - first )) -ge $BATCH ]; then cat $OUT; date -u; exit 0; fi
  fi
  sleep 20
done
