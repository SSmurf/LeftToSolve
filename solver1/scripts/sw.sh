#!/bin/bash
# statement watcher: sw.sh <sent file> <manifest>...; manifests are "id | stmtPR | ... | bytes | sha256 | file" lines.
# Polls upstream main; when a manifest id's statement is on main and its proof is not, stages it with s3full.sh
# (lint, official check.sh against the merged statement, push) and exits printing the results. Ids proved by
# someone else first are printed as TAKEN. Every handled id goes into the sent file.
W=/tmp/claude-0/work/watch.git; SENT=$1; shift
touch $SENT
while true; do
  if timeout 60 git -C $W fetch -q --depth 1 --filter=blob:none origin +main:refs/remotes/origin/sw 2>/dev/null; then
    git -C $W ls-tree --name-only refs/remotes/origin/sw statements/ > /tmp/claude-0/work/scratch/sw_s.txt
    git -C $W ls-tree --name-only refs/remotes/origin/sw proofs/ > /tmp/claude-0/work/scratch/sw_p.txt
    out=""
    for m in "$@"; do
      grep -v '^#' $m | while IFS='|' read -r id pr rej bytes sha file; do
        id=$(echo $id); sha=$(echo $sha); file=$(echo $file)
        [ -z "$id" ] && continue
        grep -qx "$id" $SENT && continue
        if grep -qxF "proofs/$id.lean" /tmp/claude-0/work/scratch/sw_p.txt; then echo "$id" >> $SENT; echo "TAKEN $id (a proof is already on main)"; continue; fi
        if grep -qxF "statements/$id.lean" /tmp/claude-0/work/scratch/sw_s.txt; then
          echo "$id" >> $SENT
          r=$(/tmp/claude-0/work/scratch/s3full.sh $id $sha $file 2>&1 | tr '\n' ' ')
          echo "MERGED $id: $r"
        fi
      done
    done > /tmp/claude-0/work/scratch/sw_out.txt
    if [ -s /tmp/claude-0/work/scratch/sw_out.txt ]; then cat /tmp/claude-0/work/scratch/sw_out.txt; date -u; exit 0; fi
  fi
  sleep 20
done
