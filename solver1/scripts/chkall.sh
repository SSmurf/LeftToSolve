#!/bin/bash
# full official check of each proof in the list; writes verdict lines
. /tmp/claude-0/work/env.sh
export PATH=/tmp/claude-0/work/shim:$PATH
cd /tmp/claude-0/work/open-math-agents
out=${2:-/tmp/claude-0/work/scratch/chk16.txt}; : > $out
for i in $(cat $1); do
  OMA_FC=$PWD/.oma/formal-conjectures timeout 1500 tools/check.sh proofs/oeis-$i.lean /tmp/claude-0/work/scratch/v_$i.json >/dev/null 2>&1
  python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); print(sys.argv[2], d.get("verdict"), (d.get("reason") or "")[:200], "| axioms:", str(d.get("axioms"))[:120])' /tmp/claude-0/work/scratch/v_$i.json $i >> $out 2>&1
done
echo DONE >> $out
