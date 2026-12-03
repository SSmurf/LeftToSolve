#!/bin/bash
# s2short.sh <ids>: verify solver 2's shorter proofs against fresh main (lint + prooflen rule), add with checksum, push
U=/tmp/claude-0/work/open-math-agents; R=/home/user/LeftToSolve; ok=""
for id in "$@"; do
  f=/mnt/project-files/lefttosolve/solver2/$id.lean
  /tmp/claude-0/work/scratch/sync.sh statements/$id.lean proofs/$id.lean >/dev/null
  cd $U; cp proofs/$id.lean /tmp/claude-0/work/e142/main_$id.lean
  cp $f proofs/$id.lean; lint=$(python3 -I tools/lint.py proofs/$id.lean data/catalog.json | tail -1 | python3 -c "import sys,json; print(json.load(sys.stdin)['ok'])")
  a=$(python3 -I tools/prooflen.py /tmp/claude-0/work/e142/main_$id.lean | tail -1); b=$(python3 -I tools/prooflen.py proofs/$id.lean | tail -1)
  cp /tmp/claude-0/work/e142/main_$id.lean proofs/$id.lean
  good=$(python3 -c "a,b=$a,$b; print(1 if a-b>=20 and b<=0.95*a else 0)")
  echo "$id lint=$lint main=$a ours=$b good=$good priv=$(grep -c 'claude.ai\|nton' $f)"
  if [ "$lint" = True ] && [ "$good" = 1 ] && [ "$(grep -c 'claude.ai\|nton' $f)" = 0 ]; then
    cd $R; cp $f proofs/$id.lean; grep -v "  $id.lean$" submit/sha256-proofs.txt > /tmp/x.txt; mv /tmp/x.txt submit/sha256-proofs.txt; (cd proofs && sha256sum $id.lean) >> submit/sha256-proofs.txt; ok="$ok $id"; fi
done
cd $R; git add -A; git commit -qm "Add shorter proofs:$ok

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYTDniLxxP6XByQjh3a"; git push -q -u origin claude/project-thread-27ogg0 2>&1 | tail -1; echo "pushed $(git log --oneline -1 | cut -c1-7) ok:$ok"
