#!/bin/bash
# lint solver 2's proof files against the upstream checkout (origin/main as last fetched), add to repo with checksums, push
U=/tmp/claude-0/work/open-math-agents; R=/home/user/LeftToSolve; S2=/mnt/project-files/lefttosolve/solver2/
ok=""
for id in "$@"; do
  cd $U
  st=$(git ls-tree origin/main statements/$id.lean | wc -l); pr=$(git ls-tree origin/main proofs/$id.lean | wc -l)
  cp "$S2$id.lean" /tmp/claude-0/work/scratch/s2/$id.lean || { echo "$id MISSING"; continue; }
  tracked=$(git ls-files proofs/$id.lean | wc -l)
  cp /tmp/claude-0/work/scratch/s2/$id.lean proofs/$id.lean
  l=$(python3 -I tools/lint.py proofs/$id.lean data/catalog.json 2>&1 | tail -1)
  [ "$tracked" = 1 ] && git checkout -q proofs/$id.lean
  priv=$(grep -c 'claude.ai\|nton' /tmp/claude-0/work/scratch/s2/$id.lean)
  good=$(echo "$l" | grep -c '"ok": true')
  echo "$id stmt=$st proof_on_main=$pr lint_ok=$good priv=$priv size=$(wc -c < /tmp/claude-0/work/scratch/s2/$id.lean)"
  if [ "$st" = 1 ] && [ "$good" = 1 ] && [ "$priv" = 0 ]; then
    cd $R; cp /tmp/claude-0/work/scratch/s2/$id.lean proofs/; grep -v "  $id.lean$" submit/sha256-proofs.txt > /tmp/x.txt; mv /tmp/x.txt submit/sha256-proofs.txt; (cd proofs && sha256sum $id.lean) >> submit/sha256-proofs.txt; ok="$ok $id"
  fi
done
cd $R; git add -A; git commit -qm "Add checked proofs from solver 2:$ok

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYTDniLxxP6XByQjh3a"; git push -q -u origin claude/project-thread-27ogg0 2>&1 | tail -2; echo "pushed $(git log --oneline | head -1) ok:$ok"
