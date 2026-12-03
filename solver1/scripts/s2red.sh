#!/bin/bash
# lint solver 2's reduction files against the upstream checkout, add them to the repo with checksums, push
U=/tmp/claude-0/work/open-math-agents; R=/home/user/LeftToSolve; S2=${S2:-/mnt/project-files/lefttosolve/solver2/}
ok=""
for id in "$@"; do
  cd $U
  cp "$S2$id.lean" /tmp/claude-0/work/e142/s2_$id.lean || { echo "$id MISSING"; continue; }
  onmain=$(git cat-file -e origin/main:reductions/$id.lean 2>/dev/null && echo 1 || echo 0)
  cp /tmp/claude-0/work/e142/s2_$id.lean reductions/$id.lean
  good=$(python3 -I tools/lint.py reductions/$id.lean data/catalog.json 2>&1 | tail -1 | python3 -c "import sys,json; d=json.load(sys.stdin); print(1 if d['ok'] and d['type']=='reduction' else 0)")
  git checkout -q origin/main -- reductions/$id.lean 2>/dev/null || rm -f reductions/$id.lean
  priv=$(grep -c 'claude.ai\|nton' /tmp/claude-0/work/e142/s2_$id.lean)
  echo "$id on_main=$onmain lint_ok=$good priv=$priv size=$(wc -c < /tmp/claude-0/work/e142/s2_$id.lean)"
  if [ "$onmain" = 0 ] && [ "$good" = 1 ] && [ "$priv" = 0 ]; then
    cd $R; mkdir -p reductions; cp /tmp/claude-0/work/e142/s2_$id.lean reductions/$id.lean; grep -v "  $id.lean$" submit/sha256-reductions.txt > /tmp/x.txt; mv /tmp/x.txt submit/sha256-reductions.txt; (cd reductions && sha256sum $id.lean) >> submit/sha256-reductions.txt; ok="$ok $id"
  fi
done
cd $R; git add -A; git commit -qm "Add reductions:$ok

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYTDniLxxP6XByQjh3a"; git push -q -u origin claude/project-thread-27ogg0 2>&1 | tail -2; echo "pushed $(git log --oneline | head -1) ok:$ok"
