#!/bin/bash
# lint step proofs (from solver 2's folder, or given as path=...) against main plus the reductions in my repo, add to repo with checksums, push
U=/tmp/claude-0/work/open-math-agents; R=/home/user/LeftToSolve; S2=${S2:-/mnt/project-files/lefttosolve/solver2/}
ok=""
for id in "$@"; do
  src="$S2$id.lean"; [ -f "/tmp/claude-0/work/e142/pf/$id.lean" ] && [ ! -f "$src" ] && src=/tmp/claude-0/work/e142/pf/$id.lean
  cd $U; red=${id%.H*}
  cp "$src" /tmp/claude-0/work/e142/st_$id.lean || { echo "$id MISSING"; continue; }
  added=0; if [ ! -f reductions/$red.lean ]; then cp $R/reductions/$red.lean reductions/ && added=1; fi
  onmain=$(git cat-file -e origin/main:proofs/$id.lean 2>/dev/null && echo 1 || echo 0)
  cp /tmp/claude-0/work/e142/st_$id.lean proofs/$id.lean
  good=$(python3 -I tools/lint.py proofs/$id.lean data/catalog.json 2>&1 | tail -1 | python3 -c "import sys,json; d=json.load(sys.stdin); print(1 if d['ok'] else 0, d.get('type'), d.get('errors'))")
  rm -f proofs/$id.lean; [ $added = 1 ] && rm -f reductions/$red.lean
  priv=$(grep -c 'claude.ai\|nton' /tmp/claude-0/work/e142/st_$id.lean)
  echo "$id proof_on_main=$onmain lint=$good priv=$priv size=$(wc -c < /tmp/claude-0/work/e142/st_$id.lean)"
  if [ "$onmain" = 0 ] && [ "${good%% *}" = 1 ] && [ "$priv" = 0 ]; then
    cd $R; cp /tmp/claude-0/work/e142/st_$id.lean proofs/$id.lean; grep -v "  $id.lean$" submit/sha256-proofs.txt > /tmp/x.txt; mv /tmp/x.txt submit/sha256-proofs.txt; (cd proofs && sha256sum $id.lean) >> submit/sha256-proofs.txt; ok="$ok $id"
  fi
done
cd $R; git add -A; git commit -qm "Add step proofs:$ok

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYTDniLxxP6XByQjh3a"; git push -q -u origin claude/project-thread-27ogg0 2>&1 | tail -2; echo "pushed $(git log --oneline | head -1) ok:$ok"
