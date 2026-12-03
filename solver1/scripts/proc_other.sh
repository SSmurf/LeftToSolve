#!/bin/bash
# for other people's merged limit statements: compile my pre-generated proof against the merged text, lint, push
. /tmp/claude-0/work/env.sh
U=/tmp/claude-0/work/open-math-agents; R=/home/user/LeftToSolve; S=/tmp/claude-0/work/scratch; FC=$U/.oma/formal-conjectures
ok=""
for id in "$@"; do
  cd $U; u=${id//-/_}
  W=/tmp/claude-0/work/watch.git; git -C $W fetch -q --depth 1 --filter=blob:none origin main; git -C $W cat-file -e FETCH_HEAD:statements/$id.lean 2>/dev/null || { echo "$id not merged"; continue; }
  if git -C $W ls-tree FETCH_HEAD proofs/$id.lean | grep -q .; then echo "$id already proved on main"; echo $id >> $S/sent2.txt; continue; fi
  src=/tmp/claude-0/work/lim/mb/$id.lean; pf=/tmp/claude-0/work/lim/mbpf/$id.lean
  [ -f $src ] || { src=/tmp/claude-0/work/bridge/st/$id.lean; pf=/tmp/claude-0/work/bridge/pf/$id.lean; }
  [ -f $src ] || { src=/tmp/claude-0/work/vc/st/$id.lean; pf=/tmp/claude-0/work/vc/pf/$id.lean; }
  git -C $W show FETCH_HEAD:statements/$id.lean > statements/$id.lean
  if ! diff -q statements/$id.lean $src >/dev/null; then echo "$id STATEMENT CHANGED since my copy; regenerate"; continue; fi
  cp statements/$id.lean $FC/OMAStatements/S_$u.lean
  (cd $FC && lake env lean -o .lake/build/lib/lean/OMAStatements/S_$u.olean OMAStatements/S_$u.lean 2>&1 | grep -v "declaration uses\|elan self" | head -3)
  cp $pf proofs/$id.lean
  err=$(cd $FC && lake env lean $U/proofs/$id.lean 2>&1 | grep -v 'elan self-update' | grep -c "error")
  good=$(python3 -I tools/lint.py proofs/$id.lean data/catalog.json 2>&1 | tail -1 | grep -c '"ok": true')
  echo "$id compile_errors=$err lint_ok=$good"
  if [ "$err" = 0 ] && [ "$good" = 1 ]; then
    cd $R; cp $U/proofs/$id.lean proofs/; grep -v "  $id.lean$" submit/sha256-proofs.txt > /tmp/x.txt; mv /tmp/x.txt submit/sha256-proofs.txt; (cd proofs && sha256sum $id.lean) >> submit/sha256-proofs.txt; ok="$ok $id"; echo $id >> $S/sent2.txt
  fi
done
cd $R; git add -A; git commit -qm "Add limit proofs:$ok

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYTDniLxxP6XByQjh3a"; git push -q -u origin claude/project-thread-27ogg0 2>&1 | tail -2; echo "pushed $(git log --oneline | head -1) OK:$ok"
