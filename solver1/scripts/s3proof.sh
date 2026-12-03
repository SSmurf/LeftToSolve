#!/bin/bash
# usage: s3proof.sh <id> <sha256>: verify, lint and add solver 3's proof file <id>.proof.lean, push
id=$1; want=$2; src=${3:-/mnt/project-files/lefttosolve/solver3/$id.proof.lean}; U=/tmp/claude-0/work/open-math-agents; R=/home/user/LeftToSolve
got=$(sha256sum $src | cut -d' ' -f1); [ "$got" = "$want" ] || { echo "$id SHA MISMATCH $got"; exit 1; }
/tmp/claude-0/work/scratch/sync.sh statements/$id.lean; cd $U
git -C /tmp/claude-0/work/watch.git cat-file -e refs/remotes/origin/pw:statements/$id.lean || { echo "$id no statement on main"; exit 1; }
git -C /tmp/claude-0/work/watch.git cat-file -e refs/remotes/origin/pw:proofs/$id.lean 2>/dev/null && { echo "$id PROOF ALREADY ON MAIN"; exit 1; }
cp $src proofs/$id.lean; res=$(python3 -I tools/lint.py proofs/$id.lean data/catalog.json | tail -1); rm proofs/$id.lean
echo "$res" | python3 -c "import sys,json; d=json.load(sys.stdin); sys.exit(0 if d['ok'] else 1)" || { echo "$id LINT FAIL $res"; exit 1; }
[ "$(grep -c 'claude.ai\|nton' $src)" = 0 ] || { echo "$id PRIVATE TEXT"; exit 1; }
cd $R; cp $src proofs/$id.lean; grep -v "  $id.lean$" submit/sha256-proofs.txt > /tmp/x.txt; mv /tmp/x.txt submit/sha256-proofs.txt; (cd proofs && sha256sum $id.lean) >> submit/sha256-proofs.txt
git add -A; git commit -qm "Add proof: $id

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYTDniLxxP6XByQjh3a"; git push -q -u origin claude/project-thread-27ogg0 2>&1 | tail -1; echo "$id OK $(git log --oneline -1 | cut -c1-7)"
