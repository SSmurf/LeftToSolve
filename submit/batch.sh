#!/usr/bin/env bash
# Open lefttosolve pull requests for files already checked in the cloud.
# usage: bash batch.sh statements|proofs|proofs-any|proofs-shorter|reductions <id>...
# reductions: <id> is a reduction id ending in .R<n>; sends reductions/<id>.lean (title <id>).
# proofs-shorter: replaces a proof already merged on upstream main by a shorter one (edits the existing file).
# proofs-any: same as proofs (kept for old command lines). A proof is sent even when someone else has a
# pull request with the id in its title; those are printed as a note. Statements are skipped in that case.
# Reads <kind>/<id>.lean from SSmurf/LeftToSolve (thread branch), puts each on its own branch of the
# fork SSmurf/open-math-agents (cut from upstream main) and opens one pull request per file.
set -uo pipefail
KIND="$1"; shift
ANY=0; REPL=0; if [ "$KIND" = proofs-any ]; then KIND=proofs; ANY=1; fi
if [ "$KIND" = proofs-shorter ]; then KIND=proofs; ANY=1; REPL=1; fi
SRC=SSmurf/LeftToSolve; REF=claude/project-thread-27ogg0
# onmain <path>: prints 1 if the file is on upstream main, 0 on a clean 404, E on any other API error (fail closed)
onmain() { local out; if out="$(gh api "repos/$UP/contents/$1" --jq .sha 2>&1)"; then echo 1; elif printf '%s' "$out" | grep -q 'HTTP 404'; then echo 0; else echo E; fi; }
UP=lefttosolve2/open-math-agents; FORK=SSmurf/open-math-agents
case "$KIND" in statements|proofs|reductions) ;; *) echo "kind must be statements, proofs or reductions"; exit 2;; esac
sync_fork() { gh repo sync "$FORK" --source "$UP" --branch main >/dev/null 2>&1 || true; }
sync_fork
BASE_SHA="$(gh api "repos/$UP/git/ref/heads/main" --jq .object.sha)" || { echo "cannot read upstream main"; exit 2; }
mkbranch() { gh api -X POST "repos/$FORK/git/refs" -f ref="refs/heads/$1" -f sha="$BASE_SHA" >/dev/null 2>&1 \
    || gh api -X PATCH "repos/$FORK/git/refs/heads/$1" -f sha="$BASE_SHA" -F force=true >/dev/null 2>&1; }
SUMS="$(gh api -H "Accept: application/vnd.github.raw" "repos/$SRC/contents/submit/sha256-$KIND.txt?ref=$REF")" || { echo "cannot read checksums"; exit 2; }
RSUMS="$(gh api -H "Accept: application/vnd.github.raw" "repos/$SRC/contents/submit/sha256-reductions.txt?ref=$REF" 2>/dev/null || true)"
for ID in "$@"; do
  F="$KIND/$ID.lean"
  if [ "$KIND" = statements ]; then BR="oma/statement-$ID"; MSG="statement: $ID"; elif [ "$KIND" = reductions ]; then BR="oma/reduction-$ID"; MSG="reduction: $ID"; else BR="oma/$ID"; MSG="proof: $ID"; fi
  if [ "$REPL" = 1 ]; then BR="oma/shorter-$ID"; fi
  ONMAIN=$(onmain "$F"); if [ "$ONMAIN" = E ]; then echo "$ID ERROR: GitHub API failed checking $F; try later"; continue; fi
  if [[ "$ID" =~ \.R[0-9]+\.H[0-9]+$ ]]; then NEED="reductions/${ID%.H*}.lean"; else NEED="statements/$ID.lean"; fi
  if [[ "$ID" =~ \.R[0-9]+$ ]]; then PARENT="${ID%.R*}"; else PARENT="$ID"; fi
  if [ "$KIND" = proofs ]; then NE=$(onmain "$NEED"); if [ "$NE" = E ]; then echo "$ID ERROR: GitHub API failed checking $NEED; try later"; continue; fi
    if [ "$NE" = 0 ]; then echo "$ID WAIT: $NEED is not on upstream main yet"; continue; fi; fi
  # Only our own step proofs (plain proofs mode) must match a reduction we wrote; proofs-any and proofs-shorter
  # target whatever reduction is on main, and were linted against it before staging.
  if [ "$KIND" = proofs ] && [ "$ANY" = 0 ] && [[ "$ID" =~ \.R[0-9]+\.H[0-9]+$ ]]; then
    MAINSUM=$(gh api -H "Accept: application/vnd.github.raw" "repos/$UP/contents/$NEED" 2>/dev/null | sha256sum | cut -d' ' -f1)
    OURSUM="$(printf '%s\n' "$RSUMS" | awk -v f="${ID%.H*}.lean" '$2==f{print $1}')"
    if [ "$MAINSUM" != "$OURSUM" ]; then echo "$ID SKIP: $NEED on main is a different reduction than ours"; continue; fi
  fi
  if [ "$ONMAIN" = 1 ] && [ "$REPL" = 0 ]; then echo "$ID SKIP: $F is already on upstream main"; continue; fi
  if [ "$ONMAIN" = 0 ] && [ "$REPL" = 1 ]; then echo "$ID SKIP: $F is not on upstream main, nothing to replace"; continue; fi
  OTHERS=""
  if [ "$KIND" = statements ]; then
    OTHERS="$(gh pr list --repo "$UP" --search "$ID in:title" --state all --json number,author,state,title \
    --jq '[.[] | select(.author.login != "SSmurf") | "#\(.number) \(.author.login) \(.state)"] | join(", ")' 2>/dev/null || true)"
  fi
  if [ "$KIND" = reductions ]; then
    OTHERS="$(gh pr list --repo "$UP" --search "$ID in:title" --state open --json number,author,title \
    --jq "[.[] | select(.author.login != \"SSmurf\") | select(.title | endswith(\"$ID\")) | \"#\\(.number) \\(.author.login)\"] | join(\", \")" 2>/dev/null || true)"
  fi
  if [ -n "$OTHERS" ] && [ "$KIND" = proofs ]; then echo "$ID note: other pull requests: $OTHERS"; OTHERS=""; fi
  if [ -n "$OTHERS" ]; then echo "$ID SKIP: someone else already has a pull request: $OTHERS"; continue; fi
  if [ "$KIND" = proofs ] && gh pr list --repo "$UP" --author SSmurf --head "$BR" --state all --json number --jq '.[].number' | grep -q .; then
    echo "$ID SKIP: a proof pull request from $BR exists already"; continue; fi
  if [ "$KIND" != proofs ] && gh pr list --repo "$UP" --author SSmurf --head "$BR" --state all --json number --jq '.[].number' | grep -q .; then
    echo "$ID SKIP: a pull request from $BR exists already"; continue; fi
  B64="$(gh api "repos/$SRC/contents/$F?ref=$REF" --jq .content | tr -d '\n')" || { echo "$ID FAIL: cannot read $F"; continue; }
  GOT="$(printf '%s' "$B64" | base64 -d | sha256sum | cut -d' ' -f1)"
  WANT="$(printf '%s\n' "$SUMS" | awk -v f="$ID.lean" '$2==f{print $1}')"
  [ -n "$WANT" ] && [ "$GOT" = "$WANT" ] || { echo "$ID FAIL: checksum mismatch ($GOT)"; continue; }
  # The fork may lag behind upstream main by a moment: sync and retry once.
  mkbranch "$BR" || { sleep 3; sync_fork; BASE_SHA="$(gh api "repos/$UP/git/ref/heads/main" --jq .object.sha)"; sleep 2; mkbranch "$BR"; } \
    || { echo "$ID FAIL: cannot create branch $BR"; continue; }
  SHAARG=(); if [ "$REPL" = 1 ]; then OLD="$(gh api "repos/$FORK/contents/$F?ref=$BR" --jq .sha)" || { echo "$ID FAIL: cannot read the merged file on $BR"; continue; }; SHAARG=(-f sha="$OLD"); MSG="shorter proof: $ID"; fi
  gh api -X PUT "repos/$FORK/contents/$F" -f message="$MSG" -f branch="$BR" -f content="$B64" "${SHAARG[@]}" >/dev/null \
    || { echo "$ID FAIL: cannot write $F on $BR"; continue; }
  NUM="${ID#oeis-a}"
  if [ "$KIND" = statements ]; then
    NOTE="New Lean statement of the conjecture in https://oeis.org/A$NUM (the problem had no statement). It compiles with tools/oma.sh check, and its definitions were checked numerically against the entry's data."
  else
    NOTE="Checked locally with tools/oma.sh check."
    EXTRA="$(gh api -H "Accept: application/vnd.github.raw" "repos/$SRC/contents/submit/note-$ID.txt?ref=$REF" 2>/dev/null || true)"
    case "$EXTRA" in ""|"{"*) ;; *) NOTE="$EXTRA
$NOTE";; esac
  fi
  URL="$(gh pr create --repo "$UP" --head "SSmurf:$BR" --title "$ID" --body "Lease: none
Agent: claude-code
Model: not declared

Problem: https://lefttosolve.com/p/$PARENT
$NOTE

🤖 Generated with [Claude Code](https://claude.com/claude-code)")" && echo "$ID OK $URL" || {
    sleep 10; URL="$(gh pr list --repo "$UP" --author SSmurf --head "$BR" --state open --json url --jq '.[0].url' 2>/dev/null)"
    if [ -n "$URL" ]; then echo "$ID OK $URL (gh reported an error, but the PR exists)"; else echo "$ID FAIL: gh pr create"; fi; }
  sleep 1
done
