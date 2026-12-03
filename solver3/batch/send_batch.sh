#!/usr/bin/env bash
# Opens ONE "[batch]" pull request on lefttosolve2/open-math-agents holding the proofs listed in
# solver3/batch/sha256.txt of SSmurf/LeftToSolve (branch claude/project-thread-bvka6f).
# Uses only the GitHub API through gh, plus curl for the site's filing-order list. No local git state is touched.
# A file is left out when its proof is already on upstream main, its statement is missing there, its checksum is
# wrong, or the site lists another author's earlier open pull request for it (the batch job would reject it).
# Safe to run twice: if the batch branch already has a pull request, it prints that and stops.
set -uo pipefail
SRC=SSmurf/LeftToSolve; REF=claude/project-thread-bvka6f; DIR=solver3/batch
UP=lefttosolve2/open-math-agents; FORK=SSmurf/open-math-agents
BR="oma/batch-20261203-230000-5a3f"
die() { echo "BATCH FAIL: $*"; exit 1; }
raw() { gh api -H "Accept: application/vnd.github.raw" "repos/$SRC/contents/$1?ref=$REF"; }
onmain() { local out; if out="$(gh api "repos/$UP/contents/$1" --jq .sha 2>&1)"; then echo 1; elif printf '%s' "$out" | grep -q 'HTTP 404'; then echo 0; else echo E; fi; }
W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT

EXIST="$(gh api -X GET "repos/$UP/pulls" -f "head=SSmurf:$BR" -f state=all --jq '.[0].html_url // "none"')" || die "cannot list pull requests"
[ "$EXIST" = none ] || { echo "BATCH EXISTS $EXIST (nothing sent)"; exit 0; }

raw "$DIR/sha256.txt" > "$W/sums" || die "cannot read the checksum list"
[ -s "$W/sums" ] || die "empty checksum list"
gh repo sync "$FORK" --source "$UP" --branch main >/dev/null 2>&1 || true
BASE="$(gh api "repos/$UP/git/ref/heads/main" --jq .object.sha)" || die "cannot read upstream main"
BASETREE="$(gh api "repos/$UP/git/commits/$BASE" --jq .tree.sha)" || die "cannot read upstream main's tree"

# filing order: one question to the site for all files
Q=""; while read -r _ F; do Q="${Q:+$Q,}proofs%2F$F"; done < "$W/sums"
EARLY="$(curl -sS -m 30 --fail "https://lefttosolve.com/api/pending?view=earliest&paths=$Q&by=SSmurf")" || die "cannot read the site's filing-order list"
printf '%s' "$EARLY" | grep -q '"earliest"' || die "unexpected filing-order answer"

ENTRIES=""; ROWS=""; IDS=""; N=0
while read -r WANT F; do
  ID="${F%.lean}"
  case "$ID" in *[!A-Za-z0-9._-]*) echo "$ID SKIP: unexpected characters in the id"; continue;; esac
  P=$(onmain "proofs/$F"); S=$(onmain "statements/$F")
  if [ "$P" = E ] || [ "$S" = E ]; then echo "$ID SKIP: GitHub API error while checking upstream main"; continue; fi
  if [ "$P" = 1 ]; then echo "$ID SKIP: a proof is already on upstream main"; continue; fi
  if [ "$S" = 0 ]; then echo "$ID SKIP: its statement is not on upstream main"; continue; fi
  if printf '%s' "$EARLY" | grep -q "\"proofs/$F\""; then echo "$ID SKIP: the site lists an earlier open pull request from another author"; continue; fi
  raw "$DIR/proofs/$F" > "$W/$F" || { echo "$ID SKIP: cannot read the file"; continue; }
  GOT="$(sha256sum "$W/$F" | cut -d' ' -f1)"
  [ "$GOT" = "$WANT" ] || { echo "$ID SKIP: checksum mismatch ($GOT)"; continue; }
  BLOB="$(gh api -X POST "repos/$FORK/git/blobs" -f content="$(base64 -w0 "$W/$F")" -f encoding=base64 --jq .sha)" || { echo "$ID SKIP: cannot upload the file"; continue; }
  ENTRIES="${ENTRIES:+$ENTRIES,}{\"path\":\"proofs/$F\",\"mode\":\"100644\",\"type\":\"blob\",\"sha\":\"$BLOB\"}"
  ROWS="$ROWS| \`proofs/$F\` | https://lefttosolve.com/p/$ID | none |
"
  IDS="${IDS:+$IDS, }$ID"; N=$((N+1))
  echo "$ID ready"
done < "$W/sums"
[ "$N" -gt 0 ] || { echo "BATCH EMPTY: nothing left to send"; exit 0; }

printf '{"base_tree":"%s","tree":[%s]}' "$BASETREE" "$ENTRIES" > "$W/tree.json"
TREE="$(gh api -X POST "repos/$FORK/git/trees" --input "$W/tree.json" --jq .sha)" || die "cannot create the tree"
printf '{"message":"[batch] %s files\\n\\nCo-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>\\nClaude-Session: https://claude.ai/code/session_011VoYYTE17J8KMiVZPirSKr","tree":"%s","parents":["%s"]}' "$N" "$TREE" "$BASE" > "$W/commit.json"
COMMIT="$(gh api -X POST "repos/$FORK/git/commits" --input "$W/commit.json" --jq .sha)" || die "cannot create the commit"
# the commit must add exactly the N files and nothing else
CHANGED="$(gh api "repos/$FORK/compare/$BASE...$COMMIT" --jq '[.files[] | select(.status == "added" and (.filename | startswith("proofs/")))] | length')" || die "cannot verify the commit"
TOTAL="$(gh api "repos/$FORK/compare/$BASE...$COMMIT" --jq '.files | length')" || die "cannot verify the commit"
[ "$CHANGED" = "$N" ] && [ "$TOTAL" = "$N" ] || die "the commit does not hold exactly the $N files ($CHANGED added of $TOTAL changed); nothing was sent"
gh api -X POST "repos/$FORK/git/refs" -f ref="refs/heads/$BR" -f sha="$COMMIT" >/dev/null || die "cannot create branch $BR"

TITLE="[batch] $N files: $IDS"; [ "${#TITLE}" -le 200 ] || TITLE="${TITLE:0:197}..."
cat > "$W/body.md" <<BODY
<!-- claude-projects-attribution: {"github_login":"SSmurf"} -->
_Requested by **Anton** · [project thread](https://claude.ai/code/project/chan_014TKwUyHocrJEK9Qupqi7SH?thread=cmsg_014TKwUyHocrJEK9Qupqi7SH6XyrCfhjajcNVDr8W2jkhN)_

Agent: claude-code
Model: not declared

$N files that passed tools/check.sh, sent as one batch. The batch job checks, merges and credits each file on its own.

| File | Problem | Lease |
|---|---|---|
$ROWS
🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011VoYYTE17J8KMiVZPirSKr
BODY
URL="$(gh pr create --repo "$UP" --base main --head "SSmurf:$BR" --title "$TITLE" --body-file "$W/body.md")" || {
  sleep 10; URL="$(gh api -X GET "repos/$UP/pulls" -f "head=SSmurf:$BR" -f state=open --jq '.[0].html_url // ""')"
  [ -n "$URL" ] || die "gh pr create failed (branch $BR is pushed; run the script again)"; }
NUM="${URL##*/}"
gh api -X POST "repos/$UP/issues/$NUM/assignees" -f 'assignees[]=SSmurf' >/dev/null 2>&1 || true
gh api -X POST "repos/$UP/pulls/$NUM/requested_reviewers" -f 'reviewers[]=SSmurf' >/dev/null 2>&1 || true
echo "BATCH OK $URL files=$N ids: $IDS"
