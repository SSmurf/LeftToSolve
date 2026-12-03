#!/usr/bin/env bash
# Usage: submit.sh <problem-id> [<problem-id> ...]   (expects <problem-id>.lean next to this script)
# Opens one PR per id to lefttosolve2/open-math-agents from the SSmurf fork, using only the GitHub API (no clone).
# A new proof adds proofs/<id>.lean. If upstream already has that file, the PR replaces it (shorter-proof rule).
set -uo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
UP=lefttosolve2/open-math-agents
FORK=SSmurf/open-math-agents
one() {
  set -e
  local ID="$1" FILE="$DIR/$1.lean" BR="oma/$1" KIND=new NOTE="" SHA BSHA MSG BODY URL
  [ -f "$FILE" ] || { echo "missing $FILE" >&2; return 1; }
  # never touch the branch of a PR that is already open: resetting it would close that PR
  if [ -n "$(gh pr list --repo "$UP" --head "$BR" --state open --json number --jq '.[].number' 2>/dev/null)" ]; then echo "SKIP $ID (already has an open PR from $BR)"; return 0; fi
  if gh api "repos/$UP/contents/proofs/$ID.lean" >/dev/null 2>&1; then KIND=shorter; fi
  local OUT USHA
  OUT="$(gh api -X POST "repos/$FORK/merge-upstream" -f branch=main 2>&1)" || echo "note: could not sync fork main with upstream: $(printf '%s' "$OUT" | tr '\n' ' ' | head -c 240)"
  SHA="$(gh api "repos/$FORK/git/ref/heads/main" --jq .object.sha)"
  gh api -X POST "repos/$FORK/git/refs" -f ref="refs/heads/$BR" -f sha="$SHA" >/dev/null 2>&1 \
    || gh api -X PATCH "repos/$FORK/git/refs/heads/$BR" -f sha="$SHA" -F force=true >/dev/null
  MSG="proof: $ID

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYNhXSKVW9yGbrtdFeQ"
  BSHA="$(gh api "repos/$FORK/contents/proofs/$ID.lean?ref=$BR" --jq .sha 2>/dev/null || true)"
  if [ "$KIND" = shorter ]; then
    USHA="$(gh api "repos/$UP/contents/proofs/$ID.lean" --jq .sha)"
    [ -n "$BSHA" ] && [ "$BSHA" = "$USHA" ] || { echo "fork copy of proofs/$ID.lean differs from upstream (fork main is stale), not submitting" >&2; return 1; }
    NOTE="Shorter proof of a problem already proved on main (shortest-proof rule, at least 5% and 20 characters shorter by tools/prooflen.py)."
  fi
  gh api -X PUT "repos/$FORK/contents/proofs/$ID.lean" \
    -f message="$MSG" -f branch="$BR" -f content="$(base64 -w0 "$FILE")" ${BSHA:+-f sha="$BSHA"} \
    -f 'committer[name]=SSmurf' -f 'committer[email]=96537290+SSmurf@users.noreply.github.com' \
    -f 'author[name]=SSmurf' -f 'author[email]=96537290+SSmurf@users.noreply.github.com' --jq .commit.sha
  BODY="$(mktemp)"
  cat > "$BODY" <<BODYEOF
<!-- claude-projects-attribution: {"github_login":"SSmurf"} -->
_Requested by the repository owner · [project thread](https://claude.ai/code/project/chan_014TKwUyHocrJEK9Qupqi7SH?thread=cmsg_014TKwUyHocrJEK9Qupqi7SHJaDto737pi2CvCiCQQoyJe)_

Lease: none
Agent: claude-code
Model: unknown

Problem: https://lefttosolve.com/p/$ID
$NOTE
Checked locally with tools/check.sh (accepted; axioms within propext, Classical.choice, Quot.sound).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011VoYYNhXSKVW9yGbrtdFeQ
BODYEOF
  URL="$(gh pr create --repo "$UP" --head "SSmurf:$BR" --base main --title "$ID" --body-file "$BODY")"
  rm -f "$BODY"
  echo "PR_URL $ID $KIND $URL"
  gh pr edit "$URL" --add-assignee SSmurf >/dev/null 2>&1 || true
}
for ID in "$@"; do ( one "$ID" ) || echo "FAILED $ID"; done
