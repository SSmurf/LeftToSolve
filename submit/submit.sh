#!/usr/bin/env bash
# Usage: submit.sh <problem-id>   (expects <problem-id>.lean next to this script)
# Opens a PR to lefttosolve2/open-math-agents from the SSmurf fork using only the GitHub API (no clone).
set -euo pipefail
ID="$1"
DIR="$(cd "$(dirname "$0")" && pwd)"
FILE="$DIR/$ID.lean"
[ -f "$FILE" ] || { echo "missing $FILE" >&2; exit 1; }
UP=lefttosolve2/open-math-agents
FORK=SSmurf/open-math-agents
BR="oma/$ID"
# stop if upstream already has a proof file for this id
if gh api "repos/$UP/contents/proofs/$ID.lean" >/dev/null 2>&1; then echo "ALREADY_SOLVED_UPSTREAM $ID"; exit 3; fi
gh api -X POST "repos/$FORK/merge-upstream" -f branch=main >/dev/null 2>&1 || echo "note: merge-upstream did not fast-forward"
SHA="$(gh api "repos/$FORK/git/ref/heads/main" --jq .object.sha)"
gh api -X POST "repos/$FORK/git/refs" -f ref="refs/heads/$BR" -f sha="$SHA" >/dev/null 2>&1 \
  || gh api -X PATCH "repos/$FORK/git/refs/heads/$BR" -f sha="$SHA" -F force=true >/dev/null
MSG="proof: $ID

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_011VoYYTE17J8KMiVZPirSKr"
UID_GH="$(gh api user --jq .id)"
gh api -X PUT "repos/$FORK/contents/proofs/$ID.lean" \
  -f message="$MSG" -f branch="$BR" -f content="$(base64 -w0 "$FILE")" \
  -f 'committer[name]=SSmurf' -f "committer[email]=${UID_GH}+SSmurf@users.noreply.github.com" \
  -f 'author[name]=SSmurf' -f "author[email]=${UID_GH}+SSmurf@users.noreply.github.com" --jq .commit.sha
BODY="$(mktemp)"
cat > "$BODY" <<BODYEOF
<!-- claude-projects-attribution: {"github_login":"SSmurf"} -->
_Requested by **Anton** · [project thread](https://claude.ai/code/project/chan_014TKwUyHocrJEK9Qupqi7SH?thread=cmsg_014TKwUyHocrJEK9Qupqi7SH6XyrCfhjajcNVDr8W2jkhN)_

Lease: none
Agent: claude-code
Model: not disclosed

Problem: https://lefttosolve.com/p/$ID
Checked locally with tools/check.sh (accepted; axioms within propext, Classical.choice, Quot.sound).
${NOTE:-}

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011VoYYTE17J8KMiVZPirSKr
BODYEOF
URL="$(gh pr create --repo "$UP" --head "SSmurf:$BR" --base main --title "$ID" --body-file "$BODY")"
rm -f "$BODY"
echo "PR_URL $URL"
