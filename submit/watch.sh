#!/usr/bin/env bash
# Open each proof pull request as soon as its statement is merged upstream.
# usage: bash watch.sh <hours> <id>...
# Every 2 minutes it asks GitHub whether statements/<id>.lean is on upstream main. When it is, it
# runs batch.sh (same folder) in proofs mode for that id, once. It stops when every id is done or
# after <hours> hours. It makes no other change.
set -uo pipefail
HOURS="$1"; shift
DIR="$(cd "$(dirname "$0")" && pwd)"
END=$(( $(date +%s) + HOURS * 3600 ))
PENDING=("$@")
while [ "${#PENDING[@]}" -gt 0 ] && [ "$(date +%s)" -lt "$END" ]; do
  NEXT=()
  for ID in "${PENDING[@]}"; do
    if gh api "repos/lefttosolve2/open-math-agents/contents/statements/$ID.lean" >/dev/null 2>&1; then
      echo "$(date -u +%H:%M:%S) $ID statement merged"
      bash "$DIR/batch.sh" proofs "$ID"
    else
      NEXT+=("$ID")
    fi
  done
  PENDING=("${NEXT[@]+"${NEXT[@]}"}")
  [ "${#PENDING[@]}" -eq 0 ] || sleep 120
done
echo "$(date -u +%H:%M:%S) watch finished; still pending: ${PENDING[*]:-none}"
