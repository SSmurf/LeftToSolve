#!/usr/bin/env bash
# Open each proof pull request as soon as its statement is merged upstream.
# usage: bash watch.sh <hours> [<id>...]      (no ids: reads ids.txt next to this script)
# Every 10 seconds it fetches the tip of upstream main (a tiny fetch without file contents) into
# .watch.git next to this script. For each id whose statements/<id>.lean is there and whose
# proofs/<id>.lean is not, it runs batch.sh (same folder) in proofs mode, once. It stops when every
# id is done or after <hours> hours. It makes no other change.
set -uo pipefail
HOURS="$1"; shift
DIR="$(cd "$(dirname "$0")" && pwd)"
END=$(( $(date +%s) + HOURS * 3600 ))
if [ "$#" -gt 0 ]; then PENDING=("$@"); else mapfile -t PENDING < <(grep -v '^$' "$DIR/ids.txt"); fi
W="$DIR/.watch.git"
[ -d "$W" ] || { git init -q --bare "$W"; git -C "$W" remote add origin https://github.com/lefttosolve2/open-math-agents.git; }
echo "$(date -u +%H:%M:%S) watching ${#PENDING[@]} ids for $HOURS hours"
while [ "${#PENDING[@]}" -gt 0 ] && [ "$(date +%s)" -lt "$END" ]; do
  if git -C "$W" fetch -q --depth 1 --filter=blob:none origin main 2>/dev/null; then
    ST="$(git -C "$W" ls-tree --name-only FETCH_HEAD statements/)"
    PF="$(git -C "$W" ls-tree --name-only FETCH_HEAD proofs/)"
    NEXT=(); READY=()
    for ID in "${PENDING[@]}"; do
      if grep -qx "proofs/$ID.lean" <<<"$PF"; then echo "$(date -u +%H:%M:%S) $ID is already proved on main, dropped"
      elif grep -qx "statements/$ID.lean" <<<"$ST"; then READY+=("$ID")
      else NEXT+=("$ID"); fi
    done
    if [ "${#READY[@]}" -gt 0 ]; then
      echo "$(date -u +%H:%M:%S) merged: ${READY[*]}"
      bash "$DIR/batch.sh" proofs "${READY[@]}"
    fi
    PENDING=("${NEXT[@]+"${NEXT[@]}"}")
  fi
  [ "${#PENDING[@]}" -eq 0 ] || sleep 10
done
echo "$(date -u +%H:%M:%S) watch finished; still pending: ${PENDING[*]:-none}"
