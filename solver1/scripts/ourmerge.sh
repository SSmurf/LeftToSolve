#!/bin/bash
# usage: ourmerge.sh SINCE_ISO   (exits when an SSmurf PR merged after SINCE, or after about 110 minutes)
since=$1
for t in $(seq 1 22); do
  out=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr author:SSmurf is:merged merged:>$since" -f per_page=50 --jq '.total_count, (.items[] | [.number, .closed_at, .title] | @tsv)' 2>/dev/null)
  n=$(echo "$out" | head -1)
  if [[ "$n" =~ ^[0-9]+$ ]] && [ "$n" -gt 0 ]; then
    echo "NEW $n merged since $since (checked $(date -u +%H:%M))"
    echo "$out" | tail -n +2
    exit 0
  fi
  sleep 300
done
echo "NONE since $since (last check $(date -u +%H:%M))"
