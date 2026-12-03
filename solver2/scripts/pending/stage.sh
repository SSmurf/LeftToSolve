#!/bin/bash
# stage.sh <id>... : official check, then copy to project files and print size + sha256
for id in "$@"; do
  cp /tmp/claude-0/pend/w/$id.lean /home/user/open-math-agents/proofs/$id.lean
  r=$(/tmp/claude-0/pend/chk.sh $id)
  echo "$id :: $r" | head -c 900; echo
  if echo "$r" | grep -q "^accepted"; then
    cp /tmp/claude-0/pend/w/$id.lean /mnt/project-files/lefttosolve/solver2/$id.lean
    echo "STAGED $id $(wc -c < /tmp/claude-0/pend/w/$id.lean) $(sha256sum /tmp/claude-0/pend/w/$id.lean | cut -d' ' -f1)" | tee -a /tmp/claude-0/pend/staged.txt
  fi
done
