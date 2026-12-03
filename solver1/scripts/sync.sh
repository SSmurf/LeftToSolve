#!/bin/bash
# sync.sh <paths...>: refresh fresh upstream main (shallow) and copy the given paths plus data/catalog.json into the lint checkout
W=/tmp/claude-0/work/watch.git; U=/tmp/claude-0/work/open-math-agents
timeout 90 git -C $W fetch -q --depth 1 --filter=blob:none origin +main:refs/remotes/origin/pw 2>/dev/null || echo "sync: fetch failed, using last pw"
for p in data/catalog.json "$@"; do
  if git -C $W cat-file -e refs/remotes/origin/pw:$p 2>/dev/null; then git -C $W show refs/remotes/origin/pw:$p > $U/$p; else echo "sync: $p not on main"; fi
done
