#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/open-math-agents/.oma/formal-conjectures
for f in "$@"; do
  timeout 1200 lake env lean -DmaxErrors=100000 "$f" > "${f%.lean}.out" 2>&1
  echo "$f done $?" >> /tmp/claude-0/auto10/progress.txt
done
echo ALLDONE >> /tmp/claude-0/auto10/progress.txt
