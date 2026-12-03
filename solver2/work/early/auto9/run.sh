#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/open-math-agents/.oma/formal-conjectures
for f in "$@"; do
  timeout 240 lake env lean -DmaxErrors=100000 "$f" > "${f%.lean}.out" 2>&1
  echo "$f done $?" >> /tmp/claude-0/auto9/re/progress.txt
done
echo ALLDONE >> /tmp/claude-0/auto9/re/progress.txt
