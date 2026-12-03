#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/open-math-agents/.oma/formal-conjectures
for f in /tmp/claude-0/auto5/c*.lean; do
  timeout 1200 lake env lean "$f" > "${f%.lean}.out" 2>&1
  echo "$f done $?" >> /tmp/claude-0/auto5/progress.txt
done
