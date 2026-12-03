cd /home/user/lefttosolve2/open-math-agents/.oma/formal-conjectures
export PATH=$HOME/.elan/bin:$PATH ELAN_NO_OVERRIDE_NOTICE=1
ls /tmp/claude-0/s3/short/b*.lean | xargs -P 4 -I{} sh -c 'timeout 2400 lake env lean -DmaxErrors=100000 {} > {}.out 2>&1; echo done {} >> /tmp/claude-0/s3/short/progress.txt'
