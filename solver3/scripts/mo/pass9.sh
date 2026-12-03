#!/bin/bash
cd /tmp/claude-0/s3/mo
python3 rej11.py > rej11.log 2>&1
(cd /home/user/lefttosolve2/open-math-agents && git fetch -q --depth 1 origin main && git ls-tree --name-only FETCH_HEAD statements/ | sed 's#statements/##; s#\.lean$##' ) > main_ids_now.txt
python3 fut9prep.py > fut9/prep.log 2>&1
python3 fut9/scan.py > fut9/scan.log 2>&1
python3 fut9/fetch2.py > fut9/fetch.log 2>&1
echo PASS9 DONE; cat rej11.log fut9/prep.log fut9/scan.log fut9/fetch.log | tail -12
