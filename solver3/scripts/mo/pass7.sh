#!/bin/bash
cd /tmp/claude-0/s3/mo
python3 rej9.py > rej9.log 2>&1
(cd /home/user/lefttosolve2/open-math-agents && git fetch -q --depth 1 origin main && git ls-tree --name-only FETCH_HEAD statements/ | sed 's#statements/##; s#\.lean$##' ) > main_ids_now.txt
python3 fut7prep.py > fut7/prep.log 2>&1
python3 fut7/scan.py > fut7/scan.log 2>&1
python3 fut7/fetch2.py > fut7/fetch.log 2>&1
echo PASS7 DONE; cat rej9.log fut7/prep.log fut7/scan.log fut7/fetch.log | tail -12
