#!/bin/bash
# usage: show.sh DOCN CODEN ids...
D=$1; C=$2; shift 2
for i in "$@"; do echo "=== $i"; python3 - "$i" "$D" "$C" <<'E'
import sys,re
s=open('/home/user/open-math-agents/statements/oeis-%s.lean'%sys.argv[1]).read()
D=int(sys.argv[2]);C=int(sys.argv[3])
m=re.search(r'/-!(.*?)-/',s,re.S)
doc=m.group(1).strip() if m else ''
code=s[m.end():].strip() if m else s
code=re.sub(r'/--.*?-/\n?','',code,flags=re.S)
print(doc[:D]); print('--code--'); print(code[:C])
E
done
