#!/bin/bash
# usage: oe.sh A268150 [maxchars]  -> prints the OEIS entry (lazy blob fetch)
A=$1; cd /home/user/oeis/oeisdata && git show HEAD:seq/${A:0:4}/$A.seq 2>/dev/null | cut -c1-400 | head -c ${2:-6000}
