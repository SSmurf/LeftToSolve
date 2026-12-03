#!/bin/bash
cd /home/user/open-math-agents; export PATH=$HOME/.elan/bin:$PATH
mkdir -p /tmp/claude-0/v10
for i in $(cut -d' ' -f1 /tmp/claude-0/auto10/hits.txt); do
  cp /home/user/full/statements/$i.lean statements/
  I=S_$(echo $i | sed 's/[^A-Za-z0-9]/_/g')
  for t in "decide" "intros;rfl" "intros;omega" "intros;simp_all" "aesop" "intros;norm_num[*]at*"; do
    f=/tmp/claude-0/v10/$i.lean
    printf 'import OMAStatements.%s\n\ntheorem OMA.solution : type_of%% @OMA.%s.main := by %s\n' $I $I "$t" > $f; cp $f proofs/$i.lean
    OMA_FC=$PWD/.oma/formal-conjectures timeout 300 tools/check.sh proofs/$i.lean /tmp/claude-0/v10/$i.json >/dev/null 2>&1
    v=$(python3 -c "import json;print(json.load(open('/tmp/claude-0/v10/$i.json'))['verdict'])" 2>/dev/null)
    if [ "$v" = accepted ]; then echo "$i OK $t" >> /tmp/claude-0/v10/res.txt; break; fi
  done
  [ "$v" = accepted ] || echo "$i FAIL" >> /tmp/claude-0/v10/res.txt
done
echo ALLDONE >> /tmp/claude-0/v10/res.txt
