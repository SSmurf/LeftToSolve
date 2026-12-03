import re,os
S='/home/user/full/statements'
TAC='(first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | (intros; norm_num [*] at *) | (intros; positivity) | aesop)'
ids=[l.strip() for l in open('/tmp/claude-0/sw2/mine.txt') if l.strip()]
blocks=[]; other=[]
for i in ids:
    src=open(f'{S}/{i}.lean').read()
    imps=[l.strip() for l in src.split('\n') if l.startswith('import ')]
    if any(not x.startswith('import Mathlib') for x in imps): other.append(i); continue
    body='\n'.join(l for l in src.split('\n') if not l.startswith('import '))
    k=body.rfind('sorry')
    if k<0: other.append(i); continue
    body=body[:k]+TAC+body[k+5:]
    blocks.append(f'-- BEGIN {i}\nsection\n{body}\nend\n-- END {i}\n')
print(len(blocks),len(other)); open('other.txt','w').write('\n'.join(other))
n=0
for j in range(0,len(blocks),50):
    open(f'c{n:02d}.lean','w').write('import Mathlib\nset_option maxHeartbeats 40000\n\n'+'\n'.join(blocks[j:j+50])); n+=1
print(n)
