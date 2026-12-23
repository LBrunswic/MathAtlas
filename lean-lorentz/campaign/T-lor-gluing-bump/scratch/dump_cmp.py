"""Compare two outputs of Dump.lean: python3 dump_cmp.py before after"""
import sys
def load(p): return {f[0]:f for f in (l.rstrip('\n').split('\t') for l in open(p,encoding='utf-8'))}
a,b=load(sys.argv[1]),load(sys.argv[2])
F=["name","module","kind","levels","typehash","telescope","valuehash","red","prot","nc","internal"]
aux=lambda n: '._proof_' in n or '.match_' in n or n.split('.')[-1].startswith('_')
print('constants',len(a),len(b))
r=sorted(set(a)-set(b)); print('removed:',len(r),'of which declared:',[n for n in r if not aux(n)]); print('  ',r)
ad=sorted(set(b)-set(a)); print('added:',len(ad))
for n in ad: print('  +',n,b[n][1],b[n][2],'auxiliary' if aux(n) else '')
c=sorted(set(a)&set(b))
m=[n for n in c if a[n][1]!=b[n][1]]; print('moved module:',len(m),m)
for i,f in enumerate(F):
    if i in (0,1,6): continue
    d=[n for n in c if a[n][i]!=b[n][i]]
    print('field',f,'diffs:',len(d),'of which declared:',[n for n in d if not aux(n)])
    for n in d: print('    ',n,a[n][i],'->',b[n][i])
v=[n for n in c if a[n][6]!=b[n][6]]; print('value changed:',len(v))
for n in v: print('    ',n,b[n][2],b[n][1])
