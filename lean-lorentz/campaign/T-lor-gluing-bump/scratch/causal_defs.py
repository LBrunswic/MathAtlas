"""Causal constants whose type or (for a def) value changed, and which are used in a type of lean-lorentz."""
import sys,os
d=os.path.dirname(os.path.abspath(__file__))
L=lambda n:{f[0]:f for f in (l.rstrip('\n').split('\t') for l in open(f'{d}/{n}',encoding='utf-8'))}
a,b,l=L('causal-before.txt'),L('causal-after.txt'),L('after.txt')
used={}
for f in l.values():
    for c in filter(None,f[11].split(',')): used.setdefault(c,[]).append(f[0])
print('causal modules imported',len({f[1] for f in a.values()}),len({f[1] for f in b.values()}))
print('new modules',sorted({f[1] for f in b.values()}-{f[1] for f in a.values()}))
print('gone modules',sorted({f[1] for f in a.values()}-{f[1] for f in b.values()}))
aux=lambda n:'._proof_' in n or '.match_' in n or n.split('.')[-1].startswith('_')
ch=[n for n in a if n in b and (a[n][4]!=b[n][4] or (b[n][2]=='def' and a[n][6]!=b[n][6]))]
print('changed (type, or value of a def), declared:')
for n in sorted(ch):
    if not aux(n): print('  ',n,b[n][2],'TYPE' if a[n][4]!=b[n][4] else 'value',b[n][1],'used in',len(used.get(n,[])),'types')
print('moved', [(n,a[n][1],b[n][1]) for n in sorted(a) if n in b and a[n][1]!=b[n][1] and not aux(n)])
print('gone, declared', [n for n in sorted(a) if n not in b and not aux(n)])
print('gone and used before in a type',[n for n in {c for f in L('before.txt').values() for c in f[11].split(',') if c} if n not in b])
