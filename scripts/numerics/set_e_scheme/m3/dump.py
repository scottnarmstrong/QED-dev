from dens import *
for k,nm in (('t','j2'),('S','y2')):
    for f in (f2a,f2b):
        print(f'## {nm} {f.__name__}')
        for z in f(k):
            fr=lambda a,b:f'({a})' if b==one else f'({a})/({b})'
            print(z['name'],'sign',z['sign'],'c',z['c'],'nu',z['nu'],'\n  U:',' ; '.join(map(str,z['Us'])),'\n  E:',' + '.join(fr(a,b) for a,b in z['E']),'\n  vars:',{n:fr(a,b) for n,(a,b) in z['v'].items()},'\n  M:',str(z['M']))
