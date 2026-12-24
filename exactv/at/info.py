from gauss import *
for x in 'ibhj':
    try: F=FX(x)
    except Exception as e: print(x,'no pkl',e); continue
    print('==',x,'V',F['f']['V'],'m2',F['f']['m2'],'nu',F['f']['nu'],'tads',F['f']['tads'],'#T',len(F['f']['T']))
    for k in ('fI','fG'):
        if F.get(k): print(k,'nu',F[k]['nu'],'tads',F[k]['tads'],'#T',len(F[k]['T']),'V',F[k]['V'])
    print('els',F['els']); print('forests',F['forests']); print({k:F.get(k) for k in ('L','SEL','AB')}); print('UF blocks',list(F['UF'])); print('SB',str(F['SB'])[:900])
