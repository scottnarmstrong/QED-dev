import sys; fam=sys.argv[1]; sys.argv=['scan.py',fam,'1','0/1']
exec(open('scan.py').read().split("def emb(")[0])
print('f3'+fam,{k:(x.kind,sorted(x.set)) for k,x in e.items()})
for t in fo:
    ir=[x for x in t if x.kind=='IR']
    if not ir: continue
    for w_,sp in parts(t):
        S=[sorted(b) for k,b in sp if k=='S']; 
        for x in ir:
            soft=[l for l in f.L if l not in x.set]
            print('  forest',''.join(y.name for y in t),w_,'letter',x.name,'soft lines',soft,'sharp blocks',S)
