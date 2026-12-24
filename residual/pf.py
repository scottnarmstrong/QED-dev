import json,sys,sympy as sp
nm=sys.argv[1]; d=sp.Symbol('d'); ks={}
import glob
for f in sorted(glob.glob(f'sc_{nm}_*.json')):
    n=int(f.split('_')[2][:-5]); 
    for l,v in json.load(open(f)): ks.setdefault(tuple(l),{})[n]=v
for l,v in ks.items(): print(l,v,sp.factor(sp.interpolate(list(v.items()),d)))
