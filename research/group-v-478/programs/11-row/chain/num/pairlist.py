"""pairlist.py pairs|use LEG OUT: the pairs (i,k) of the further rows as text, from pairs_LEG.pkl or from the list `use` of end_LEG.pkl"""
import sys,pickle; k,l,o=sys.argv[1:]
u=sorted({(i,a) for s in pickle.load(open('row/trial/pairs_%s.pkl'%l,'rb'))['res'].values() for i,a,_ in s[1]}) if k=='pairs' else sorted(pickle.load(open('row/trial/end_%s.pkl'%l,'rb'))['use'])
open(o,'w').write(''.join('%d %d\n'%x for x in u)); print(len(u))
