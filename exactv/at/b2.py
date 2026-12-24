exec(open('basis_g.py').read().split("if __name__")[0])
for tr in ((0,1,5),(0,1,2),(0,1,4)):
  for sh in itertools.product((0,1),repeat=3):
    if any(s==0 for t,s in zip(tr,sh) if t<3): continue
    V_=rebase(V,tr,sh)
    if V_ is None: continue
    E,k,bad=test(V_); print(tr,sh,k,len(bad),sorted(bad)[:3],flush=True)
    if len(bad)==1 and bad[0][1]<20:
        w=bad[0][2]; at=atoms_of(V_); names=AN[1:10]; oU=order(UG,w); oA=[order(at[z],w)-oU if at[z] else 0 for z in names]; base=sum(a*b for a,b in zip(NU,w))-2*oU
        print('  V',V_[:7]); print('  atom orders',dict(zip(names,oA)),'base',base)
        lo={e:c for e,c in E.to_dict().items() if base+sum(int(a)*b for a,b in zip(e[1:10],oA))<0}; Lp=AT.from_dict(lo); print('  order -1 part:',Lp.factor())
