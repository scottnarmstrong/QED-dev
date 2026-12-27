"""AssemblyOrders.lean: the labels with the orders of their poles, from equal.pkl."""
from equal_labels import *
import textwrap
rep,res,need,rl,rows,slope=pickle.load(open(STORE/'equal.pkl','rb'))
CTL=[1745475757945,1745475766135,1745475770230,1745493714537,1745493722727,1745493726822,1745525237353,1745525245543,1745525249638,1814196295558,1814196295574,1814197344134,1814213072518,1814213138038]
prodO=dict((int(a),int(b)) for a,b in re.findall(r'\((\d{13}), (\d+)\)',''.join(open(f).read() for f in glob.glob(W+'PoleKey/*.lean')+glob.glob(W+'Pole*.lean'))))
sol=[q for q in rep if q not in KL and q in need and need[q][0] in ('a0','a1','c0','c1')]
O=[(q,0) for q in KL]+[(q,3) for q in sol]+[(q,prodO.get(q,9)) for q in CTL if q not in KL]
print(len(KL),len(sol),len(O),[x for x in O if x[1]>3]); assert len({x[0] for x in O})==len(O)
lic=LICENSE
def lst(l): return '\n'.join(textwrap.wrap(', '.join(f'({a}, {b})' for a,b in l),96,initial_indent='  ',subsequent_indent='  ',break_long_words=False)).replace('  (','  [(',1)+']'
open(OUT+'AssemblyOrders.lean','w').write(lic+f"""public import QED.FourLoop.SetThree.Num.AssemblyKeys
public import QED.FourLoop.SetThree.Num.PoleAll.Orders

/-!
# The labels with their orders in the assembly

`poleList` has the labels that may remain after the rows are used, with the orders of their poles:
the 84 single labels of the masters, {len(sol)} masters of the certificates of the families a and c, and the
labels of the counterterms.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- **The labels with the orders of their poles.** -/
def poleList : List (ℕ × ℕ) :=
{lst(O)}

theorem poleList_bound :
    poleList.all (fun u => PoleAll.allBound u.1 u.2 || PoleKey.keyBound u.1 u.2) = true := by
  decide +kernel

theorem poleList_nodup : (poleList.map Prod.fst).Nodup := by decide +kernel

theorem mem_poleList {{κ : ℕ}} (h : some κ ∈ keyLab) : (κ, 0) ∈ poleList := by
  have h1 : keyLab.all (fun u => u.all fun κ => poleList.contains (κ, 0)) = true := by
    decide +kernel
  have h2 := List.all_eq_true.1 h1 _ h
  simpa using h2

end QED.FourLoop.SetThree.Num

end
""")
