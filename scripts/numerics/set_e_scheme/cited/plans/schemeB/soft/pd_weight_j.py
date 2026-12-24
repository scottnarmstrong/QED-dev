"""f3j, forests PD, PAD, PDC, PADC: support weights along D (own check of plans/f3jsharpaudit/AUDIT.md section 5).
Numerator of f3j in block variables (plans/f3jdom/P.pkl, read only): exponents (d,u,v,w,x,y,z,t). D-weight = y + z + 2v + 2w (critical 2, the D face).
[N]_3 = part of degree 3 in (u,v) (the P operation); N_D = D letter (degree in (u,v))."""
import sys,os; sys.path.insert(0,'QED-he6/plans/f3jdom'); os.chdir('QED-he6/plans/f3jdom')
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from pieces import P,Pl,Dt,lead,R
wt=lambda k:k[5]+k[6]+2*k[2]+2*k[3]
P3=Pl(P); print('N: terms',len(P.to_dict()),' min D-weight of N',min(map(wt,P.to_dict())),' (critical 2)')
print('[N]_3 (P part): terms',len(P3.to_dict()),' min D-weight',min(map(wt,P3.to_dict())),' -> T_D of the P term is 0 (and of its C, which only lowers nothing: C acts after D)')
print('D letter N_D: max degree in (u,v)',max(k[1]+k[2] for k in Dt.to_dict()),' (P needs 3) -> P applied after D gives 0')
print('control: lead_D(N) = lead_D(N_D) nonzero:',lead(P)==lead(Dt) and len(lead(P).to_dict())>0)
# P(Delta): part of degree 2 in v of the reduced insertion Delta (delta_table, monomials v^j w^k y^b z^c); D-weight y+z+2v+2w
import ast
Dl=[l for l in open('QED-he6/plans/f3jsharpaudit/delta_table.snapshot.txt') if l.startswith('(')]
mon=[ast.literal_eval(l.split(')')[0]+')') for l in Dl]
wD=lambda m:m[2]+m[3]+2*m[0]+2*m[1]
P2=[m for m in mon if m[0]==2]
print('Delta: monomials',len(mon),' min D-weight',min(map(wD,mon)),'; P(Delta) (v-degree 2): monomials',len(P2),' min D-weight',min(map(wD,P2)))
print('A acts on (u,x) only with coefficients free of (v,w,y,z): it does not change D-weights, so PA terms have D-weight >= min(5, that of P(Delta)) > 2')
