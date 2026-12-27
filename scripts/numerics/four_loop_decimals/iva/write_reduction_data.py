"""Writes SetFourA/Num/ReductionData{Root,Angle,Rest}.lean from cert_S.json, cert_T.json, cert_R.json.

usage: write_reduction_data.py OUTPUT_DIRECTORY"""
import json,sys,textwrap
W=sys.argv[1].rstrip('/')+'/'
NAME={'S':('Root','roots'),'T':('Angle','angle terms'),'R':('Rest','rational rest')}
def nest(d,lev=2):
    """d: {(i,j,k): c>0}; outermost variable k (index 2). Entries (gap, coefficient)."""
    if lev<0: return str(d[()])
    ks=sorted({k[lev] for k in d}); out=[]; prev=0
    for k in ks:
        out.append(f"({k-prev}, {nest({q[:lev]:c for q,c in d.items() if q[lev]==k},lev-1)})"); prev=k
    return '['+', '.join(out)+']'
def poly(T,mul):
    p={};n={}
    for i,j,k,u,v in T:
        c=mul*u; assert c%v==0; c//=v
        (p if c>0 else n)[i,j,k]=abs(c)
    return p,n
lst=nest
def main():
  for K,(nm,word) in NAME.items():
    C=json.load(open(f'cert_{K}.json')); den=C['den']; order='abcDU'
    out=[]; F={0:[],1:[]}; M={}
    for name,o,T in C['entries']:
        cof='('+', '.join(str(den.get(f,0)-o.get(f,0)) for f in order)+')'
        p,n=poly(T,3)
        if name[0]=='M': M[name[1]]=f"({cof}, 0, 0, {lst(p)}, {lst(n)})"
        else: F[name[0]].append(f"({cof}, {name[1]}, {name[2]}, {lst(p)}, {lst(n)})")
    body=''
    fill=lambda t:textwrap.fill(t,98,subsequent_indent='    ',initial_indent='  ',break_long_words=False)
    for q,(pre,comp) in enumerate((('xField','first'),('yField','second'))):
        for h,t in enumerate(F[q]):
            body+=f"/-- Piece {h} of the {comp} component of the field for the {word}. -/\ndef {pre}{nm}{h} : Piece :=\n"+fill(t)+"\n\n"
        body+=f"/-- The {comp} component of the field for the {word}. -/\ndef {pre}{nm} : List Piece :=\n"+fill('['+', '.join(f'{pre}{nm}{h}' for h in range(len(F[q])))+']')+"\n\n"
    for i in sorted(M): body+=f"/-- The coefficient of the basic integral {i} for the {word}. -/\ndef base{nm}{i} : Piece :=\n"+fill(M[i])+"\n\n"
    open(W+f'ReductionData{nm}.lean','w').write(f"""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionPiece

/-!
# The certificate for the {word}

The polynomials of the field and of the coefficients of the basic integrals. The file is generated.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Reduction

{body}end QED.FourLoop.SetFourA.Num.Reduction

end
""")
    print(K,den,sorted(M))
main()
