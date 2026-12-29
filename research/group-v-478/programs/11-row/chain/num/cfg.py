"""cfg.py: the data of one set for the numerical programs, from the file named in ROWSET. The programs run in the folder of the set (w/, src/, row/)."""
import json,os,pickle,sys
CF=json.load(open(os.environ['ROWSET'])); NB,NA=CF['rows']['below']['system'],CF['rows']['above']['system']; TAD=CF['numbers']['constant']; NALL=sum(1 for l in open('w/B1.ix') if l.strip()); FUN=CF['numbers']['functions']
def union(): c=pickle.load(open('row/clo.pkl','rb')); return sorted(set(c[0])|set(c[1]))
def lines(): return [l.split('|') for l in open(FUN) if l[0]!='#' and l.strip()]
def target():
    """the coefficients of the target, for the numbers of the path functions"""
    from flint import fmpq
    new={i:a for a,i in enumerate(union())}; C=pickle.load(open('w/coefv.pkl','rb')); K={int(a):int(c) for a,b,c in (l.split() for l in open('w/link123.txt') if l[0]!='#')}; o={}
    for k,c in C.items():
        if c: i=new[K[k]]; o[i]=o.get(i,fmpq(0))+fmpq(c.numerator,c.denominator)
    return {i:x for i,x in o.items() if x!=0}
