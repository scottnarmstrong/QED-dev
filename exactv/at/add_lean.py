"""add the Lean correspondence of every term (checked mod p by leandef.py / leandef_b.py) and, for f3g, the origin fields (f3g.json -> f3g_v2.json, numbers unchanged)"""
import json,sys
def lean_g(nm):
    X=dict(zip(['1','P','Q','A','PA','QA','D','AD'],['one','p','q','a','pa','qa','d','ad']))
    if nm=='A': return 'fgTerm .a, the part exp(-fgEX .a) * fgLead .a'
    if nm=='A:os': return 'fgTerm .a, the part exp(-fgEX .d) * aeval fgDel * (u f + rho)'
    if nm=='A:fw': return 'fgTerm .a, the part exp(-fgEX .a) * (-u f aeval fgDel)'
    return 'fgTerm .%s'%X[nm]
def lean_i(nm):
    c=nm.endswith('C'); u=(nm[:-1] if c else nm) or 'one'; u={'1':'one'}.get(u,u)
    return 'iTerm .%s %s'%(u.lower() if u!='one' else 'one','true' if c else 'false')
def lean_b(nm):
    base=nm.split(':')[0]; a='A' in base; S=base.replace('A','') or 'one'; S={'1':'one'}.get(S,S).lower()
    if not a: return 'bTerm .%s false'%S
    part={'':'exp(-bEA) part removed: the part exp(-alpha_2) * aeval bOpA(bCoreNum)', ':os':'the part exp(-bEA) * aeval bIns * (bShF + bShR)', ':fw':'the part exp(-alpha_2) * (-aeval bIns * bShF)'}[nm[len(base):]]
    return 'bTerm .%s true, %s'%(S,part.replace('exp(-bEA) part removed: ',''))
REL={'g':'sum over terms of (num-value * prod alpha^(nu-1) * U^(-d/2) * exp(-sum ex)) = scale * fgSharp d alpha, term by term as listed in term_lean; the factor 1/prod Gamma(nu_i) = 1/2 is omitted in both (family constant setEConst d / 2)',
     'i':'sum over terms = scale * iSharp d alpha, term by term as in term_lean; 1/prod Gamma = 1/2 omitted in both (iConst = setEConst d / 2)',
     'b':'sum over terms = scale * bSharp d alpha, term by term as in term_lean (bScale included in the Lean term); 1/prod Gamma = 1/2 omitted in both',
     'j':'not compared with a Lean definition (no jSharp transcription); compared with the scan pieces only'}
CHK={'g':'leandef.py g','i':'leandef.py i','b':'leandef_b.py','j':None}
def add(fn,x,out):
    J=json.load(open(fn)); f={'g':lean_g,'i':lean_i,'b':lean_b}.get(x)
    J['term_lean']=[f(t['name']) if f else '' for t in J['terms']]; J['lean_relation']=REL[x]
    J['lean_check']=('each term (os/fw parts separately) divided by its Lean piece = scale, mod 2^61-1 at d=4 and 3 random d, by '+CHK[x]+' (transcription of the Lean definitions with the Lean label tables; gOpPow replaced by Gaussian moments). Evidence, not a proof.') if CHK[x] else 'none'
    json.dump(J,open(out,'w'),separators=(',',':'))
if __name__=='__main__':
    for x in 'ibj': add('f3%s.json'%x,x,'f3%s.json'%x)
