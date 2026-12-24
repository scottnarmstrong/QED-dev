"""adds the origin fields (text and references only; data untouched). usage: addorig.py"""
import json,os
H=os.path.dirname(os.path.abspath(__file__))+'/../'
let={'1':'unsubtracted term','A':'UV letter of the block {1,4,5}','B':'UV letter of the block {0,3,4}','P':'overall UV letter','PA':'P applied to A','PB':'P applied to B','C':'soft letter of the photon 0 (lines 0,3 decoupled)','E':'soft letter of the photon 1 (lines 1,5 decoupled)','CA':'C applied to A','EB':'E applied to B','D':'both photons soft: labels 128[(2,1,1)+(1,2,1)+(1,1,2)]','DC':'C applied to D','DE':'E applied to D'}
a2l=dict(Xa='f2a, X of 2.1',Aa='f2a, -A of 2.1',Ba='f2a, -B of 2.1',Xb='f2b, X of 2.2',AFb='f2b, part of -A with exp(-e^2 w): on-shell mass row and f_d w times Ins',ASb='f2b, part of -A with exp(-a)',Db='f2b, -D',DAb='f2b, +DA',JF='-J x F, part with exp(-e^2 w)',JS='-J x F, part with exp(-a)')
def run(x,rel,to,chk):
    J=json.load(open(H+x+'.json')); LN=J['lines']; ms=lambda p:' + '.join((str(c)+'*' if c!=1 else '')+('*'.join(l+('^%d'%k if k>1 else '') for l,k in zip(LN,e) if k) or '1') for e,c in p)
    J['term_origin']=[to[t['name']] for t in J['terms']]; J['atom_origin']=['%s = (%s)/(%s)'%(n,ms(a[0]),ms(J['P'][a[1]])) for n,a in zip(J['atomnames'],J['atoms'])]
    r={}
    for t in J['terms']:
        r.setdefault(t['u'],[]).append('U of '+t['name'])
        for a,b in t['ex']: r.setdefault(a,[]).append('exponent numerator of '+t['name']); r.setdefault(b,[]).append('exponent denominator of '+t['name'])
    J['P_origin']=['; '.join(sorted(set(r.get(i,['denominator of an atom'])))) for i in range(len(J['P']))]
    J['density_relation']=rel; J['relation_check']=chk; J['conventions']='value = prod alpha^(nu-1) * sum over terms of num * U^(-d/2) * exp(-sum A/B); coefficients are lists in powers of d; rays: alpha_i -> t^(v_i) alpha_i, t -> 0; rep and cls as in SetEThmRDefs.Ray'
    json.dump(J,open(H+x+'.json','w'),separators=(',',':'))
c1='exact, d a variable, term by term (src/ident.py); term 1 also against the Lean labels (src/bare.py)'; c2='exact, d a variable, term by term (src/ident_a2.py); the bare terms also against the Lean labels'
run('j2a','data = 2 * (density "j2 f2a" of m3/densities.txt). No factor depending on d.',let,c1); run('y2a','data = 1 * (density "y2 f2a" of m3/densities.txt). No factor depending on d.',let,c1)
g='The factor 1/N(d), N = 8(d-1)(d-2), of the text divides every table exactly and is contained in the coefficients. No factor depending on d remains.'
run('a2','data = 4 * A_d of SETE-A2-GLUING section 2, A_d = g^a + phi (g^b - J x F), phi = 1/(1+a5)^2, with (a,b,f,e) = (a1,a0,a3,a4) in g^b and J x F. '+g,a2l,c2)
run('a2a','data = 4 * g^a. '+g,a2l,c2); run('a2b','data = 4 * (g^b - J x F), variables (a0,a1,a3,a4) = (b,a,f,e), without phi. '+g,a2l,c2)
