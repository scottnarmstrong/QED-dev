"""cover.py LIST.ix JOINED.json ENDS.json BOUNDS_DIR OUT.txt [KNOWN_LIST.ix]: for each function of a list, which theorem of QED/FourLoop/Ends covers it: for z < 1, at t = 0, at infinity, and the explicit bound for all t > 0. OPEN marks what no theorem covers. The certificates are in JOINED.json; the kernel checks them in the files of function_files.py."""
import sys,json,os
from collections import Counter
from fractions import Fraction as Fr
L,J,E,B,O=sys.argv[1:6]; rd=lambda p:[l.split() for l in open(p) if l.strip() and l[0]!='#']; lab=lambda t:(t[2],t[6],t[4],t[7] if t[4]!='0' else '')
D={x['id']:x for x in json.load(open(J))['functions']}; EN={x['id']:x for x in json.load(open(E))}; KN={lab(t):i for i,t in enumerate(rd(sys.argv[6]))} if len(sys.argv)>6 else {}
FAR=dict(square='far_rate_square',plain='far_rate (farPlain)',num='far_rate (farNum)',prod='far_rate (farProd)',grow='far_grow_rate',const='exists_const_of_shift'); BD={'square':'abs_le_square','one':'abs_le_one_of_pairings','shell':'mul_le_shell','shift':'mul_le_shell, shifted','edge':'mul_le_of_half','num':'abs_le_shell','num shift':'abs_le_of_shift'}
import re; Bof=lambda t:int(re.match(r'⟨0x[0-9a-f]+, \[[^\]]*\], \[[^\]]*\], \d+, (\d+),',t)[1]); out=[]; C=Counter(); op=[]
for t in rd(L):
    i=int(t[0]); x=D[i]; e=EN[i]; n=[int(a) for a in t[6].split(',')]; miss=x.get('missing',[]); r=lambda q:'t^(%s)'%q
    below='functions_limit' if t[4]=='0' and all(a<2 for a in n[:4]) else 'tendsto_of_labelOk' if t[4]=='C' else 'exists_shell_rate_square' if t[4]=='Q' else 'OPEN'
    shell=('exists_shell_rate_square ' if t[4]=='Q' else 'exists_shell_rate ')+r('1/4') if x['shell'] else 'exists_edge_rate '+r('-1/16') if x['edge'] else 'OPEN (%s)'%e['shell']
    far=(FAR[x['far']['form']]+('' if x['far']['form']=='const' else ' '+r(-Fr(x['far']['rate'],16)))) if x['far'] and x['far']['form'] in FAR else 'OPEN (%s)'%e['far']
    p=B+'/%d.json'%i; m=json.load(open(p)) if os.path.exists(p) else None
    bnd='%s %.1e'%(BD[x['bound']['method']],Bof(x['bound']['text'])) if x['bound'] else 'not on the path of the known set' if not miss and lab(t) in KN else 'OPEN (%s)'%(m['method'] if m else 'not computed')
    row=[below,shell,far,bnd]; C[tuple(re.sub(r' \d.*e\+?\d+$| t\^.*','',a) for a in row)]+=1; s=' | '.join([str(i),e['key'],str(KN.get(lab(t),'-'))]+row); out.append(s)
    if 'OPEN' in s: op.append(s)
open(O,'w').write('# id | label (host:powers/v/w) | number in the known set | z < 1 | t = 0 | infinity | bound for t > 0\n'+'\n'.join(out)+'\n')
print(len(out)); [print(v,*k,sep=' | ') for k,v in C.most_common()]; print('OPEN',len(op)); print('\n'.join(op))
