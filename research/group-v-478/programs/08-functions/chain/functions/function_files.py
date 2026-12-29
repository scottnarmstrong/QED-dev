"""function_files.py SET.json OUT: the library files about the functions of a set: families, identities, limits, table of the functions, checks at both ends, explicit bounds, and the functions as combinations of the hosts.
SET.json: name ("set 3", for the comments), part ("" = the files stand in GroupV; else a folder and namespace of its own below GroupV, for example "OtherFive"), labels (folder of FunctionLabels, for part ""),
 list (functions: id lines host mask kind dots powers name conv; kind 0: no numerator, C: one numerator v.w, Q: its square), data (certificates, form see set3_data.py), lean (folder GroupV with Hosts.lean and Bases.lean), bounds (a file for the bounds as numbers, for the programs of the rows; optional), bound_lines (largest number of lines of theorems in one file of bounds, 1000 if missing; 700 keeps files with new numerators below a minute).
Nothing here belongs to a certain set. The certificates are only copied: the kernel checks them. What the theorems of the library do not cover is refused with a message."""
import sys,os,re,json,itertools,textwrap
from fractions import Fraction as Fr
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/..')
import lay; lay.D=HERE+'/templates/'
S=json.load(open(sys.argv[1])); OUT=sys.argv[2].rstrip('/')+'/'; NAME=S['name']; PART=S.get('part',''); FOLD=PART+'/' if PART else ''; NS='QED.FourLoop.GroupV'+('.'+PART if PART else '')
rel=lambda p:p if p[0]=='/' else os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])),p)
T=[l.split() for l in open(rel(S['list'])) if l.strip() and l[0]!='#']; DATA=json.load(open(rel(S['data']))); DAT={x['id']:x for x in DATA['functions']}
# ---------------------------------------------------------------- numbers in words, line breaks
ONES='zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen'.split(); TENS='twenty thirty forty fifty sixty seventy eighty ninety'.split()
def word(n):
    if n<20: return ONES[n]
    if n<100: return TENS[n//10-2]+('-'+ONES[n%10] if n%10 else '')
    if n<1000: return ONES[n//100]+' hundred'+(' and '+word(n%100) if n%100 else '')
    return str(n)
def some(n,what): return '%s %s%s'%(word(n),what,'' if n==1 else 's')
L_=lambda x:'['+', '.join(map(str,x))+']'
def greedy(ws,ind,first=None,w=100,room=1):
    """words with a blank after each; a new line starts if the next word would pass w - room"""
    o=[]; cur=ind if first is None else first
    for t in ws:
        if len(cur)+len(t)+room>w and cur.strip(): o.append(cur.rstrip()); cur=ind
        cur+=t+' '
    return '\n'.join(o+[cur.rstrip()])
def para(t,ind=0,w=98): return '\n'.join(textwrap.wrap(' '.join(t.split()),w,initial_indent=' '*ind,subsequent_indent=' '*ind,break_long_words=False,break_on_hyphens=False))
commas=lambda l:[str(x)+(',' if i<len(l)-1 else '') for i,x in enumerate(l)]
# ---------------------------------------------------------------- families and labels
def parse(t):
    v=[]; i=0
    while i<len(t): k=1 if t[i]=='0' else 2; v.append(int(t[i:i+k])); i+=k
    assert len(v)==4; return tuple(v)
def hosts():
    s=open(rel(S['lean'])+'/Hosts.lean',encoding='utf8').read(); h={}
    for m in re.finditer(r'def host(\d+) : Sec := ⟨11, 3, \[(.*?)\]⟩\n\n',s,re.S): h[int(m[1])]=[(int(a),int(b),[int(x) for x in u.split(',')],[int(x) for x in v.split(',')]) for a,b,u,v in re.findall(r'⟨(-?\d+), (-?\d+), \[([^\]]*)\], \[([^\]]*)\]⟩',m[2])]
    assert sorted(h)==list(range(17)) and all(len(v)==14 for v in h.values()); return [h[k] for k in range(17)]
FAM=hosts(); NEW=[]; FN=[]
for t in T:
    f=int(t[2]); n=[int(x) for x in t[6].split(',')]; d=DAT[int(t[0])]; assert len(n)==14 and not any(n[11:]) and min(n)>=0,t
    if t[4]!='0':
        if t[4] not in 'CQ': sys.exit('function %s: a numerator of the kind %s has no theorem at the ends'%(t[0],t[4]))
        v,w=[parse(x) for x in t[7].split('.')]
        if d['far'].get('exchanged'): v,w=w,v
        if (f,v,w) not in NEW: NEW.append((f,v,w)); FAM.append(FAM[f][:11]+[(0,0,[2*x for x in v]+[0],list(w)+[0])]+FAM[f][12:])
        f=17+NEW.index((f,v,w)); n[11]=-1 if t[4]=='C' else -2
    FN.append((f,n,bool(int(t[8])),d))
NF=len(FN); NFAM=len(FAM); NUMS=[i for i in range(NF) if FN[i][0]>=17]; PLAIN=[i for i in range(NF) if FN[i][0]<17]; SQ=[i for i in NUMS if FN[i][1][11]==-2]; ONE=[i for i in NUMS if i not in SQ]; ext=lambda f,a:FAM[f][a][2][4]; B2=('false','true')
key=lambda f,n:(f<<56)|sum((x+6)<<(4*a) for a,x in enumerate(n)); assert all(max(n)<10 for _,n,_,_ in FN) and len({key(f,n) for f,n,_,_ in FN})==NF,'two functions with the same label'
CST=[i for i in range(NF) if FN[i][3]['far']['form']=='const']; assert all(FN[i][2] for i in CST); on=lambda n:[a for a in range(11) if n[a]>0]
def rate(i): return 160 if i in CST else FN[i][3]['far']['rate']      # constant functions: the rate has no meaning
# ---------------------------------------------------------------- the identities 2 v.w = combination of the forms of the host + c + e z
def solve(A,b):
    m=[[Fr(x) for x in r]+[Fr(y)] for r,y in zip(A,b)]; n=len(A[0]); piv=[]; k=0
    for c in range(n):
        p=next((r for r in range(k,len(m)) if m[r][c]),None)
        if p is None: continue
        m[k],m[p]=m[p],m[k]; q=m[k][c]; m[k]=[x/q for x in m[k]]
        for r in range(len(m)):
            if r!=k and m[r][c]: g=m[r][c]; m[r]=[x-g*y for x,y in zip(m[r],m[k])]
        piv.append(c); k+=1
    assert len(piv)==n and not any(r[n] for r in m[k:]),'the product is not a unique combination of the forms of the host'; return [m[r][n] for r in range(n)]
def identity(f,v,w):
    """(coefficients of the 14 forms, constant, coefficient of z); line = q^2 + mass^2, p^2 = -z"""
    q=lambda u,x:[u[a]*x[b]+(u[b]*x[a] if a!=b else 0) for a in range(5) for b in range(a,5)]; V=[2*x for x in v]+[0]; W=list(w)+[0]; F=[q(x[2],x[3]) for x in FAM[f]]
    A=[[F[a][r] for a in range(14)] for r in range(14)]; x=solve(A,q(V,W)[:14]); assert all(y.denominator==1 for y in x); x=[int(y) for y in x]      # the last monomial is p^2
    return x,-sum(x[a]*FAM[f][a][0] for a in range(14)),sum(x[a]*F[a][14] for a in range(14))
IDS=[identity(*k) for k in NEW]
for (f,v,w),(x,c,e) in zip(NEW,IDS): assert all(FAM[f][a][1]==0 for a in range(14))
TERMS={}      # function -> terms of its row in endRows
def ident():
    par=lambda c:'(%d)'%c if c<0 else str(c); ch=[]
    for h,((f,v,w),(x,c,e)) in enumerate(zip(NEW,IDS)): ch.append('  endC s %d %d %s %s [%s]'%(17+h,f,par(-e),par(c),', '.join('(%d, %d)'%(a+2,y) for a,y in enumerate(x) if y)))
    rows=[]
    for q,i in enumerate(NUMS):
        f,n,_,_=FN[i]; g=NEW[f-17][0]; x,c,e=IDS[f-17]; m=n[:11]+[0]+n[12:]; k=lambda a:key(g,[y-(b==a) for b,y in enumerate(m)]); t=[(k(-1),0,c)]*(c!=0)+[(k(-1),1,e)]*(e!=0)+[(k(a),0,y) for a,y in enumerate(x) if y]
        if i in SQ:      # the square of the combination, like terms together
            d={}; u=[((),0,c),((),1,e)]+[((a,),0,y) for a,y in enumerate(x)]
            for A,p,y in u:
                for B,q2,z in u: d[tuple(sorted(A+B)),p+q2]=d.get((tuple(sorted(A+B)),p+q2),0)+y*z
            t=[(key(g,[y-A.count(b) for b,y in enumerate(m)]),p,y) for (A,p),y in d.items() if y]
        its=['(%d, %d,'%(i,key(f,n))]+[('[' if j==0 else '')+'(%d, %d, %d)'%y+(',' if j<len(t)-1 else '])'+(',' if q<len(NUMS)-1 else '')) for j,y in enumerate(t)]
        o=[]; l='  '
        for s in its:
            if len(l)+len(s)>98: o.append(l.rstrip()); l='    '
            l+=s+' '
        rows.append('\n'.join(o+[l.rstrip()]))
        TERMS[i]=t
    return ',\n'.join(ch),rows
# ---------------------------------------------------------------- ranks of the sets of lines
def bases():
    s=open(rel(S['lean'])+'/Bases.lean',encoding='utf8').read(); return [[sum(1<<x for x in b) for b in json.loads(re.search(rf'def bases{k} .*?:= (\[.*?\]\])',s,re.S)[1])] for k in range(17)]
BASES=bases(); BITS=[bin(x).count('1') for x in range(2048)]; bits=BITS.__getitem__
def ranks(k): return sum(max(bits(T&b) for b in BASES[k])<<(4*T) for T in range(2048))      # the rank is the largest number of lines in a base
def cover(k,R):
    need=[R>>(4*T)&15 for T in range(2048)]; left=set(range(2048)); o=[]
    while left: b=max(BASES[k],key=lambda b:sum(bits(T&b)>=need[T] for T in left)); left-={T for T in left if bits(T&b)>=need[T]}; o.append(b)
    return o
def rank_tables():
    s='/-- The numbers of the bits of all numbers below `2048`, with four bits for each. -/\ndef bitTable : ℕ :=\n  '+hex(sum(bits(T)<<(4*T) for T in range(2048)))+'\n\n/-- The table of the numbers of bits passes its check. -/\ntheorem bitTable_ok : popcOk 11 bitTable = true := by decide +kernel\n\n'
    for k in range(17):
        R=ranks(k); s+=f'/-- The masks of some bases of the host {k}. -/\ndef maskList{k} : List ℕ := [\n{greedy(commas(cover(k,R)),"  ",room=2)}]\n\n/-- The ranks of the sets of lines of the host {k}. -/\ndef rankTable{k} : ℕ :=\n  {hex(R)}\n\n'
        s+=f'/-- The table of ranks of the host {k} passes its check. -/\ntheorem rankTable{k}_ok : rankOk 11 (baseTable {k}) rankTable{k} = true :=\n  rankOk_of_fast bitTable_ok (ms := maskList{k}) (by decide +kernel) (by decide +kernel)\n\n'
    return s
# ---------------------------------------------------------------- the certificate that a label without numerator has no pole for z < 1
def nopole(i,maxit=4000):
    f,n,_,_=FN[i]; o=on(n); mask=sum(1<<a for a in o); cs=[j for j,b in enumerate(BASES[f]) if b&~mask==0]; ph=[a for a in o if FAM[f][a][0]==0]
    if any(n[a]!=1 for a in ph): sys.exit('function %d: a photon with a power above 1 has no theorem (Prob.mixOk)'%FN[i][3]['id'])
    p=next(j for j in cs if all(BASES[f][j]>>a&1 for a in ph)); L=[[a for a in range(11) if b>>a&1] for b in BASES[f]]; load=[0]*11; ws={}
    for c in range(1,maxit+1):
        cost=lambda j:sum(8.0**(2*(load[a]+1)-c*n[a]) if 2*(load[a]+1)-c*n[a]<300 else 1e300 for a in L[j]); j=min(cs,key=cost); ws[j]=ws.get(j,0)+1
        for a in L[j]: load[a]+=1
        if all(2*load[a]<c*n[a] for a in o): return p,sorted(ws.items())
    sys.exit('function %d: no certificate for z < 1'%FN[i][3]['id'])
def function_list():
    lines=[]
    for q,i in enumerate(PLAIN):
        p,w=nopole(i); t=['(%d, %d, [(%d, %d)'%((key(*FN[i][:2]),p)+w[0])+(',' if len(w)>1 else '')]+['(%d, %d)'%x+(',' if m<len(w)-2 else '') for m,x in enumerate(w[1:])]; t[-1]+='])'+(',' if q<len(PLAIN)-1 else '')
        lines.append(greedy(t,'    ','  ',room=0))
    return lines
# ---------------------------------------------------------------- rows of the checks at the ends
fm=lambda cs:'['+', '.join('(%d, [%s])'%(w,', '.join('(%d, %d)'%tuple(y) for y in l)) for w,l in cs)+']'
def flat(i,den,up,cs,far):
    f,n,_,_=FN[i]; ls=[(a,den*n[a],ext(f,a)!=0) for a in on(n)]; m=lambda p:sum(1<<a for a,x,e in ls if p(e)); T='['+', '.join(f'⟨{a}, {x}, {B2[e and not far]}, {B2[e and far]}⟩' for a,x,e in ls)+']'
    L=', '.join(f'({1<<a}, {x}, {x if e and not far else 2*x})' for a,x,e in ls); M=', '.join('(%d, %d)'%(w,sum(1<<a for a,_ in l)) for w,l in cs)
    return f'⟨⟨{den}, {T}, {up}, [{M}]⟩, [{L}], {m(lambda e:1)}, {m(lambda e:e) if far else 0}, {0 if far else m(lambda e:e)}, {m(lambda e:far or not e)}, {2*den}, {8*den}⟩'
num=lambda i:next((a for a in range(11,14) if FN[i][1][a]<0),None)
def check_circuits(i,cs,want=None):
    """the circuits are exact: the sum of the lines is the form `want` (loop part)"""
    f=FN[i][0]
    for w,l in cs: assert w>0 and [sum(c*FAM[f][a][2][j] for a,c in l) for j in range(4)]==list((want or [0]*4)[:4]),('circuit',i,l)
def lab(i):
    s=FN[i][3]['shell']; b=num(i); f=FN[i][0]; assert s and 4*s['up']==s['D'],('the rate at the shell is not 1/4',FN[i][3]['id'])
    if b is not None: check_circuits(i,s['v'],FAM[f][b][2]); check_circuits(i,s['w'],FAM[f][b][3])
    return f"⟨{s['D']}, {s['up']}, {'none' if b is None else 'some %d'%b}, {fm(s['v'])}, {fm(s['w'])}⟩",flat(i,s['D'],s['up'],s['v']+s['w'],False)
def shell_row(i): return '(%d, %s, %s)'%((i,)+lab(i))
def edge_row(i):
    e=FN[i][3]['edge']; assert FN[i][0]<17 and 16*sum(w for w,_ in e['lines'])==e['D'],('edge',FN[i][3]['id']); return f"({i}, {e['D']}, {[tuple(x) for x in e['lines']]}, {flat(i,e['D'],0,[(w,[(a,1)]) for w,a in e['lines']],False)})"
def far_row(i):
    r=FN[i][3]['far']; D=r['D']; f,n,_,_=FN[i]; b=num(i); E=lambda cs:flat(i,D,0,cs,True); total=lambda c:sum(w for w,_ in c)
    if b is not None: v,w=FAM[f][b][2:4]; check_circuits(i,r['v'],v); check_circuits(i,r['w'],w)
    for x in ('R','R1','cc','cw','vc'): check_circuits(i,r.get(x,[])); assert all(sum(c*ext(f,a) for a,c in l)==1 for _,l in r.get(x,[]))
    if r['form']!='grow': assert 16*total(r['R'])==r['rate']*D,('rate',FN[i][3]['id'])
    if r['form']=='plain':
        assert all(-4<=c<=4 for _,l in r['R'] for _,c in l); return f"({i}, {D}, {total(r['R'])}, {fm([(w,[(a,c+4) for a,c in l]) for w,l in r['R']])}, {E(r['R'])})"
    if r['form'] in ('num','square'): return f"⟨{i}, {D}, {total(r['R'])}, {b}, {fm(r['R'])}, {fm(r['v'])}, {fm(r['w'])}, {E(r['R']+r['v']+r['w'])}⟩"
    if r['form']=='prod': assert [r['factor']*x for x in FAM[f][r['line']][2]]==list(v); return f"⟨⟨{i}, {D}, {total(r['R'])}, {b}, {fm(r['R'])}, {fm(r['v'])}, {fm(r['w'])}, {E(r['R']+r['v']+r['w'])}⟩, {r['line']}, {r['r']}, {r['factor']}, {r['a']}, {r['b']}, {fm(r['R1'])}, {E(r['R1']+[(r['r'],[(r['line'],1)])])}⟩"
    assert r['form']=='grow' and -16*r['g']==r['rate']*D,r['form']; return f"⟨{i}, {D}, {r['g']}, {b}, {r['a']}, {r['b']}, {fm(r['v'])}, {fm(r['w'])}, {fm(r['cc'])}, {fm(r['cw'])}, {fm(r['vc'])}, {E(r['v']+r['w'])}, {E(r['cc'])}, {E(r['cw']+r['w'])}, {E(r['vc']+r['v'])}⟩"
def shift(i):
    f,n,_,_=FN[i]
    for c in sorted(itertools.product((-1,0,1),repeat=4),key=lambda c:sum(map(abs,c))):
        if all(sum(x*y for x,y in zip(c,FAM[f][a][2][:4]))+ext(f,a)==0 for a in on(n)): return list(c)
    sys.exit('function %d: no shift removes the external momentum'%FN[i][3]['id'])
row=lambda s:greedy(s.split(' '),'    ','  ')
LONGEST=40000      # characters of the list of the identities that stays one definition; the one of set 3 is shorter
MANY=NF>500        # a large set: long lists in parts, the table of the functions also as one number, linear checks
PART_CHARS=6000      # of one definition with a long list: Lean's elaborator has a limit
def text_parts(rows,size=PART_CHARS):
    """rows (texts that end with a comma, but the last) in lists of at most `size` characters"""
    P=[[]]; n=0
    for x in rows:
        if P[-1] and n+len(x)>size: P.append([]); n=0
        P[-1].append(x); n+=len(x)
    return P
def appended(name,m,arg=''):
    """name1 ++ (name2 ++ (... ++ name m)), so that an entry of a late part is found fast"""
    return greedy(['('*(1<q<m)+f'{name}{q}{arg}'+(' ++' if q<m else ')'*(m-2)) for q in range(1,m+1)],'  ',room=0)
def split(name,ty,doc,key1,rows,flag,key2,key3,many):
    """values for one list, or for a list in parts for a large set"""
    if not many: return {flag:False,key1:'\n'.join(rows)}
    P=text_parts(rows); return {flag:True,key2:'\n'.join(f'/-- {doc}, part {q}. -/\ndef {name}{q} : List ({ty}) := [\n'+'\n'.join(x).rstrip(',')+']\n' for q,x in enumerate(P,1)),key3:appended(name,len(P))}
BOUND_TERMS=1500      # numbers of the regions in one file of explicit bounds of a large set: about 0.03 s for each
REGION_TERMS=240      # terms of the regions of squared numerators in one file, about 0.2 s for each; a region with .mono counts twice, it needs more memory
CHANGES=18      # changes in one theorem of a large set (memory of the kernel)
SETS=12000      # sets of lines (2 ^ lines for each function) in one theorem of a large set: about 17 s; two such theorems in a file
def weighed(I,limit=SETS):
    """functions in order, in lists whose checks run over at most `limit` sets of lines"""
    P=[[]]; s=0
    for i in I:
        w=2**len(on(FN[i][1]))
        if P[-1] and s+w>limit: P.append([]); s=0
        P[-1].append(i); s+=w
    return P if P[0] else []
def part_file(W,path,imports,head,opens,tables): W({path:'EndPart'},imports=''.join(f'public import {NS}.{x}\n' for x in imports),head=head,opens=opens,tables=tables)
def nested(ws): return greedy(['('*(0<q<len(ws)-1)+w+(' ++' if q<len(ws)-1 else ')'*(len(ws)-2)) for q,w in enumerate(ws)],'  ',room=0)
def conj(name,s,m,arg=''): return greedy([('exact ⟨' if q==1 else '')+f'{name}{q}_{s}{arg}'+('⟩' if q==m else ',') for q in range(1,m+1)],'    ','  ',room=0)
def many_parts(W,F,ch,rows):
    """the identities of a large set: the changes, their checks, the rows, the theorem"""
    ty='ℕ × ℕ × List (ℕ × ℕ × ℤ)'; op='open QED.DimReg QED.DimReg.GaussCert'; imp=[]
    C=parts([x if x.endswith(',') else x+',' for x in ch.split('\n')],CHANGES); c=len(C); assert all(x.startswith('  endC s ') for p in C for x in p)
    W({F('EndChanges'):'EndChanges'},chgparts='\n'.join(f'/-- The changes of the families, part {q}. -/\ndef endChg{q} (s : ℤ) : List Chg := [\n'+'\n'.join(p).rstrip(',')+']\n' for q,p in enumerate(C,1)),chgnames=appended('endChg',c,' s'))
    for g,qs in enumerate(parts(list(range(1,c+1)),2),1):
        imp.append('EndChangeChecks%d'%g); part_file(W,F(imp[-1]),['EndChanges'],f'# The checks of the changes of the families of {NAME}, part {g}\n\nThe changes in '+' and '.join('`endChg%d`'%q for q in qs)+' pass their check, for both signs of the external square.\n',op,''.join(f"/-- The changes of the list `endChg{q}` pass their check, for both signs. -/\ntheorem endChg{q}_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg{q} s,\n    (probS s).chOk ((probS s).tab m.k') m = true := by\n  decide +kernel\n\n" for q in qs))
    P=text_parts(rows); m=len(P)
    for g,qs in enumerate(parts(list(range(1,m+1)),3),1):
        imp.append('EndIdentRows%d'%g); part_file(W,F(imp[-1]),['EndChanges'],f'# The identities of the functions with a numerator, part {g}\n\n* '+', '.join('`endRows%d`'%q for q in qs)+': the rows of the identities; each list has the theorem that its rows pass the check `rowOk`\n  and that the labels on the right side belong to the hosts.\n',op,''.join(f'/-- The identities, part {q}. -/\ndef endRows{q} : List ({ty}) := [\n'+'\n'.join(P[q-1]).rstrip(',')+f']\n\n/-- The rows of this list pass their check, for both signs. -/\ntheorem endRows{q}_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ r ∈ endRows{q}, rowOk s r = true := by\n  decide +kernel\n\n/-- The labels on the right side of a row of this list belong to the hosts. -/\ntheorem endRows{q}_host : ∀ r ∈ endRows{q}, ∀ u ∈ r.2.2, u.1 / 16 ^ 14 < 17 := by\n  decide +kernel\n\n' for q in qs))
    W({F('EndIdent'):'EndIdentMany'},imports=''.join(f'public import {NS}.{x}\n' for x in imp),rownames=appended('endRows',m),chgproofs=conj('endChg','ok',c,' s hs'),rowproofs=conj('endRows','ok',m,' s hs'),hostproofs=conj('endRows','host',m))
def table(name,ty,doc,rows,check=None): return f'/-- {doc} -/\ndef {name} : List ({ty}) := [\n'+',\n'.join(map(row,rows))+']\n\n'+f'/-- All rows of this list pass their check. -/\ntheorem {name}_ok : {name}.all {check} = true := by decide +kernel\n\n'
def parts(l,size):
    if not l: return []
    m=-(-len(l)//size); c=-(-len(l)//m); return [l[a:a+c] for a in range(0,len(l),c)]
def cases(names):
    """pattern of h for a left nested alternative of rows; names: (list or name of the single row, theorem, single, last)"""
    P=[('h1' if s else '⟨r, hr, h1⟩') for _,_,s in names]; m=len(P); s=['('*max(m-2,0)+P[0]]
    if m==1: s=[P[0]]
    for j in range(1,m): s.append(P[j]+(')' if j<m-1 else ''))
    return s
# ---------------------------------------------------------------- explicit bounds
Bof=lambda t:int(re.match(r'⟨0x[0-9a-f]+, \[[^\]]*\], \[[^\]]*\], \d+, (\d+),',t)[1])
def shifted(i,c,numer):
    """the family of the function i after a shift; lines that the function does not use and that are not on the mass shell get mass one and no external momentum"""
    f,n,_,_=FN[i]; g=lambda w:list(w[:4])+[w[4]+sum(x*y for x,y in zip(c,w[:4]))]; o=[]
    for a,(A,B,u,v) in enumerate(FAM[f]):
        if a>10: o.append((A,B,g(u) if numer else list(u),g(v) if numer else list(v))); continue
        u=g(u); s=-1 if u[4]<0 else 1; u=[s*x for x in u]
        if A and u[4]==0: A,B=0,1
        if not (u[4]==0 or (B==0 and A==u[4]**2)): assert a not in on(n),('shift',i,c,a); A,B,u=0,1,u[:4]+[0]
        o.append((A,B,u,u))
    return o
def write(files,v):
    lay.write(OUT,files,v)
    for p in files: assert open(OUT+p,encoding='utf8').read().count('\n')<1500,('more than 1,500 lines',p)
def main():
    C=dict(NS=NS,NAME=NAME,NF=NF,NFAM=NFAM); W=lambda files,**v:write(files,{k:x for k,x in dict(C,**v).items() if any('@@'+k+'@@' in x or '@@if '+k+'@@' in x for x in [open(lay.D+t+'.lean',encoding='utf8').read() for t in files.values()])}); F=lambda x:FOLD+x+'.lean'
    if not NUMS or not CST: sys.exit('a set without numerators or without constant functions is not treated')
    vec=lambda x:L_(x); C.update(manyfunctions=MANY,squares=bool(SQ),WSQ=some(len(SQ),'function'),WFAM=word(NFAM),WNUM=word(len(NUMS)),NNUM=len(NUMS),NPLAIN=len(PLAIN),WPLAIN=word(len(PLAIN)),WCONST=some(len(CST),'constant function'),WMARK=some(len(CST),'function'),NEW=len(NEW))
    W({F('EndHosts'):'EndHosts'},many=len(NEW)>30,**(dict(forms=greedy(['(%d, %s, %s)%s'%(f,vec([2*x for x in v]+[0]),vec(list(w)+[0]),',' if q<len(NEW)-1 else '') for q,(f,v,w) in enumerate(NEW)],'  ',room=2)) if len(NEW)>30 else dict(hosts=',\n'.join(f"  ⟨11, 3, (host{f}.vars.take 11) ++ [⟨0, 0, {vec([2*x for x in v]+[0])}, {vec(list(w)+[0])}⟩,\n    ⟨0, 0, {vec(FAM[f][12][2])}, {vec(FAM[f][12][3])}⟩, ⟨0, 0, {vec(FAM[f][13][2])}, {vec(FAM[f][13][3])}⟩]⟩" for f,v,w in NEW))))
    ch,rows=ident()
    if sum(map(len,rows))<=LONGEST: W({F('EndIdent'):'EndIdent'},changes=ch,rows='\n'.join(rows))
    else:
        many_parts(W,F,ch,rows)
    W({F('EndRanks'):'EndRanks'},sharedranks=bool(PART),hosts=greedy(commas(list(range(17))+[k[0] for k in NEW]),'   ',room=2).strip(),**({} if PART else dict(tables=rank_tables(),names=greedy(commas(['rankTable%d'%k for k in range(17)]),'    ',room=2).strip(),proofs=greedy(commas(['rankTable%d_ok'%k for k in range(17)]),'    ',room=2).strip())))
    def folded(t):
        o=[]
        while len(t)>99: j=max(j for j in range(99) if t[j]==' ' and t[:j].strip()); o.append(t[:j]); t='    '+t[j+1:]
        return '\n'.join(o+[t])
    lbl=lambda I:[folded('  ((%d, %s), %s)'%((key(*FN[i][:2]),)+lab(i))+(',' if q<len(I)-1 else '')) for q,i in enumerate(I)]
    sq=dict(sqlabels='\n'.join(lbl(SQ))) if SQ else {}; L=lbl(ONE)
    if len(L)<=60: W({F('EndLimits'):'EndLimits'},labels='\n'.join(L),**sq)
    else:
        at=dict(zip(ONE,L)); P=[[at[i] for i in x] for x in weighed(ONE)]; m=len(P); G=parts(list(range(1,m+1)),2); W({F('EndLabelCheck'):'EndLabelCheck'})
        for g,qs in enumerate(G,1): part_file(W,F('EndLabels%d'%g),['EndLabelCheck'],f'# The labels with a numerator of {NAME}, part {g}\n\n* '+', '.join('`numLabels%d`'%q for q in qs)+': the labels with the data of the check `fastOk`; each list has the theorem that its\n  labels pass the check.\n','open QED.DimReg.GaussCert QED.FourLoop.Ends',''.join(f'/-- The labels, part {q}. -/\ndef numLabels{q} : List ((ℕ × Lab) × Flat) := [\n'+'\n'.join(P[q-1]).rstrip(',')+f']\n\n/-- The labels of this list pass the fast check. -/\ntheorem numLabels{q}_ok : numLabels{q}.all fastOk = true := by decide +kernel\n\n' for q in qs))
        W({F('EndLimits'):'EndLimitsMany'},imports=''.join(f'public import {NS}.EndLabels{g}\n' for g in range(1,len(G)+1)),labelnames=appended('numLabels',m),labelproofs=conj('numLabels','ok',m),**sq)
    W({F('Functions'):'Functions'},**split('functions','ℕ × ℕ × List (ℕ × ℕ)','The labels of the functions without numerators','table',function_list(),'manyfunctions','tableparts','tablenames',MANY))
    tab=[]; l=''
    for q,i in enumerate(range(NF)):
        s='(%d, %s, %d), '%(key(*FN[i][:2]),B2[FN[i][2]],rate(i))
        if len(l)+len(s)>94: tab.append('  '+l.rstrip()); l=''
        l+=s
    ks=[key(*FN[i][:2]) for i in range(NF)]; assert max(ks)<2**64 and all(abs(rate(i))<2**14 for i in range(NF)); packed=dict(packed=hex(sum((ks[i]|bool(FN[i][2])<<64|(rate(i)+2**14)<<65)<<(80*i) for i in range(NF)))) if MANY else {}
    W({F('EndFunctions'):'EndFunctions'},**packed,**split('fnTab','ℕ × Bool × ℤ','The table of the functions','table',tab+['  '+l.rstrip().rstrip(',')],'manyfunctions','tableparts','tablenames',MANY),constants=', '.join(map(str,CST)))
    for f in ('EndChecks','EndExplicit','EndExt','EndTadpole'): W({F(f):f})
    tp=[i for i in range(NF) if FN[i][0]<17 and key(*FN[i][:2])==28823244582250086]; W({F('EndBounds'):'EndBounds'},tadpole=tp[0]) if tp else sys.exit('the product of the four tadpoles is not in the list')
    W({('' if PART else S['labels']+'/')+(FOLD if PART else '')+'FunctionLabels.lean':'FunctionLabels'},PART=PART or S['labels'],**(dict(NROWS=len(NUMS)) if MANY else {}))
    # the mass shell
    if not MANY:
        ty='ℕ × Lab × Flat'; A=parts([i for i in range(NF) if FN[i][2] and i not in SQ],200); m=len(A); sh=lambda q:table('shellRows%d'%q,ty,'The rows of the functions that converge on the mass shell, part %d.'%q,[shell_row(i) for i in A[q-1]],'shellRow'); names=['shellRows%d'%q for q in range(1,m+1)]
        for q in range(1,m): W({F('EndTableShell%d'%q):'EndTableShellPart'},head=f'# The functions of {NAME} that converge on the mass shell, part {q}\n\n* `shellRows{q}`: the rows of the checks, `shellRows{q}_ok`.\n',tables=sh(q))
        if SQ: names.append('squareRows')
        c=cases([(x,'',0) for x in names]); one=lambda x,th,thm:f'  · exact {"Nat.eq_of_beq_eq_true h1 ▸ " if thm else ""}{th} (List.all_eq_true.1 {x}_ok r hr)'
        W({F('EndTableShell'):'EndTableShell'},imports=''.join(f'public import {NS}.EndTableShell{q}\n' for q in range(1,m)) or f'public import {NS}.EndChecks\n',head=f'# The functions of {NAME} that converge on the mass shell\n\n* `shellRows{m}`: further rows of the checks, `shellRows{m}_ok`;\n* `shellFn`: **the limit for `d → 4` exists up to the mass shell**, for each function with the mark\n  `fnConv`, and has the rate `t ^ (1 / 4)` there.\n',tables=sh(m)+(table('squareRows',ty,'The rows of the functions with a squared numerator.',[shell_row(i) for i in SQ],'squareRow') if SQ else ''),orlemma='Bool.or_eq_true, '*(len(names)>1),
          tests=blocks([f'({x}.any fun r => Nat.beq r.1 i) ||' for x in names[:-1]]+[f'{names[-1]}.any fun r => Nat.beq r.1 i']),cases=pattern(c)+'\n'.join(one(x,'shellFn_of_square' if x=='squareRows' else 'shellFn_of_row',1) for x in names))
    else:
        ty='ℕ × Lab × Flat'; Z=[]
        for nm,chk,I in (('shellRows','shellRow',[i for i in range(NF) if FN[i][2] and i not in SQ]),('squareRows','squareRow',SQ)):
            Z+=[(f'{nm}{q}',chk,x) for q,x in enumerate(weighed(I),1)]
        G=[Z[a:a+2] for a in range(0,len(Z),2)]; names=[z[0] for z in Z]
        for g,z in enumerate(G,1): W({F('EndTableShell%d'%g):'EndTableShellPart'},head=f'# The functions of {NAME} that converge on the mass shell, part {g}\n\n* '+', '.join(f'`{n}`' for n,_,_ in z)+': the rows of the checks, '+('each list with its theorem' if len(z)>1 else 'with their theorem')+'.\n',tables=''.join(table(n,ty,'Rows of functions '+('with a squared numerator ' if chk=='squareRow' else '')+'that converge on the mass shell.',[shell_row(i) for i in x],chk) for n,chk,x in z))
        W({F('EndTableShell'):'EndTableShell'},imports=''.join(f'public import {NS}.EndTableShell{g}\n' for g in range(1,len(G)+1)),head=f'# The functions of {NAME} that converge on the mass shell\n\n* `shellFn`: **the limit for `d → 4` exists up to the mass shell**, for each function with the mark\n  `fnConv`, and has the rate `t ^ (1 / 4)` there.\n',tables='',
          indices=nested([f'{x}.map Prod.fst' for x in names]),proofs=',\n'.join(f'    fun r hr => {"shellFn_of_square" if x.startswith("square") else "shellFn_of_row"} (List.all_eq_true.1 {x}_ok r hr)' for x in names))
    W({F('EndTableEdge'):'EndTableEdge'},rows=',\n'.join(row(edge_row(i)) for i in range(NF) if not FN[i][2]))
    # infinity
    K={k:[i for i in range(NF) if FN[i][3]['far']['form']==k] for k in ('plain','num','square','prod','grow')}; P=weighed(K['plain']) if MANY else parts(K['plain'],100); files=-(-len(P)//2)
    for g in range(1,files+1):
        qs=[q for q in (2*g-1,2*g) if q<=len(P)]; W({F('EndTableFar%d'%g):'EndTableFarPart'},head=f'# The functions of {NAME} without numerators at infinity, part {g}\n\n* '+', '.join('`plainRows%d`'%q for q in qs)+': the rows of the checks, '+('each list with its theorem' if len(qs)>1 else 'with their theorem')+'.\n',tables=''.join(table('plainRows%d'%q,'ℕ × ℕ × ℕ × NatCircs × Flat','The rows of the functions without a numerator, part %d.'%q,[far_row(i) for i in P[q-1]],'plainRow') for q in qs))
    t=''; L=[('plainRows%d'%q,'farFn_of_plain','r.1',0) for q in range(1,len(P)+1)]; names=[]
    if MANY:      # too many for one file
        for nm,chk,th,txt,I in (('numRows','numRow','farFn_of_num','a numerator',K['num']),('farSquareRows','farSquareRow','farFn_of_square','a squared numerator',K['square'])):
            Z=[(f'{nm}{q}',x) for q,x in enumerate(weighed(I),1)]
            for g,z in enumerate([Z[a:a+2] for a in range(0,len(Z),2)],1): files+=1; W({F('EndTableFar%d'%files):'EndTableFarPart'},head=f'# The functions of {NAME} with {txt} at infinity, part {g}\n\n* '+', '.join(f'`{n}`' for n,_ in z)+': the rows of the checks, '+('each list with its theorem' if len(z)>1 else 'with their theorem')+'.\n',tables=''.join(table(n,'NumRow',f'Rows of functions with {txt}.',map(far_row,x),chk) for n,x in z))
            L+=[(n,th,'r.i',0) for n,_ in Z]
    elif K['num']: t+=table('numRows','NumRow','The rows of the functions with a numerator.',map(far_row,K['num']),'numRow'); L.append(('numRows','farFn_of_num','r.i',0)); names.append('`numRows`')
    if K['square'] and not MANY: t+=table('farSquareRows','NumRow','The rows of the functions with a squared numerator.',map(far_row,K['square']),'farSquareRow'); L.append(('farSquareRows','farFn_of_square','r.i',0)); names.append('`farSquareRows`')
    if K['grow']: t+=table('growRows','GrowRow','The rows of the %s with slow growth.'%some(len(K['grow']),'function'),map(far_row,K['grow']),'growRow'); L.append(('growRows','farFn_of_grow','r.i',0)); names.append('`growRows`')
    for i in K['prod']: t+=f'/-- The row of the function with a line in the numerator. -/\ndef prodRow{i} : ProdRow :=\n'+row(far_row(i))+f'\n\n/-- The row passes its check. -/\ntheorem prodRow{i}_ok : prodRow prodRow{i} = true := by decide +kernel\n\n'; L.append(('prodRow%d'%i,'farFn_of_prod','',1)); names.append('`prodRow%d`'%i)
    c=cases([(x[0],'',x[3]) for x in L]); q=[f'Nat.beq {x}.i i' if s else f'({x}.any fun r => Nat.beq {r} i)' for x,_,r,s in L]; q=[x+' ||' for x in q[:-1]]+[q[-1].removeprefix('(').removesuffix(')')+')']
    W({F('EndTableFar'):'EndTableFar'},imports=''.join(f'public import {NS}.EndTableFar{g}\n' for g in range(1,files+1)),head=f'# The functions of {NAME} at infinity\n\n'+bullet('* '+', '.join(names+['`constRows`'])+': the rows of the checks for the functions with a numerator and for the constant functions;')+f'\n* `farFn`: **the bound at infinity** for each function that is not constant;\n* `fnL_const`: **the {C["WCONST"]}**.\n',tables=t,
      constants=',\n'.join(row('(%s, %s)'%(shift(i),shell_row(i))) for i in CST),**(dict(indices=nested([f"[{x}.i]" if s else f"{x}.map "+("Prod.fst" if r=="r.1" else "GrowRow.i" if x=="growRows" else "NumRow.i") for x,_,r,s in L]),proofs=",\n".join(f"    {th} {x}_ok" if s else f"    fun r hr => {th} (List.all_eq_true.1 {x}_ok r hr)" for x,th,_,s in L)) if MANY else dict(tests=blocks(q),cases=pattern(c)+'  all_goals obtain rfl := Nat.eq_of_beq_eq_true h1\n'+'\n'.join((f'  · exact {th} {x}_ok hl' if s else f'  · exact {th} (List.all_eq_true.1 {x}_ok r hr) hl') for x,th,_,s in L))))
    bounds(W,F,C); print('factor of the numerators tested for',check_factor(OUT+('' if PART else S['labels']+'/')+(FOLD if PART else '')+'FunctionLabels.lean'),'functions')
def check_factor(labels):
    """the factor `half` and the denominator, read from the Lean files just written, against the list: (terms of the row) / denominator = (v.w)^n at random momenta with p^2 = -z, and half * (2 v.w)^n = (v.w)^n. A wrong factor stops the generator."""
    import random; rnd=random.Random(1); s=open(OUT+(FOLD+'EndFunctions.lean'),encoding='utf8').read(); f=open(labels,encoding='utf8').read()
    h=re.search(r'def half \(j : ℕ\) : ℝ :=\s+bif Nat\.blt \(fnKey j / 16 \^ 14\) 17 then 1 else (?:bif noSquare j then )?1 / (\d+)(?: else 1 / (\d+))?\n',s); d=re.search(r'def hostDenominator \(j : ℕ\) : ℕ :=\s+bif isHostFunction j then 1 else (?:bif noSquare j then )?(\d+)(?: else (\d+))?\n',f)
    if not h or not d: sys.exit('the factor of the numerators is not found in EndFunctions or FunctionLabels')
    for i in NUMS:
        t=T[i]; n={'C':1,'Q':2}[t[4]]; a,b=int(h[n] or h[1]),int(d[n] or d[1]); v,w=[parse(x) for x in t[7].split('.')]
        for _ in range(3):
            k=[[Fr(rnd.randint(-9,9),rnd.randint(1,5)) for _ in range(6)] for _ in range(5)]; dot=lambda x,y:sum(x[A]*y[B]*sum(p*q for p,q in zip(k[A],k[B])) for A in range(len(x)) for B in range(len(y))); z=-dot([0]*4+[1],[0]*4+[1]); g=int(t[2]); F=[dot(x[2],x[3])+x[0]+x[1]*z for x in FAM[g]]; val=dot(v,w)**n; m=[int(x) for x in t[6].split(',')]; tot=0
            for y,q,c in TERMS[i]:
                assert y>>56==g; e=[m[A]-(((y>>4*A)&15)-6) for A in range(14)]; assert min(e)>=0; x=Fr(c)*z**q
                for A in range(14): x*=F[A]**e[A]
                tot+=x
            if tot!=b*val or (2*dot(v,w))**n!=a*val or a!=b: sys.exit(f'function {t[0]}: the factor of the numerator is wrong: half = 1/{a}, denominator {b}, numerator to the power {n}')
    return len(NUMS)
def blocks(ws): return greedy(ws,'    ',room=0)
def bullet(t): return '\n'.join(textwrap.wrap(t,100,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
def pattern(c):
    """four alternatives in a line"""
    return ' |\n    '.join(' | '.join(c[a:a+4]) for a in range(0,len(c),4))+'\n'
def bounds(W,F,C):
    B={i:FN[i][3]['bound'] for i in range(NF) if FN[i][3]['bound']}; secs=[]; place={}; first={x:q for q,x in enumerate(DATA.get('shifted_first',[]))}; J=[i for i in B if 'shift' in B[i]['method']]
    for i in sorted(J,key=lambda i:(' ' in B[i]['method'],first.get(FN[i][3]['id'],len(first)),i)):
        s=shifted(i,B[i]['c'],' ' in B[i]['method'])
        if s not in secs: secs.append(s)
        place[i]=secs.index(s)
    var=lambda s:f'⟨{s[0]}, {s[1]}, {L_(s[2])}, {L_(s[3])}⟩'; m=len(secs); fam=dict(families=',\n'.join('  ⟨11, 3, [\n'+para(', '.join(map(var,s)),4)+']⟩' for s in secs))
    if not m: sys.exit('no shifted families')
    if m<=10: W({F('EndShifts'):'EndShifts'},NSHIFT=m,**fam)
    else:
        W({F('EndShiftFamilies'):'EndShiftFamilies'},**fam); G=parts(list(range(m)),5)
        for g,ks in enumerate(G,1): part_file(W,F('EndShiftChecks%d'%g),['EndShiftFamilies'],f'# The checks of the shifted families of {NAME}, part {g}\n\nThe families {ks[0]} to {ks[-1]} satisfy the conditions on the mass shell.\n','open QED.DimReg QED.DimReg.GaussCert',''.join(f'/-- The check of the family {k}. -/\ntheorem shiftSec{k}_ok :\n    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk {k} 0 1 [0, 1, 2, 3] = true := by\n  decide +kernel\n\n' for k in ks))
        W({F('EndShifts'):'EndShiftsMany'},NSHIFT=m,imports=''.join(f'public import {NS}.EndShiftChecks{g}\n' for g in range(1,len(G)+1)),proofs=greedy([('exacts [' if k==0 else '')+f'shiftSec{k}_ok'+(']' if k==m-1 else ',') for k in range(m)],'    ','  ',room=0))
    items=[]; late=[]; val={}; squares=[]
    for i,b in sorted(B.items()):
        t=b['text']; val[i]=Bof(t); k0=re.match(r'⟨(0x[0-9a-f]+)',t)[1]; f,n,c,_=FN[i]; M=b['method']; assert int(k0,16)%16**14==key(f,n)%16**14,('the certificate has another label',i); k=place.get(i,f); t=t.replace(k0,hex((k<<56)+key(f,n)%16**14),1)
        assert c!=(M=='edge') and (f<17)==(M in ('shell','shift','edge')),(i,M)
        if M in ('one','square'):      # the combinations of lines must give the vectors of the numerator, as `repOk` in Lean
            v,w=FAM[f][11][2:4]; C4=lambda c:[sum(x*FAM[f][a][2][q] for x,a in zip(c,on(n))) for q in range(4)]; rep=r'\.rep (\[[^\]]*\]) (\[[^\]]*\])'; J=json.loads
            for x,y in re.findall(rep,re.sub(r'\s+',' ',t)) if M=='one' else [z for a,b_ in re.findall(r'⟨(\.mono|\.rep \[[^\]]*\] \[[^\]]*\]), (\.mono|\.rep \[[^\]]*\] \[[^\]]*\])⟩',re.sub(r'\s+',' ',t)) for z in [(p,'v') for p in re.findall(rep,a)]+[(p,'w') for p in re.findall(rep,b_)]]:
                ok=[C4(J(x)),C4(J(y))]==[list(v)[:4],list(w)[:4]] if M=='one' else [C4(J(q)) for q in x]==[list(v if y=='v' else w)[:4]]*2
                if not ok: sys.exit('function %d: a combination of lines in its bound does not give the numerator'%FN[i][3]['id'])
        if M=='shell': pr=('ShellBnd',"  shellBnd_of_row (secs' := hosts ++ endHosts) [0, 0, 0, 0]",f'(shellAll (⟨{f}, by decide⟩ : Fin {NFAM})) ')
        elif M=='shift': pr=('ShellBnd',f"  shellBnd_of_row (secs' := shiftSecs) {L_(b['c'])}",f'(shellShift (⟨{k}, by decide⟩ : Fin {m})) ')
        elif M=='edge': pr=('EdgeBnd','  edgeBnd_of_row %d %d'%tuple(b['pair']),'')
        elif M=='num': pr=('NumBnd','  numBnd_of_row','')
        elif M=='one': assert i in ONE; pr=('NumBnd','  oneBnd_of_row','')
        elif M=='square': assert i in SQ; k1=(k<<56)+key(f,n)%16**14; squares.append((i,b,k1)); continue
        elif M=='num shift': pr=('NumBnd','  numBnd_of_shift %d %s'%(num(i),L_(b['c'])),f'(shellShift (⟨{k}, by decide⟩ : Fin {m})) ')
        else: sys.exit('function %d: a bound of the kind "%s" has no theorem'%(FN[i][3]['id'],M))
        (late if M=='num shift' else items).append((i,f'theorem bnd{i} : {pr[0]} {i} {val[i]} :=\n{pr[1]}\n'+para(t,4)+f'\n    {pr[2]}(by decide +kernel)\n',pr[0]))
    if S.get('bounds'):      # for the programs of the rows: [number, function, class, B]; power of t for t > 1: shell, edge 0, num 1, square 2
        CL={'ShellBnd':'shell','EdgeBnd':'edge','NumBnd':'num','SquareBnd':'square'}; json.dump([[i,i,CL[k],val[i]] for i,_,k in sorted(items+late+[(i,'','SquareBnd') for i,_,_ in squares])],open(rel(S['bounds']),'w'))
    files=[]; cur=[]; n=w=0
    for x in items:
        l=x[1].count('\n')+2; v=sum(y.count(',')+1 for y in re.findall(r'\[([\d, \n]+)\]⟩',x[1])) if MANY else 0      # lines; numbers of the regions, which set the time in the kernel
        if n+l>S.get('bound_lines',1000) or cur and w+v>BOUND_TERMS: files.append(cur); cur=[]; n=w=0
        cur.append(x); n+=l; w+=v
    files+=[cur]*bool(cur); thm=lambda x:f'/-- The bound of the function {x[0]}. -/\n{x[1]}'; pf=lambda i,k:f'bnd{i}.fnBnd' if k=='ShellBnd' else f'bnd{i}.fnBnd'+'~(by~decide~+kernel)'*(2 if SQ and k=='NumBnd' else 1); pairs=lambda l:', '.join(f'({x[0]}, {val[x[0]]})' for x in l); un=lambda s:s.replace('~',' ')
    for j,fl in enumerate(files,1):
        W({F('EndBound%d'%j):'EndBoundPart'},moreimports='',part=j,head=f'# Explicit bounds of the functions of {NAME}, part {j}\n\n'+para(f'The bounds of functions from number {fl[0][0]} to number {fl[-1][0]}. Each theorem has its certificate, and the kernel evaluates the check of the certificate.')+'\n',theorems='\n'.join(map(thm,fl))+'\n',table=para(pairs(fl),2),proofs=un(para(', '.join(pf(i,k) for i,_,k in fl)+', List.forall_mem_nil _',4)))
    # squared numerators: the certificates; the check of each region in a theorem of its own, several in a file; the bounds
    if squares:
        op='open QED.DimReg.GaussCert QED.FourLoop.Ends'; nm=lambda i,j:f'squareRegion{i}x{j}'; Z=[]; T=[]; home={}; cur=[]; n=0; g=1
        for i,b,k1 in squares:
            q=b['parts']; R=b['regions']; J=range(1,len(R)+1); assert len(R)==len(q['numbers'])
            text=''.join(f'/-- The region {j} of the certificate for the function {i}. -/\ndef {nm(i,j)} : FastReg NumSquare :=\n{para(x,2)}\n\n' for j,x in zip(J,R))+f'/-- The certificate of the bound of the function {i}. -/\ndef squareCert{i} : FastLab NumSquare :=\n'+para(f"⟨{hex(k1)}, {L_(q['on'])}, {L_(q['bs'])}, {q['pw']}, {val[i]}, {q['table']}, [{', '.join(nm(i,j) for j in J)}]⟩",2)+'\n\n'
            if cur and n+text.count('\n')>1300: Z.append(cur); cur=[]; n=0
            cur.append((i,text)); n+=text.count('\n'); home[i]=len(Z)+1
        Z.append(cur)
        for g,z in enumerate(Z,1): part_file(W,F('EndSquareCerts%d'%g),['EndExplicit'],f'# Certificates for the functions of {NAME} with a squared numerator, part {g}\n\n'+para('The certificates of the explicit bounds of the functions '+', '.join(str(i) for i,_ in z)+', with their regions.')+'\n',op,''.join(x for _,x in z))
        cur=[]; n=0
        for i,b,_ in squares:
            for j,(x,v) in enumerate(zip(b['regions'],b['parts']['numbers']),1):
                nt=len(re.search(r'\[([\d, ]*)\]⟩$',x.strip())[1].split(','))*(2 if '.mono' in x else 1)
                if cur and n+nt>REGION_TERMS: T.append(cur); cur=[]; n=0
                cur.append((i,f'/-- The check of the region {j} of the certificate `squareCert{i}`. -/\ntheorem {nm(i,j)}_ok : squareBndRegion squareCert{i} {nm(i,j)}\n    {v} = true := by\n  decide +kernel\n\n')); n+=nt
        T.append(cur)
        for g,z in enumerate(T,1): part_file(W,F('EndSquareRegions%d'%g),['EndSquareCerts%d'%h for h in sorted({home[i] for i,_ in z})],f'# Checks of the regions of the functions of {NAME} with a squared numerator, part {g}\n\nThe kernel evaluates the check of each region in a theorem of its own, so that it needs less memory.\n',op,''.join(x for _,x in z))
        th=''.join(f'/-- The bound of the function {i}. -/\ntheorem bnd{i} : SquareBnd {i} {val[i]} :=\n  squareBnd_of_regions squareCert{i}\n'+para('['+', '.join(map(str,b['parts']['numbers']))+']',4)+'\n    (by decide +kernel)\n'+para(' '.join(f'(.cons {nm(i,j)}_ok' for j in range(1,len(b['regions'])+1))+' .nil'+')'*len(b['regions']),4)+'\n\n' for i,b,_ in squares)
        fl=[i for i,_,_ in squares]; files.append([(i,'','SquareBnd') for i in fl]); j=len(files)
        W({F('EndBound%d'%j):'EndBoundPart'},moreimports=''.join(f'public import {NS}.EndSquareRegions{g}\n' for g in range(1,len(T)+1)).rstrip(),part=j,head=f'# Explicit bounds of the functions of {NAME}, part {j}\n\nThe bounds of the functions with a squared numerator, from the checks of the regions.\n',theorems=th,table=para(pairs([(i,) for i in fl]),2),proofs=un(para(', '.join(pf(i,'SquareBnd') for i in fl)+', List.forall_mem_nil _',4)))
    if not late: sys.exit('no function with a numerator needs a shifted family: not treated')
    W({F('EndBoundShift'):'EndBoundShift'},WSHIFT=some(len(late),'function'),list=', '.join(f'`bnd{x[0]}`' for x in late),theorems='\n'.join(map(thm,late))+'\n')
    K=range(1,len(files)+1)
    W({F('EndBoundTable'):'EndBoundTable'},WSHIFT='the '+some(len(late),'function'),imports=''.join(f'public import {NS}.EndBound{j}\n' for j in K),shifted=pairs(late),lists=para(', '.join('bndTab%d'%j for j in K)+', bndTabS',2)[:-len(', bndTabS')],shiftedproofs=greedy([un(pf(x[0],'NumBnd'))+',' for x in late],'    ','  exact ⟨',room=2)[len('  exact ⟨'):]+'\n    List.forall_mem_nil _',proofs=para(', '.join('bndTab%d_ok'%j for j in K)+', bndShift_ok, List.forall_mem_nil _',4),**(dict(packed=hex(sum(val.get(i,0)<<(64*i) for i in range(NF)))) if MANY and max(val.values())<2**64 else dict(table=para(', '.join(str(val.get(i,0)) for i in range(NF)),2))))
    print('functions',NF,'families',NFAM,'bounds',len(B),'files of bounds',len(files),'shifted families',m)
if __name__=='__main__': main()
