"""closure.py: closure of the plan before production; the part `plan` of closed.py with the settings of the set; in addition: functions + hidden relations = usual integrals. -> FREE.txt, ROWLABELS.txt"""
from pconf import *
import sys,os,pickle,collections,re,multiprocessing as mp
mp.set_start_method('fork'); mode='plan'; T=lambda k:'%d %s'%(k[0],' '.join(map(str,k[1]))); err=[]
def fail(*a): err.append(' '.join(map(str,a)))
def free(): 
    o={}
    for l in open('FREE.txt'):
        if l[0]!='#': a=l.split('|'); o[a[0].strip()]=a[1].strip()
    return o
lines=lambda t:sum(int(x)>0 for x in t.split()[1:12])
if mode=='plan':
    from rawrows import *; T=lambda k:'%d %s'%(k[0],' '.join(map(str,k[1])))
    name={}; sec={}
    for l in open('w/n7.lab'): a=l.split(); name[int(a[0])]=(int(a[2].split(':')[0]),tuple(map(int,a[-14:]))); sec[int(a[0])]=a[2]
    assert len(set(name.values()))==len(name),'two numbers with the same text'
    code={int(a):(b,int(c)) for a,b,c in (l.split() for l in open('w/codes.txt'))}; PV={name[int(a)]:int(b) for a,b in (l.split() for l in open('w/pivfull.txt'))}; top={}
    P,U,own=pickle.load(open('w/plan.pkl','rb')); plan={name[l]:s for s,(L,sd,st) in P.items() for l in L}; rel_of={name[int(a)]:int(b) for a,b in (l.split() for l in open('w/piv9.txt'))}; zero={k for k in rel_of if k not in plan}; print('plan: labels',len(plan),'with value zero',len(zero),'sectors',len(P))
    # relation number -> host of the seed = host of the top sector
    f=open('w/n7.poly'); nl,ne,nr=map(int,f.readline().split()); sk={i:(sum(x>0 for x in name[i][1][:11]),int(s.split(':')[0])<<12|int(s.split(':')[1])) for i,s in sec.items()}; host=[]
    for i in range(ne):
        t=f.readline().split(); p=1; b=(-1,0)
        for _ in range(int(t[0])): b=max(b,sk[int(t[p])]); p+=2+4*int(t[p+1])
        host.append(b[1]>>12)
    rows=[]
    for i in range(nr):
        t=f.readline().split(); p=1; r=set()
        for _ in range(int(t[0])): r.add(name[int(t[p])]); p+=2+4*int(t[p+1])
        rows.append(r)
    use=[int(l.split()[1]) for l in open('w/up.items')]; fn=[l.split('|') for x in ('FUNCTIONS.txt','FUNCTIONS-REST.txt') for l in open(x) if l[0]!='#']; num={int(a[0]) for a in fn}; print('rows',len(use),'functions in the two lists',len(num),'numbers complete',num==set(range(len(fn))))
    used_rows=[rows[i] for i in use]; st=0; allrows=[r for r in rows]
    for a in fn:
        if a[5].strip()=='-' and (int(a[3]),tuple(map(int,a[4].split()))+(0,0,0)) in {k for r in allrows if len(r)==1 for k in r}: st+=1
    print('functions without numerator that are found as a row of their own',st,'of',sum(a[5].strip()=='-' for a in fn))
    def gen(it): k,e=it; h,g=code[e]; r=used(raw(host[e],g,tuple(int(x,16)-6 for x in h))); return k,k in r,list(r)
    seen=set(); fro=set().union(*[rows[i] for i in use]); src={}; freeT=set(); notin=0; HID=tuple(C['hidden_relations'])+(C['relation_of_the_extra_label'],); hl=set()
    with mp.Pool(C['processes']) as Q:
        for e in HID: hl|=set(gen((None,e))[2])
        fro|=hl
        while fro:
            seen|=fro; todo=[(k,PV[k]) for k in fro if k in PV]; freeT|={k for k in fro if k not in PV}; nx=set()
            for k,ok,L in Q.imap_unordered(gen,todo,chunksize=100):
                src[k]=L
                nx|=set(L)
            fro=nx-seen
    print('labels reached from the rows',len(seen),'with relation',len(src),'without',len(freeT)); ln=lambda k:sum(x>0 for x in k[1][:11]); CC=collections.defaultdict(set)
    for l in open('w/ttr.ix'):
        t=l.split(); 
        for c in t[5:]: CC[name[int(c)]].add(int(t[1]))
    miss=[k for k in src if ln(k)<C['cut_lines'] and k not in rel_of]; ment=collections.defaultdict(list)
    for k,L in src.items():
        for m in L: ment[m].append(k)
    for m in miss:
        if m in CC: fail('at the cut with a coefficient, not in the plan',T(m))
        for k in ment[m]:
            if k in rel_of: fail('mentioned by the relation of a plan label, not in the plan',T(m))
        if m in hl: fail('hidden relation',T(m))
    for k in CC:
        if ln(k)<C['cut_lines'] and k in PV and k not in rel_of: fail('row coefficient, no relation in the plan',T(k))
    inrel={m for k in rel_of for m in src.get(k,())}; print('plan labels whose own (leading) label cancels in the raw relation',sum(k not in src.get(k,()) for k in rel_of),'; every plan label occurs in a relation of the plan:',not(set(rel_of)-inrel))
    for k in set(rel_of)-inrel: fail('plan label in no relation of the plan',T(k))
    for k in rel_of:
        if k not in src: fail('plan label is not reached from the rows',T(k))
        if PV.get(k)!=rel_of[k]: fail('other relation',T(k))
        for m in src.get(k,()):
            if ln(m)>=C['cut_lines']: fail('relation below with a label of more than eight lines',T(m))
            if m not in rel_of and m in PV: fail('open label',T(m))
    print('labels below nine lines that are mentioned only above the cut and cancel in all rows',len(miss)); col={name[int(x)] for x in open(C['usual_integrals'])}; fr={m for k in rel_of for m in src[k] if m not in PV}|{k for k in CC if k not in PV}|{name[int(c)] for c in col438} if False else {m for k in rel_of for m in src.get(k,()) if m not in PV}|{k for k in CC if k not in PV}|{m for m in hl if m not in PV}
    print('free labels in the relations below, rows at the cut, hidden relations',len(fr),'of the usual integrals',len(fr&col),'missing',len(col-fr)); ss={s for s in P}; s2={'%d:%d'%(k[0],sum(1<<a for a in range(11) if k[1][a]>0)) for k in rel_of}; print('sectors of the plan',len(ss),'equal to the sectors of the needed labels',ss==s2)
    if ss!=s2: fail('sectors',sorted(ss^s2)[:5])
    if col-fr: fail('usual integrals not reached',len(col-fr))
    if len(col)!=len(fn)+len(C['hidden_relations']): fail('usual integrals',len(col),'functions',len(fn),'hidden relations',len(C['hidden_relations']),'T is not square')
    if not err:
        with out('FREE.txt') as o: o.write('# labels without a relation of their own in the relations below nine lines, in the rows at the cut and in the hidden relations: host 14 powers | kind: USUAL = one of the usual integrals, FURTHER = must cancel exactly in every row\n'+''.join('%s | %s\n'%(T(k),'USUAL' if k in col else 'FURTHER') for k in sorted(fr)))
        with out('ROWLABELS.txt') as o: o.write('# labels with fewer than nine lines whose values are needed above: by a row coefficient at the cut (ROW) or a hidden relation (HID): host 14 powers | from\n'+''.join('%s | %s\n'%(T(k),'ROW' if k in CC else 'HID') for k in sorted(set(CC)|hl) if ln(k)<C['cut_lines'] and k in PV))
print('CLOSED' if not err else 'NOT CLOSED, errors %d'%len(err)); print('\n'.join(err[:12])); sys.exit(bool(err))
