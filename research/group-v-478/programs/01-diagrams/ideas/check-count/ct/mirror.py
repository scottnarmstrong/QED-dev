import csv
V=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/')
def canon(w):
    m={}
    for c in w:
        if c not in m: m[c]='ABCD'[len(m)]
    return ''.join(m[c] for c in w)
W=[]
def rec(w,nx,cnt):   # own list: proper pairings of 8 points
    if len(w)==8: W.append(''.join('ABCD'[x] for x in w)); return
    if w and all(c!=1 for c in cnt): return
    for x in range(min(nx+1,4)):
        if cnt[x]<2:
            c=list(cnt);c[x]+=1; rec(w+[x],max(nx,x+1),c)
rec([],0,[0]*4); allr={(w,g) for w in W for g in range(7)}; print('own list: proper words',len(W),'rows',len(allr))
seen=[]; bad=0; out=open('mirror.txt','w'); setof={l.split()[0]:l.split()[3] for l in open('bare.txt')}
for r in csv.DictReader(open(V+'target/study/mirror-orbits.tsv'),delimiter='\t'):
    g=int(r['gap']); a=(canon(r['word']),g); rv=r['word'][::-1]; b=(canon(rv),6-g); seen.append(a); bad+=a!=(r['word'],g)
    if int(r['weight'])==2: seen.append(b); bad+=a==b
    else: bad+=a!=b
    if r['reversed_word']: bad+=(canon(r['reversed_word']),int(r['reversed_gap']))!=b
    print(r['representative'],r['word'],g,setof[r['representative']],r['weight'],rv,6-g,file=out)
print('rows covered',len(seen),'different',len(set(seen)),'equal to own list',set(seen)==allr,'inconsistencies',bad)
