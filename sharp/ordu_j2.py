import sys; x=sys.argv[1]; sys.argv=['scan_j2.py',x,'3','0/1']; exec(open('scan_j2.py').read().replace("__name__=='__main__'","False"))
al=f.eng([0]*9,1)[3]; b=[]
for w in tv:
    if mn(margin(w))>=3:
        for t in fo: b.append(sum(pser(f.uf(q)[0],sorted(q),w,al)[0] for q in blocks(f,t)))
print(x,'ordU over vectors with margin>=3: min',min(b),'max',max(b))
