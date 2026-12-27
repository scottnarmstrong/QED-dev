S0={'S212':(2,1,0,2,0),'S312':(3,1,0,2,0),'S213':(2,1,0,3,0),'Bt':(1,0,2,3,0),'Tt':(3,0,0,3,0),'tt':(0,0,3,3,0)}
S1={'S212':(1,2,0,2,0),'S312':(1,3,0,2,0),'S213':(1,2,0,3,0),'V':(0,2,1,2,0),'Tt':(0,3,3,0,0),'tt':(0,0,3,3,0)}
B={'A0':dict(S0,S3=(0,0,2,2,1),V=(2,0,0,2,1),M8=(1,0,1,2,1)),'B0':S0,'A1':dict(S1,Bt=(0,1,3,0,2),M8=(0,1,1,2,1),S3=(0,0,2,2,1)),'B1':S1}
if __name__=='__main__':
    for t in B:
        W={tuple(map(int,l.split())) for l in open(t+'.in.want')}
        for n,l in B[t].items():
            W.add(l+(1,0,0,0)); ph=int(t[1])
            if l[ph]: m=list(l);m[ph]+=1;W.add(tuple(m)+(1,0,0,0))
        open(t+'.in.want','w').write(''.join(' '.join(map(str,l))+'\n' for l in sorted(W)))
