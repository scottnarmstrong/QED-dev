# values m=4,5,6 of e for chunks 0,1,2 (T=1001..1024)
one(){ [ -f pt/$4.ok ] && return
 $5 $1.in run 0 0 $1.eq < $3 > pt/$4 2> pt/$4.err; [ "$(grep -c ^point pt/$4.err)" = 24 ] && touch pt/$4.ok; }
export -f one
for c in 0 1 2; do s=$((c+100))
 python3 -c "
q=32749
for k in (0,1,2):
  f=open('pt/'+('T' if k==0 else 'N%d.'%k)+'$s','w')
  for m in (4,5,6):
    for j in range(8): print(4+(m-1)*q,1001+8*$c+j+k*q**6,file=f)"
 echo c1 $s pt/T$s c1h.$s ./lap9_12; echo kc1 $s pt/T$s kc1h.$s ./lap9_12
 for k in 1 2; do echo kc1 $s pt/N$k.$s kc1h.n$k.$s ./lap9_12; for x in kc0 ka0 ka1 ua0 ua1; do echo $x $s pt/N$k.$s $x.n$k.$s ./lap9; done; done
 for x in c0 d0 d1 d2 i0 i1 kc0 a0 a1 b0 b1 b2 g0 g2 h0 h1 j0 j1 j2 ka0 ka1; do echo $x $s pt/T$s $x.$s ./lap9; done
done | xargs -P 2 -L1 bash -c 'one $0 $1 $2 $3 $4'
echo done > pt/q6done
