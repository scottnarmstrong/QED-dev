# q.sh first last : all jobs for the chunks, skipping complete outputs; c1 parts with 48 digits (suffix h)
one(){ # x c infile outname prog
 [ "$(grep -c ^TARGET pt/$4 2>/dev/null)" = 24 ] && [ -f pt/$4.ok ] && return
 $5 $1.in run 0 0 $1.eq < $3 > pt/$4 2> pt/$4.err; [ "$(grep -c ^point pt/$4.err)" = 24 ] && touch pt/$4.ok; }
export -f one
for c in $(seq $1 $2); do
 [ -f pt/T$c ] || for m in 1 2 3; do for j in $(seq 0 7); do echo $((4+(m-1)*32749)) $((1001+8*c+j)); done; done > pt/T$c
 for k in 1 2; do python3 -c "
q=32749
for m in (1,2,3):
  for j in range(8): print(4+(m-1)*q,1001+8*$c+j+$k*q**6)" > pt/N$k.$c; done
 echo c1 $c pt/T$c c1h.$c ./lap9_12; echo kc1 $c pt/T$c kc1h.$c ./lap9_12
 for k in 1 2; do echo kc1 $c pt/N$k.$c kc1h.n$k.$c ./lap9_12; for x in kc0 ka0 ka1 ua0 ua1; do echo $x $c pt/N$k.$c $x.n$k.$c ./lap9; done; done
 for x in c0 d0 d1 d2 i0 i1 kc0 a0 a1 b0 b1 b2 g0 g2 h0 h1 j0 j1 j2 ka0 ka1; do echo $x $c pt/T$c $x.$c ./lap9; done
done | xargs -P 7 -L1 bash -c 'one $0 $1 $2 $3 $4'
echo done > pt/qdone.$2
