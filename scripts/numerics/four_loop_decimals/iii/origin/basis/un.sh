for c in $(seq $1 $2); do for k in 1 2; do for x in ua0 ua1; do ./lap9 $x.in run 0 0 $x.eq < pt/N$k.$c > pt/$x.n$k.$c 2>/dev/null; done; done; done
