from h2 import *
f=FamL('h'); e=els(f)
for k in 'AB': e[k].os=tuple(sorted(e[k].set))
e0=els(f); e['a']=e0['A']; e['b']=e0['B']; e['a'].name='a'; e['b'].name='b'
C=e['C']; N=lambda s:named(e,s)
a=sys.argv[1]; study2(f,N(a),N(a),C,'os '+a)
