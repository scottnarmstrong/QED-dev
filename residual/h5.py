from h4 import *
import h2
f=FamL('h'); e=els(f)
for k in 'AB': e[k].os=tuple(sorted(e[k].set))
N=lambda s:named(e,s); a="1 A B AB D AD BD ABD E AE BE ABE"
study4(f,N(a),N(a),e['C'],'full MM=%d XX=%d'%(MM,forest.XX),seed=int(sys.argv[1]))
