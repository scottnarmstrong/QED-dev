import json
d=json.load(open('m3/rays.json'))
for k,x in (('f2a_t','j22a'),('f2b_t','j22b'),('f2a_S','y22a'),('f2b_S','y22b')):
    a={tuple(r) for r in d[k]['rays']}; g=lambda f:{tuple(map(int,l.split())) for l in open(f'rays/{f}.txt')}; b=g('m3_'+x); c=g(x); print(k,'rays.json',len(a),'my fan of M3 polynomials',len(b),'equal',a==b,'| my polynomial list',len(c),'contains',a<=c,'extra',sorted(c-a))
