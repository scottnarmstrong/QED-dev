"""f3b: which data terms are term 1 filtered and renamed"""
import json
J=json.load(open('../at/f3b.json')); an=J['atomnames']; T={t['name']:{tuple(sorted((an[i],k) for i,k in m)):c for c,m in t['num']} for t in J['terms']}
def f(src,cond,mp,dst):
    r={tuple(sorted((mp[a],k) for a,k in m)):[-x for x in c] for m,c in T[src].items() if cond(dict(m))}; g=T[dst]; g2={m:[-x for x in c] for m,c in g.items()}
    print(dst,'= filter of',src,':',r==g or r==g2,len(r),len(g),'sign','-' if r==g else '+')
W=lambda m,*a:sum(m.get(x,0) for x in a)
f('1',lambda m:W(m,'t5')==1,dict(t0='t9',t1='t10',t3='t11',t6='t12',t7='t13',t5='t15',t4='t34',t2='t35',t8='t36'),'A')
f('1',lambda m:W(m,'t3','t4','t5')==5,dict(t3='t17',t4='t18',t5='t19',t6='t20',t0='?',t1='?1',t2='?2',t7='?7',t8='?8'),'P')
f('1',lambda m:W(m,'t0')==3,dict(t0='t25',t3='t26',t4='t27',t5='t28',t7='t31',t8='t33',t6='?6',t1='?1',t2='?2'),'B')
f('P',lambda m:W(m,'t19')==1,dict(t17='t37',t18='t38',t19='t15',t20='t20'),'PA')
f('B',lambda m:W(m,'t28')==1,dict(t25='t25',t26='t41',t27='t43',t28='t15',t31='t42',t33='t44'),'BA')
f('A:os',lambda m:W(m,'t9')==3,dict(t9='t25',t11='t41',t13='t42',t14='t14',t15='t15',t10='?',t12='?2'),'BA:os')
f('A:fw',lambda m:W(m,'t9')==3,dict(t9='t25',t11='t41',t13='t42',t14='t14',t15='t15',t10='?',t12='?2'),'BA:fw')
for s,d in (('D','AD'),('E','AE'),('BE','ABE'),('DE','ADE')): f(s,lambda m:W(m,'t15')==1,{a:a for a in an},d)
