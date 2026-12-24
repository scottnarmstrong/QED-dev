from eng import *
l,L=11/13,40/13
for sk in 'ab':
    for ins in ((),('1',),('K',)):
        print(sk,ins,['%.10f'%val('F2',sk,l,L,ins,rule=smooth(n,k)) for k,n in (((1,32),(1,40),(2,32),(2,40)) if sk=='a' else ((2,32),(2,48),(3,48),(1,64)))],flush=True)
h=.02; c=[4/5,-1/5,4/105,-1/280]
print('fin.diff dF22a/dM', sum(ci*(val('F2','a',l,L,(),1+(i+1)*h,rule=smooth(32,1))-val('F2','a',l,L,(),1-(i+1)*h,rule=smooth(32,1))) for i,ci in enumerate(c))/h)
