from forest import *
f=Fam('c')
G1=UVel(f,(1,2,4,5,6,7)); G2=UVel(f,(0,1,3,4,5,6))
study(f,None,[(),(G1,),(G2,)],'UV')
