from forest import *
f=Fam('j')
A=UVel(f,(2,5));B=UVel(f,(1,2,4,5));C=IRel(f,(0,),(3,));D=IRel(f,(0,1),(3,4))
study(f,None,[(),(B,),(A,),(B,A)],'UV')
study(f,None,[(),(B,),(A,),(B,A),(C,),(B,C),(A,C),(B,A,C)],'UV+C')
