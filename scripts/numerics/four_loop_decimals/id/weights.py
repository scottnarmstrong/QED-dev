"""The weight functions of inner loops (as in QED/FourLoop/SetOneD/InnerTerms.lean) at d = 4, the
translation of a weight written in Lean syntax into Python, and the codes of the letters of a word."""
import re
from fractions import Fraction as Q

cD=lambda a,b,x:(a+x[0]+x[1])*(b+x[1]+x[2])-x[1]**2
nD=lambda a,b,x:(a+x[0]+x[1]+x[2])*(b+x[1])-x[1]**2
def cWave(a,b,x): return Q(-4)*(6*x[0]*x[1]*x[2]+(a+b)*(x[0]*x[1]+x[0]*x[2]+x[1]*x[2])+a*a*(x[1]+x[2])+b*b*(x[0]+x[1])+a*b*(x[0]+x[2]-4*x[1])+a*b*(a+b))/cD(a,b,x)**4
def nWave(a,b,x): return 12*a*b*(b+x[1])/nD(a,b,x)**4
G=dict(markWeight=lambda t,x:-4/(t+x)**2+2*t/(t+x)**3,waveWeight=lambda t,x:2*t/(t+x)**3,vertexWeight=lambda t,x:2/(t+x)**3,
 crossedWave=cWave,nestedWave=nWave,crossedWeight=lambda a,b,x:8*(a+b+x[0]+x[2]-x[1])/cD(a,b,x)**3+cWave(a,b,x),nestedWeight=lambda a,b,x:32*x[1]/nD(a,b,x)**3+nWave(a,b,x),
 innerMark=lambda a,b,w,y:-32*y/((b+y)**3*(a+w)**3)-12*a*b/((b+y)**3*(a+w)**4),innerWave=lambda a,b,w,y:-12*a*b/((b+y)**3*(a+w)**4),
 endVertex=lambda a,b,x:-4*(4*x[1]*x[2]+x[0]*x[2]+x[0]*x[1]+4*b*x[1]+b*x[0]+a*x[2]+a*x[1]+a*b)/cD(a,b,x)**4,
 midVertex=lambda a,b,x:8*(2*x[1]*(a+b+x[0]+x[2])-(a+x[0])*(b+x[2]))/cD(a,b,x)**4,
 outerVertex=lambda a,b,w,y:12*b*(b+y)/((a+w+y)*(b+y)-y*y)**4,innerVertex=lambda a,b,w,y:-4*(w*y+b*w+b*y+6*b*b+a*y+a*b)/((a+w+y)*(b+y)-y*y)**4,
 selfVertex=lambda a,b,w,y:-12*b/((b+y)**3*(a+w)**4))
def weight(s):
    """Lean application syntax to Python"""
    s=re.sub(r'α (\d)',r'al[\1]',s); tok=re.findall(r'!\[|al\[\d\]|\w+|[()\],+*]',s); pos=0
    def atom():
        nonlocal pos
        t=tok[pos]; pos+=1
        if t=='(': r=expr(); pos+=1; return '('+r+')'
        if t=='![':
            r=[expr()]
            while tok[pos]==',': pos+=1; r.append(expr())
            pos+=1; return '['+','.join(r)+']'
        return t
    def app():
        f=atom(); a=[]
        while pos<len(tok) and tok[pos] not in ')],+*': a.append(atom())
        return f+'('+','.join(a)+')' if a else f
    def expr():
        nonlocal pos
        r=app()
        while pos<len(tok) and tok[pos] in '+*': r+=tok[pos]; pos+=1; r+=app()
        return r
    return expr()
code=dict(e=0,x=3); code["a'"]=1
