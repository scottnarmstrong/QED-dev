"""Lean text of the data files: long numbers in pieces, lines of at most 100 characters.
Writes no file."""
import sys
sys.set_int_max_str_digits(0)
CH=320                                  # binary digits in one piece of a long number (80 hexadecimal digits)
def num(x):
    """a number; a long one as `join 320 [lowest piece, ...]`"""
    if x.bit_length()<=CH:return hex(x) if x>=10**6 else str(x)
    l=[]
    while x:l.append(hex(x&(1<<CH)-1));x>>=CH
    return '(join %d [%s])'%(CH,', '.join(l))
def wrap(t,width=100):
    """breaks lines at blanks; continuation lines are indented by four more than the line itself"""
    out=[];t=t.replace('(by decide +kernel)','(by\0decide\0+kernel)')      # a tactic block is not broken
    for l in t.split('\n'):
        if len(l)<=width:out.append(l);continue
        ind=len(l)-len(l.lstrip());cur=l[:ind];first=True
        for w in l.split():
            if cur.strip() and len(cur)+1+len(w)>width:out.append(cur);cur=' '*(ind+4)+w
            else:cur=cur+w if not cur.strip() else cur+' '+w
        out.append(cur)
    assert max(map(len,out))<=width,max(out,key=len)[:120]
    return '\n'.join(out).replace('\0',' ')
def constants(P):                       # noncomputable: else Lean writes C code for very long numbers
    n='constants%d'%P
    return '/-- The numbers for %d binary places. -/\nnoncomputable def %s : Constants :=\n  evaluated%% Constants.build %d\n\ntheorem %s_valid : %s.Valid :=\n  Constants.valid_of_ok (by decide +kernel)\n\n'%(P,n,P,n,n)
