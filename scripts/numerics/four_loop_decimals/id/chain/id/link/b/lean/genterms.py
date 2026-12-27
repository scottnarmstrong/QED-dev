"""List of the subtraction terms used by traces.py."""
import sys
O={0:[]}
mp=lambda w:f'massTable {w}'; pl=lambda w:f'plainTable {w}'; cut=lambda j,T:f'cutTable {j} ({T})'
eaa,aea,aae="[e, a', a']","[a', e, a']","[a', a', e]"
V=lambda E,wt,w,ph,ln:(E,[(wt,w,pl(w),ph,ln)])
def S1(E,t,x,w3,l3,w,l,j,ph,pre=''): return (E,[(f'{pre}markWeight {t} ({x})' if ' ' in x else f'{pre}markWeight {t} {x}',w3,mp(w3),ph,l3),(f'{pre}waveWeight {t} ({x})' if ' ' in x else f'{pre}waveWeight {t} {x}',w,cut(j,pl(w)),ph,l)])
f=lambda i:f'(α {i})'
def pair(E,m,v): return (E,[(m,'[e, x]',mp('[e, x]'),None,'α 0, α 1, α 5'),(v,'[e]',cut(1,pl('[e]')),None,'α 0, α 1 + α 5')])
B1='![α 2, α 3, α 4]'
T={
'001122':[S1('a','a',f(2),"[e, x, a', a']",'α 0, α 1, α 3, α 4, α 5',eaa,'α 0, α 1 + α 3, α 4, α 5',1,'b'),
 S1('b','b',f(4),"[e, a', a', x]",'α 0, α 1, α 2, α 3, α 5',eaa,'α 0, α 1, α 2, α 3 + α 5',3,'a'),
 ('a + b',[('markWeight a (α 2) * markWeight b (α 4)','[e, x, x]',mp('[e, x, x]'),None,'α 0, α 1, α 3, α 5'),
  ('markWeight a (α 2) * waveWeight b (α 4)','[e, x]',cut(2,mp('[e, x]')),None,'α 0, α 1, α 3 + α 5'),
  ('waveWeight a (α 2) * markWeight b (α 4)','[e, x]',cut(1,mp('[e, x]')),None,'α 0, α 1 + α 3, α 5'),
  ('waveWeight a (α 2) * waveWeight b (α 4)','[e]',cut(1,cut(1,pl('[e]'))),None,'α 0, α 1 + α 3 + α 5')])],
'001212':[V('a','vertexWeight a (α 2 + α 3)',eaa,'b','α 0, α 1, α 4, α 5'),
 pair('a + b',f'crossedWeight a b {B1}',f'crossedWave a b {B1}'),
 V('b','vertexWeight b (α 3 + α 4)',eaa,'a','α 0, α 1, α 2, α 5'),
 pair('a + b','vertexWeight a (α 2 + α 3) * markWeight b (α 4)','vertexWeight a (α 2 + α 3) * waveWeight b (α 4)'),
 pair('a + b','vertexWeight b (α 3 + α 4) * markWeight a (α 2)','vertexWeight b (α 3 + α 4) * waveWeight a (α 2)')],
'001221':[pair('a + b',f'nestedWeight a b {B1}',f'nestedWave a b {B1}'),
 S1('b','b',f(3),"[e, a', x, a']",'α 0, α 1, α 2, α 4, α 5',eaa,'α 0, α 1, α 2 + α 4, α 5',2,'a'),
 pair('a + b','innerMark a b (α 2 + α 4) (α 3)','innerWave a b (α 2 + α 4) (α 3)')],
'010122':[V('a','vertexWeight a (α 1 + α 2)',eaa,'b','α 0, α 3, α 4, α 5'),
 V('a + b','outerVertex a b (α 3 + α 5 + α 0) (α 4)','[e]',None,'α 1, α 2'),
 S1('b','b',f(4),"[a', e, a', x]",'α 0, α 1, α 2, α 3, α 5',aea,'α 0, α 1, α 2, α 3 + α 5',3,'a'),
 ('a + b',[('vertexWeight a (α 1 + α 2) * markWeight b (α 4)','[e, x]',mp('[e, x]'),None,'α 0, α 3, α 5'),('vertexWeight a (α 1 + α 2) * waveWeight b (α 4)','[e]',cut(1,pl('[e]')),None,'α 0, α 3 + α 5')]),
 V('a + b','selfVertex a b (α 3 + α 5 + α 0) (α 4)','[e]',None,'α 1, α 2')],
'010212':[V('a + b','endVertex a b ![α 1 + α 2, α 3, α 4]','[e]',None,'α 0, α 5'),
 V('b','vertexWeight b (α 3 + α 4)',aea,'a','α 0, α 1, α 2, α 5'),
 V('a + b','endVertex a b ![α 5 + α 0, α 4, α 3]','[e]',None,'α 1, α 2'),
 V('a + b','vertexWeight b (α 3 + α 4) * vertexWeight a (α 1 + α 2)','[e]',None,'α 0, α 5'),
 V('a + b','vertexWeight b (α 3 + α 4) * vertexWeight a (α 5 + α 0)','[e]',None,'α 1, α 2')],
'011022':[S1('a','a',f(1),"[x, e, a', a']",'α 0, α 2, α 3, α 4, α 5',eaa,'α 0 + α 2, α 3, α 4, α 5',0,'b'),
 S1('b','b',f(4),"[a', a', e, x]",'α 0, α 1, α 2, α 3, α 5',aae,'α 0, α 1, α 2, α 3 + α 5',3,'a'),
 ('a + b',[('markWeight a (α 1) * markWeight b (α 4)','[x, e, x]',mp('[x, e, x]'),None,'α 0, α 2, α 3, α 5'),
  ('markWeight a (α 1) * waveWeight b (α 4)','[x, e]',cut(2,mp('[x, e]')),None,'α 0, α 2, α 3 + α 5'),
  ('waveWeight a (α 1) * markWeight b (α 4)','[e, x]',cut(0,mp('[e, x]')),None,'α 0 + α 2, α 3, α 5'),
  ('waveWeight a (α 1) * waveWeight b (α 4)','[e]',cut(0,cut(1,pl('[e]'))),None,'α 0 + α 2, α 3 + α 5')])],
'012012':[V('a + b','midVertex a b ![α 1, α 2 + α 3, α 4]','[e]',None,'α 0, α 5'),
 V('a + b','midVertex a b ![α 4, α 5 + α 0, α 1]','[e]',None,'α 2, α 3')],
'012021':[V('a + b','innerVertex a b (α 1 + α 4) (α 2 + α 3)','[e]',None,'α 0, α 5'),
 V('b','vertexWeight b (α 2 + α 3)',aea,'a','α 0, α 1, α 4, α 5'),
 V('a + b','innerVertex b a (α 4 + α 1) (α 5 + α 0)','[e]',None,'α 2, α 3'),
 V('a','vertexWeight a (α 5 + α 0)',aea,'b','α 1, α 2, α 3, α 4'),
 V('a + b','vertexWeight b (α 2 + α 3) * vertexWeight a (α 1 + α 4)','[e]',None,'α 0, α 5'),
 V('a + b','vertexWeight b (α 2 + α 3) * vertexWeight a (α 5 + α 0)','[e]',None,'α 1, α 4'),
 V('a + b','vertexWeight a (α 5 + α 0) * vertexWeight b (α 4 + α 1)','[e]',None,'α 2, α 3')],
}
def loop(w,tb,ph,ln):
    p='![]' if ph is None else f'![{ph}]'; v=f'{w} {p} ![{ln}]'
    if tb==mp(w): return 'massLoop '+v
    if tb==pl(w): return 'plainLoop '+v
    for j in range(5):
        if tb==cut(j,pl(w)): return f'cutLoop {j} (plainLoop {v})'
        if tb==cut(j,mp(w)): return f'cutLoop {j} (massLoop {v})'
        for k in range(5):
            if tb==cut(j,cut(k,pl(w))): return f'cutLoop {j} (cutLoop {k} (plainLoop {v}))'
    assert 0
if __name__=='__main__':
    for w in T:
        print(f'/-- The subtraction terms of the class `{w}`. -/\ndef sub{w} : List Term := [')
        L=[]
        for E,ps in T[w]:
            q=[f'({wt.replace("((","(").replace("))",")") if wt.count("(")==2 and "((" in wt else wt},\n      {loop(word,tb,ph,ln)})' for wt,word,tb,ph,ln in ps]
            A=lambda v:v if v in E else '_'
            L.append(f'  ⟨fun {A("a")} {A("b")} => {E}, fun a b α => [\n    '+',\n    '.join(q)+']⟩')
        print(',\n'.join(L)+']\n')
