"""The four two-photon-line vertex graphs as chains of tokens."""
S=lambda v:('S',v)
rain=['a',S('1'),'b',S('3'),'b',S('1'),'a']; rain2=['b',S('2'),'a',S('3'),'a',S('2'),'b']
cr=['a',S('1'),'b',S('3'),'a',S('2'),'b']; cr2=['b',S('2'),'a',S('3'),'b',S('1'),'a']
G={'ladder':(rain,[3]),'self':(rain,[1]),'self_':(rain,[5]),'ladder2':(rain2,[3]),'self2':(rain2,[1]),'cross':(cr,[3]),'corner':(cr,[1]),'corner_':(cr,[5]),'cross2':(cr2,[3])}
