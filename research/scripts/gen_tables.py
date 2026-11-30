"""Emit Lean data (order, ext, adj, outs) for the bitmask exploration of a domain."""
import sys
def nb(z):
    x,y=z; return [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]
def tables(d, name):
    d=sorted(set(d), key=lambda z:(abs(z[0])+abs(z[1]),z))
    assert d[0]==(0,0)
    idx={z:i for i,z in enumerate(d)}
    def mask(z): return sum(1<<idx[w] for w in nb(z) if w in idx)
    ext=sorted({w for z in d for w in nb(z) if w not in idx})
    adj=[mask(z) for z in d]; outs=[mask(y) for y in ext]
    L=lambda l:'['+', '.join(f'({x}, {y})' for x,y in l)+']'
    return f"""def {name}Order : List Site := {L(d)}
def {name}Ext : List Site := {L(ext)}
def {name}Adj : List ℕ := {adj}
def {name}Outs : List ℕ := {outs}
"""
if __name__=='__main__':
    pass
    print(tables(eval(sys.argv[2]), sys.argv[1]))
