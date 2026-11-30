from fractions import Fraction as F
L=F(592746050782,10**12); U=F(592746050794,10**12)
# smallest-denominator rational in [L,U] via Stern-Brocot
def simplest(L,U):
    # returns fraction with least denominator in [L,U]
    import math
    fl=math.floor(L)
    if fl+ (1 if L>fl else 0) <= U and (L==fl or math.ceil(L)<=U):
        c=math.ceil(L)
        if c<=U: return F(c)
    # L,U in (fl, fl+1)
    r=simplest(1/(U-fl),1/(L-fl))
    return fl+1/r
s=simplest(L,U); print("simplest rational in envelope:",s, float(s), "denominator", s.denominator)
# continued fraction of Jacobsen value
x=F(5927460507921,10**13); cf=[]; y=x
for i in range(14):
    a=int(y); cf.append(a); y=y-a
    if y==0: break
    y=1/y
print("CF of 0.5927460507921:",cf)
