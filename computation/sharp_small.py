"""Certified comparison of uniform-tree Jensen gaps for 2 to 199 leaves.

This script uses only the Python standard library. Decimal multiplication
encodes integer polynomial convolution in a power-of-ten base. Its context
traps *both* rounded and inexact results. All comparisons use integer bounds.
"""
from decimal import Decimal, Inexact, Rounded, localcontext
from fractions import Fraction
from math import comb

NMAX = 199
SCALE = 10**26


def ln_ratio(p, q):
    """Enclose ln(p/q) for 1 <= p/q <= 2 using the arctanh series."""
    assert q <= p <= 2*q
    z = Fraction(p-q,p+q)
    z2 = z*z
    term = z
    low = Fraction(0)
    for k in range(34):
        low += 2*term/(2*k+1)
        term *= z2
    return low, low + 2*term/(69*(1-z2))


def log2_range(n, ln2):
    e = n.bit_length()-1
    a, b = ln_ratio(n, 2**e)
    return e+a/ln2[1], e+b/ln2[0]


def fmt(x):
    return f'{x//SCALE}.{x%SCALE:026d}'


def enclose(n, coeffs, count, ln2):
    reciprocal_sum = 0
    depth_sum = 0
    tree_count = 0
    for s, ways in coeffs:
        tree_count += ways
        depth_sum += s*ways
        reciprocal_sum += (SCALE//s)*ways
    assert tree_count == count
    # Independent closed form for the first Sackin moment.
    assert depth_sum == 4**(n-1)-n*count
    # SCALE//s <= SCALE/s < SCALE//s+1. The total weights sum to 1.
    lo = Fraction(reciprocal_sum,count)-Fraction(SCALE*count,depth_sum)
    hi = lo+1
    l, h = log2_range(n,ln2)
    low = n*l*max(0,lo)  # Jensen's inequality.
    high = n*h*hi
    return low.numerator//low.denominator,-(-high.numerator//high.denominator)


def values(nmax):
    cats = [0]+[comb(2*(n-1),n-1)//n for n in range(1,nmax+1)]
    width = len(str(cats[-1]))     # Every polynomial coefficient is < 10**width.
    smax = (nmax-1)*(nmax+2)//2
    ln2 = ln_ratio(2,1)
    results = []
    with localcontext() as ctx:
        ctx.prec = width*(smax+3)+10
        ctx.Emax = 2*ctx.prec
        ctx.traps[Rounded] = ctx.traps[Inexact] = True
        tables = [Decimal(0),Decimal(1)]
        for n in range(2,nmax+1):
            conv = sum((tables[i]*tables[n-i] for i in range(1,(n+1)//2)),Decimal(0))*2
            if n%2==0:
                conv += tables[n//2]**2
            current = conv.scaleb(width*n)
            tables.append(current)
            # A Decimal has an arbitrary integral exponent. Fixed formatting
            # reconstructs both that shift and all internal zero coefficients.
            digits = format(current,'f')
            cells = (len(digits)+width-1)//width
            digits = digits.zfill(cells*width)
            coeffs = ((s,int(digits[(cells-1-s)*width:(cells-s)*width]))
                      for s in range(1,cells))
            results.append((n,*enclose(n,coeffs,cats[n],ln2)))
    return results


def check():
    vals = values(NMAX)
    n54, lo54, hi54 = vals[54-2]
    assert n54 == 54
    contenders = sorted((w for w in vals if w[0] != 54),
                        key=lambda w:w[2],reverse=True)
    runner = contenders[0]
    assert lo54 > runner[2]
    assert runner[1] > max(w[2] for w in contenders[1:])
    print('checked', vals[0][0], 'through', vals[-1][0])
    print('largest',n54,fmt(lo54),fmt(hi54))
    print('second largest',runner[0],fmt(runner[1]),fmt(runner[2]))
    print('greatest remaining upper endpoint',fmt(max(w[2] for w in contenders[1:])))


if __name__=='__main__':
    check()
