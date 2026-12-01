"""Integer interval certificate for the uniform-tree Jensen gap.

The Catalan recurrence produces the moment generating series.  Every interval
endpoint is an integer in units of 1 / SCALE. No floating point operations are
used. Python 3.9+; no third-party dependencies.
"""
from fractions import Fraction as F
from math import comb, isqrt
from collections import defaultdict

SCALE = 10**75
CUTOFF = 2**17


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    @staticmethod
    def nat(n):
        return I(n*SCALE, n*SCALE)

    def scale(self, num, den=1):
        assert den > 0
        if num >= 0:
            return I(self.lo*num//den, -(-self.hi*num//den))
        return I(self.hi*num//den, -(-self.lo*num//den))

    def __add__(self, b):
        return I(self.lo+b.lo, self.hi+b.hi)

    def __sub__(self, b):
        return I(self.lo-b.hi, self.hi-b.lo)

    def __mul__(self, b):
        ends = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(ends)//SCALE, -(-max(ends)//SCALE))

    def recip(self):
        assert self.lo > 0
        return I(SCALE*SCALE//self.hi, -(-SCALE*SCALE//self.lo))


def add(*terms):
    out = defaultdict(F)
    for a, p in terms:
        for k,v in p.items():
            out[k] += a*v
    return {k:v for k,v in out.items() if v}


def mul(p, q):
    out = defaultdict(F)
    for k, v in p.items():
        for l, w in q.items():
            out[k+l] += v*w
    return dict(out)


def deriv(p, n):
    for _ in range(n):
        p = add((1, {k:k*v/2 for k,v in p.items()}),
                (-1, {k-2:k*v/2 for k,v in p.items()}))
    return p


def make_moments():
    m = [{0:F(1, 2), 1:F(-1, 2)}]
    u = m.copy()
    for j in range(1, 5):
        low = add(*[(comb(j, i), deriv(m[i], j-i)) for i in range(j)])
        rhs = add((2, mul(m[0], low)),
                  *[(comb(j, i), mul(u[i], u[j-i])) for i in range(1,j)])
        m.append({k-1:v for k,v in rhs.items()})
        u.append(add((1,m[-1]), (1,low)))
    return [[(k,v.numerator,v.denominator) for k,v in p.items()]
            for p in m[1:]]


def check():
    # The analytic tail uses monotonicity of R_m / sqrt(m), starting at m = 16.
    assert 5*4**16 < 9*4*comb(32,16)
    assert CUTOFF-1 > 360**2
    assert 31*17*10**6 < 17082*90*360
    polys = make_moments()
    maxpower = max(-k for p in polys for k,_,_ in p)
    r = I.nat(4)  # [z^1] (1-4z)^(-1) / Catalan_0.
    zero = I.nat(0)
    max_upper = (0, 0)
    upper_from_200 = (0, 0)
    last = 1
    for n in range(2, CUTOFF):
        # [z^n](1-4z)^(-1) / Catalan_(n-1) = n 4^n / C(2n-2,n-1).
        r = r.scale(2*n, 2*n-3)
        coeff = {1:I.nat(-2), 0:zero, -1:I.nat(4*n-2), -2:r}
        for k in range(3, maxpower+1):
            coeff[-k] = coeff[2-k].scale(2*n+k-2, k-2)
        root = isqrt(n*SCALE*SCALE)
        invroot = I(root, root+1).recip()
        invnorm = invroot.scale(1,n)
        weight = I.nat(1)
        moments = []
        for p in polys:
            weight = weight*invnorm
            total = zero
            for k,num,den in p:
                total = total+coeff[k].scale(num,den)
            moments.append(total*weight)
        m1,m2,m3,m4 = moments
        # log2(n) is enclosed using 2^b <= n^64 < 2^(b+1).
        b = (n**64).bit_length()-1
        log2 = I(b*SCALE//64, -(-(b+1)*SCALE//64))
        lower_support = log2*invroot
        # h(x)=1-a x+b x^2, decimal rationals with denominator 1000.
        an, bn = ((1140,311) if n < 130 else (1060,267))
        d = 1000
        u = an**2+2*bn*d
        v = 2*an*bn
        w = bn*bn
        poly = (I.nat(1)-m1.scale(2*an,d)+m2.scale(u,d*d)
                -m3.scale(v,d*d)+m4.scale(w,d*d))
        corr = (I.nat(2*an).scale(1,d)-m1.scale(u,d*d)
                +m2.scale(v,d*d)-m3.scale(w,d*d)-m1.recip())
        gap = poly+lower_support*corr
        assert gap.hi*10**6 < 18171*SCALE, (n,gap.hi)
        max_upper = max(max_upper,(gap.hi,n))
        if n >= 200:
            assert gap.hi*10**6 < 17082*SCALE, n
            upper_from_200 = max(upper_from_200,(gap.hi,n))
        last = n
    print("From n=200 through", last, "the largest upper endpoint is",
          upper_from_200[0], "/", SCALE, "at n =", upper_from_200[1])
    print("verified",2,last,"upper bound",max_upper[0],"/",SCALE,
          "attained by that bound at",max_upper[1])


if __name__ == "__main__":
    check()
