"""Recompute the rational bounds in Paper IV using Python 3.10+.

All comparisons use exact integers or fractions. No simulations, special-function
libraries, Lean artifacts or network access are needed. The high-precision
cross-check also computes its own pi interval, via Machin's formula.
"""

from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def atan_bounds(k, m):
    """Alternating series for atan(1/k), with m even."""
    assert k > 1 and m % 2 == 0
    lo = sum(Q((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(m))
    return lo, lo + Q(1, (2*m+1)*k**(2*m+1))


def pi_bounds():
    a, b = atan_bounds(5, 44)
    c, d = atan_bounds(239, 14)
    return 16*a-4*d, 16*b-4*c


def radical(x, places=54):
    """Enclose the positive square root on a rational grid."""
    assert x > 0
    base = 10**places
    k = isqrt((x.numerator*base**2)//x.denominator)
    return Q(k, base), Q(k+1, base)


def integral(m, x):
    """A_m in Paper IV, evaluated by Horner's rule."""
    a, y = Q(0), -x*x/2
    for j in reversed(range(m)):
        a = a*y + Q(1, (2*j+1)*factorial(j))
    return x*a


def F(x):
    return 1 + 2*x*x + x**4/2


def certificate():
    xl, xh = map(Q, ('0.62243544783599295797128', '0.62243544783599295797129'))
    fl, fh = map(Q, ('1.8499011822970574808883', '1.8499011822970574808885'))
    rl, rh = map(Q, ('1.11573782568844815334130', '1.11573782568844815334133'))
    sl, sh = map(Q, ('0.6031337437727431879533', '0.6031337437727431879535'))
    assert 0 < xl < xh and (3*xl**2+2)**2 < 10 < (3*xh**2+2)**2
    assert 0 < fl < F(xl) < F(xh) < fh
    assert 0 < rl and rl**2 < 2*xl < 2*xh < rh**2
    assert 0 < sl < rl/fh < rh/fl < sh

    pl, ph = map(Q, ('3.14159265358979323846', '3.14159265358979323847'))
    dl, dh = map(Q, ('2.506628274631000502414', '2.506628274631000502419'))
    zl, zh = map(Q, ('1.28155156554460046696', '1.28155156554460046697'))
    kl, kh = '1.54589398712946991072', '1.54589398712946991074'
    a, b = pi_bounds()
    assert pl < a < b < ph
    assert 0 < dl and dl**2 < 2*pl < 2*ph < dh**2
    assert 0 < zl < zh
    assert integral(21, zl) < Q(2, 5)*dl < Q(2, 5)*dh < integral(20, zh)
    assert Q(kl) < 2*sl*zl < 2*sh*zh < Q(kh)
    for name in ('paper/gaussian-window.tex', 'paper/gaussian-window-zh.tex',
                 'Triadic/WidthCertificate.lean'):
        source = (ROOT/name).read_text(encoding='utf8')
        assert kl in source and kh in source, name
    print(f'Paper IV and Lean endpoints verified: {kl} < K < {kh}')
    return Q(kl), Q(kh)


def cross_check(kl, kh):
    """Recompute both factors at a finer resolution from their definitions."""
    pl, ph = pi_bounds()
    goal_lo = Q(2, 5)*radical(2*pl)[0]
    goal_hi = Q(2, 5)*radical(2*ph)[1]
    xlo = radical((radical(Q(10))[0]-2)/3)[0]
    xhi = radical((radical(Q(10))[1]-2)/3)[1]
    slo = radical(2*xlo)[0]/F(xhi)
    shi = radical(2*xhi)[1]/F(xlo)
    # Find consecutive fixed-point endpoints. Odd m gives an upper
    # polynomial bound, even m a lower one, by the derivative induction.
    base = 10**42
    left, right = 0, 2*base
    while right-left > 1:
        mid = (left+right)//2
        if integral(45, Q(mid, base)) < goal_lo:
            left = mid
        else:
            right = mid
    zlo, zhi = Q(left, base), Q(right, base)
    assert integral(45, zlo) < goal_lo < goal_hi < integral(44, zhi)
    lo, hi = 2*slo*zlo, 2*shi*zhi
    assert kl < lo < hi < kh
    # Recompute the leading 40 decimal places by outward rounding.
    unit = 10**40
    start, end = int(lo*unit), -((-hi*unit)//1)
    assert end-start == 1 and Q(start, unit) < lo and hi < Q(end, unit)
    print('Independent interval using rational arithmetic:')
    for label, val in (('lower', start), ('upper', end)):
        print(f'  {label} = {val//unit}.{val%unit:040d}')
    for name in ('paper/gaussian-window.tex', 'paper/gaussian-window-zh.tex'):
        rounded = Q('1.54589398712946991073')
        margin = Q(1, 2*10**20)
        assert rounded-margin < lo < hi < rounded+margin
        assert '1.54589398712946991073' in (ROOT/name).read_text(encoding='utf8')
    print('Rounded value in both abstracts verified.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    cross_check(*certificate())
