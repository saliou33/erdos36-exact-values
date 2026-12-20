"""Independent check of the witnesses in witnesses.txt (plain Python, no Lean, no dependencies).

Each line is "n T x1,x2,...": X is a subset of {1..2n} with |X| = n, Y = {1..2n} minus X.
For every difference k the script counts pairs (a, b) in X x Y with a - b = k and checks the
largest count is T. It also checks that T is the least integer >= 0.38063623 n, so that
Samar's lower bound a(n) >= 0.38063623 n forces a(n) = T.

Usage: python3 scripts/verify.py [witnesses.txt]"""
import sys
from collections import Counter
from fractions import Fraction

C = Fraction(38063623, 100000000)
path = sys.argv[1] if len(sys.argv) > 1 else "witnesses.txt"
ok = True
for line in open(path):
    if not line.strip():
        continue
    n, T, xs = line.split()
    n, T = int(n), int(T)
    X = [int(v) for v in xs.split(",")]
    good = len(X) == n == len(set(X)) and all(1 <= x <= 2 * n for x in X)
    Xs = set(X)
    Y = [b for b in range(1, 2 * n + 1) if b not in Xs]
    worst = max(Counter(a - b for a in X for b in Y).values())
    lower = -((-C * n).numerator // (-C * n).denominator)  # ceil(C n)
    good = good and worst == T and lower == T
    ok = ok and good
    print(f"n={n}: |X|={len(X)}, max overlap {worst}, ceil(0.38063623 n) = {lower} -> "
          f"{'a(%d) = %d' % (n, T) if good else 'FAIL'}")
sys.exit(0 if ok else 1)
