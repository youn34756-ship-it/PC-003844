from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

def signs_to_spins(signs):
    result = [1]
    for s in signs:
        result.append(result[-1] * s)
    return tuple(result)

def spins_to_signs(spins):
    return tuple(a * b for a, b in zip(spins, spins[1:]))

def signs_update(q, s, parity):
    row = {s: F(1)}
    for i in range(parity, len(s) - 1, 2):
        updated = defaultdict(F)
        weights = [(b, c, (q+b)*(q+c)) for b,c in product((-1,1), repeat=2)
                   if b*c == s[i]*s[i+1]]
        denominator = sum(w for _,_,w in weights)
        for x,p in row.items():
            for b,c,w in weights:
                updated[x[:i]+(b,c)+x[i+2:]] += p * F(w, denominator)
        row = updated
    return row

def ising_update(q, x, parity):
    row = {x: F(1)}
    for i in range(parity + 1, len(x) - 1, 2):
        updated = defaultdict(F)
        p = F(1, 2) + F(q, 2*(q*q+1))*(x[i-1]+x[i+1])
        for z,w in row.items():
            updated[z[:i]+(1,)+z[i+1:]] += w * p
            updated[z[:i]+(-1,)+z[i+1:]] += w * (1-p)
        row = updated
    return row

def evolve(row, kernel):
    nxt = defaultdict(F)
    for a,p in row.items():
        for b,w in kernel[a].items():
            nxt[b] += p*w
    return nxt

checks = 0
for q, n in product((2,3,4,5), (2,4,6,8)):
    all_states = list(product((-1,1), repeat=n))
    rows = [{s: signs_update(q, s, parity) for s in all_states} for parity in (0,1)]
    for parity, kernel in enumerate(rows):
        for s in all_states:
            y = signs_to_spins(s)
            assert {signs_to_spins(z): p for z,p in kernel[s].items()} == ising_update(q,y,parity)
            for z,p in kernel[s].items():
                assert prod(q+a for a in s)*p == prod(q+b for b in z)*kernel[z][s]
            checks += 1
    start = (1,)*n
    same_parity = [s for s in all_states if prod(s) == 1]
    total = sum(prod(q+a for a in s) for s in same_parity)
    pi = {s: F(prod(q+a for a in s), total) for s in same_parity}
    law = {start: F(1)}
    prev = F(1)/pi[start]
    chi = {}
    for t in range(1,12):
        law = evolve(law, rows[(t-1)%2])
        ret = law[start]/pi[start]
        assert 1 <= ret <= prev
        chi[t] = sum((law.get(s,0)-p)**2/p for s,p in pi.items())
        if t%2:
            assert ret == 1+chi[(t+1)//2]
        prev = ret

print(f"{checks} exact row matches and detailed-balance checks.")
print("All sixteen (q,n) pairs reproduce the odd-depth palindrome identity and collision monotonicity through depth 11.")
