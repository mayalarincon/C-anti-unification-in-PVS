"""
Tests of the executable model of antiunifyAC (python_model/antiunify_ac.py).

Run:  python3 python_model/test_antiunify_ac.py  [number_of_random_cases]

1. Examples with known minimal complete sets of generalizations (free, C, A, AC).
2. Random pairs of terms, checking for every run:
   - the invariants of the PVS development at every step (valid configurations,
     valid_plc?, quad_ok? of every generated choice),
   - the termination measure (every generated configuration is smaller),
   - normality and nonemptiness of the final list,
   - soundness: every final configuration is a generalizer (generalizer_AC?).
3. Completeness (random): for a random pattern g and random instances s = g s1,
   t = g s2, some computed generalization G is at least as specific as g (g <= G).
4. Conservativity: without A and C symbols, there is exactly one final configuration
   and its generalization is Plotkin's least general generalization.
"""

import random
import signal
import sys
import time

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from antiunify_ac import (Signature, const, var, pair, app, binapp, show, subs, vars_of,
                          antiunify_terms, is_generalizer, more_general, minimal_set)

SIG = Signature(A={'fa', 'fac'}, C={'fc', 'fac'})   # fa: A, fc: C, fac: AC; g, h free
a, b, c, d, e = (const(x) for x in 'abcde')


def fa(*xs):
    return nest('fa', xs)


def fac(*xs):
    return nest('fac', xs)


def nest(f, xs):
    t = xs[-1]
    for x in reversed(xs[:-1]):
        t = binapp(f, x, t)
    return t


def fc(x, y):
    return binapp('fc', x, y)


def g(x, y):
    return binapp('g', x, y)


def h(x):
    return app('h', x)


u, v, w = var('u'), var('v'), var('w')

FAILURES = []
TIME_LIMIT = 10      # seconds per random case; larger cases are counted as skipped
SKIPPED = []


class TooLarge(Exception):
    pass


def _alarm(*args):
    raise TooLarge()


signal.signal(signal.SIGALRM, _alarm)


def limited(fun, *args):
    """Run fun(*args) under TIME_LIMIT; returns None (and records a skip) on timeout."""
    signal.alarm(TIME_LIMIT)
    try:
        return fun(*args)
    except TooLarge:
        SKIPPED.append(args)
        return None
    finally:
        signal.alarm(0)


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print('   FAIL:', msg)
    return cond


def run(sig, s, t, fresh='counter'):
    finals, gens, stats = antiunify_terms(sig, s, t, check=True, fresh=fresh)
    check(len(finals) > 0, 'empty final list for %s, %s' % (show(s), show(t)))
    for cf in finals:
        check(not cf.unsolved, 'final configuration not normal')
        check(is_generalizer(sig, cf, 'X', s, t),
              'unsound result %s for %s =? %s' % (show(subs(cf.substitution, var('X'))), show(s), show(t)))
    return finals, gens, stats


def same_up_to_equiv(sig, gs, hs):
    """gs and hs contain the same generalizations up to renaming modulo AC."""
    def eqv(x, y):
        return more_general(sig, x, y) and more_general(sig, y, x)
    return (all(any(eqv(x, y) for y in hs) for x in gs) and
            all(any(eqv(x, y) for x in gs) for y in hs))


# ---------------------------------------------------------------------------
# 1. Examples
# ---------------------------------------------------------------------------

Y, Z = var('Y'), var('Z')
EXAMPLES = [
    ('free',             g(a, b), g(c, b),                 [g(Y, b)]),
    ('free, merging',    g(a, a), g(b, b),                 [g(Y, Y)]),
    ('free, no merging', g(a, b), g(b, a),                 [g(Y, Z)]),
    ('pairs',            h(pair(a, b)), h(pair(a, c)),     [h(pair(a, Y))]),
    ('different heads',  g(a, b), h(a),                    [Y]),
    ('C, crossed',       fc(a, b), fc(b, c),               [fc(b, Y)]),
    ('C, both',          fc(a, b), fc(b, a),               [fc(a, b)]),
    ('C, merging',       fc(a, a), fc(b, b),               [fc(Y, Y)]),
    ('A, two lggs',      fa(a, b, c), fa(a, c),            [fa(a, Y), fa(Y, c)]),
    ('A, segments',      fa(a, b, c, d), fa(e, d),         [fa(Y, d)]),
    ('A, same',          fa(a, b, c), fa(a, b, c),         [fa(a, b, c)]),
    ('AC, common',       fac(a, b, c), fac(a, c, d),       [fac(a, c, Y)]),
    ('AC, permuted',     fac(a, b, c), fac(c, a, b),       [fac(a, b, c)]),
    ('AC, merging',      fac(a, a), fac(b, b),             [fac(Y, Y)]),
    ('AC, distinct',     fac(a, b), fac(c, d),             [fac(Y, Z)]),
    ('AC, nested free',  fac(g(a, b), c), fac(d, g(a, e)), [fac(g(a, Y), Z)]),
    # the direct pairing of fc gives b =? c twice: Solve merges it with the one of fa
    ('mixed',            g(fc(a, b), fa(a, b)), g(fc(b, c), fa(a, c)),
                         [g(fc(b, Y), fa(a, Z)), g(fc(Y, Z), fa(a, Z))]),
]


def test_examples():
    print('1. Examples with known minimal complete sets')
    for name, s, t, expected in EXAMPLES:
        finals, gens, stats = run(SIG, s, t)
        mcsg = minimal_set(SIG, gens)
        ok = check(same_up_to_equiv(SIG, mcsg, expected),
                   '%s: got %s, expected %s' % (name, [show(x) for x in mcsg], [show(x) for x in expected]))
        print('   %-17s %-28s %-28s -> %3d finals, mcsg %s %s' % (
            name, show(s), show(t), len(finals), [show(x) for x in mcsg], 'ok' if ok else ''))


# ---------------------------------------------------------------------------
# Random terms
# ---------------------------------------------------------------------------

def rand_term(rng, depth, leaves, max_args=3):
    if depth == 0 or rng.random() < 0.3:
        return rng.choice(leaves)
    k = rng.choice(['g', 'h', 'fc', 'fa', 'fac', 'fa', 'fac'])
    sub = lambda: rand_term(rng, depth - 1, leaves, max_args)
    if k == 'h':
        return h(sub())
    if k == 'g':
        return g(sub(), sub())
    if k == 'fc':
        return fc(sub(), sub())
    n = rng.randint(2, max_args)
    return nest(k, [sub() for _ in range(n)])


GROUND = [a, b, c]


def rand_instances(rng, depth=3):
    pat = rand_term(rng, depth, [u, v, w, a, b])
    s1 = tuple((x, rand_term(rng, 2, GROUND)) for x in 'uvw')
    s2 = tuple((x, rand_term(rng, 2, GROUND)) for x in 'uvw')
    return subs(s1, pat), subs(s2, pat), pat


def test_random_soundness(n, seed=1):
    print('2. Random pairs: invariants, termination, normality, soundness (%d cases)' % n)
    rng = random.Random(seed)
    tot = {'finals': 0, 'steps': 0, 'max_finals': 0}
    t0 = time.time()
    for i in range(n):
        if i % 2:       # independent terms
            s = rand_term(rng, 3, GROUND)
            t = rand_term(rng, 3, GROUND)
        else:           # instances of a common pattern: the decomposition rules apply
            s, t, _ = rand_instances(rng)
        try:
            r = limited(run, SIG, s, t)
        except AssertionError as ex:
            check(False, 'invariant violated (%s) for %s =? %s' % (ex, show(s), show(t)))
            continue
        if r is None:
            continue
        finals, gens, stats = r
        tot['finals'] += len(finals)
        tot['steps'] += stats['steps']
        tot['max_finals'] = max(tot['max_finals'], len(finals))
    print('   %d cases in %.1f s (%d skipped as too large); %d final configurations (max %d per case), %d steps' % (
        n, time.time() - t0, len(SKIPPED), tot['finals'], tot['max_finals'], tot['steps']))


def test_random_completeness(n, seed=2):
    print('3. Random completeness: some computed generalization is below the pattern (%d cases)' % n)
    rng = random.Random(seed)
    t0 = time.time()
    worst = 0
    skipped = 0
    for i in range(n):
        s, t, pat = rand_instances(rng)

        def case():
            finals, gens, stats = run(SIG, s, t)
            return len(finals), any(more_general(SIG, pat, G) for G in gens)
        r = limited(case)
        if r is None:
            skipped += 1
            continue
        worst = max(worst, r[0])
        check(r[1],
              'incomplete: pattern %s not below any result for %s =? %s' % (show(pat), show(s), show(t)))
    print('   %d cases in %.1f s (%d skipped as too large; max %d final configurations)' % (
        n, time.time() - t0, skipped, worst))


# ---------------------------------------------------------------------------
# 4. Conservativity w.r.t. Plotkin's lgg
# ---------------------------------------------------------------------------

def plotkin_lgg(s, t, table):
    if s == t and s[0] != 'pair' and s[0] != 'app':
        return s
    if s[0] == 'pair' and t[0] == 'pair':
        return pair(plotkin_lgg(s[1], t[1], table), plotkin_lgg(s[2], t[2], table))
    if s[0] == 'app' and t[0] == 'app' and s[1] == t[1]:
        return app(s[1], plotkin_lgg(s[2], t[2], table))
    if (s, t) not in table:
        table[(s, t)] = var('Z%d' % len(table))
    return table[(s, t)]


def test_conservativity(n, seed=3):
    print('4. Conservativity: no A/C symbols gives Plotkin\'s lgg (%d cases)' % n)
    empty = Signature()
    rng = random.Random(seed)
    for i in range(n):
        s = rand_term(rng, 4, GROUND)
        t = rand_term(rng, 4, GROUND)
        finals, gens, stats = run(empty, s, t)
        if check(len(finals) == 1, 'syntactic case with %d final configurations' % len(finals)):
            lgg = plotkin_lgg(s, t, {})
            check(more_general(empty, lgg, gens[0]) and more_general(empty, gens[0], lgg),
                  'not Plotkin lgg: %s vs %s' % (show(gens[0]), show(lgg)))
    print('   done')


def test_growth():
    print('6. Growth of the number of final configurations')
    for n in range(2, 6):
        xs = [const('a%d' % i) for i in range(n)]
        ys = [const('b%d' % i) for i in range(n)]
        row = []
        for f in ('fa', 'fac'):
            t0 = time.time()
            r = limited(antiunify_terms, SIG, nest(f, xs), nest(f, ys), False)
            row.append('%s: %s' % (f, ('%7d finals, %6d steps, %5.1f s' % (len(r[0]), r[2]['steps'], time.time() - t0))
                                    if r else '   > %d s' % TIME_LIMIT))
        print('   n = %d   %s' % (n, '   '.join(row)))


def test_pvs_fresh_labels(n, seed=4):
    print('5. Literal freshLabel(vars(plc)) and label threading of decl (%d small cases)' % n)
    rng = random.Random(seed)
    for name, s, t, expected in EXAMPLES:
        run(SIG, s, t, fresh='pvs')
    for i in range(n):
        pat = rand_term(rng, 2, [u, v, a, b])
        s = subs(tuple((x, rand_term(rng, 1, GROUND)) for x in 'uv'), pat)
        t = subs(tuple((x, rand_term(rng, 1, GROUND)) for x in 'uv'), pat)
        try:
            r1 = limited(run, SIG, s, t, 'pvs')
            if r1 is None:
                continue
            r2 = run(SIG, s, t, 'counter')
            check(len(r1[0]) == len(r2[0]), 'fresh modes give different numbers of results')
        except AssertionError as ex:
            check(False, 'invariant violated with freshLabel (%s) for %s =? %s' % (ex, show(s), show(t)))
    print('   done')


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    test_examples()
    test_random_soundness(N)
    test_random_completeness(N)
    test_conservativity(N)
    test_pvs_fresh_labels(max(N // 5, 20))
    test_growth()
    print()
    print('FAILURES: %d' % len(FAILURES))
    for f in FAILURES[:20]:
        print('  ', f)
    sys.exit(1 if FAILURES else 0)
