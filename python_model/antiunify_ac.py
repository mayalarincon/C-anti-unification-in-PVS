"""
Executable model of the PVS anti-unification algorithm antiunifyAC
(theory antiunif_AC_algorithm, with antiunif_AC, antiunif_AC_decl, AC_choices).

Terms follow the PVS datatype first_order_term:
    ('const', a) | ('var', X) | ('unit',) | ('pair', t1, t2) | ('app', f, arg)
A binary symbol f is applied as app(f, pair(s, t)).

Symbol classes (parameters A_symbol, C_symbol of the PVS theories):
    free : neither A nor C          -> rule DecF
    C    : C and not A              -> rule DecFC   (direct and crossed)
    A    : A and not C              -> rule DecFA   (all pairs of splittings)
    AC   : A and C                  -> rule DecFAC  (all pairs of bipartitions)

A configuration has an unsolved and a solved list of AUTs (label, lhs, rhs) and
a substitution, a list of bindings (X, t) where the head is applied last
(subs(cons(b, sigma))(t) = subs(b, subs(sigma)(t))), as in first_order_substitution.
"""

from collections import namedtuple
from itertools import product

# ---------------------------------------------------------------------------
# Terms
# ---------------------------------------------------------------------------

UNIT = ('unit',)


def const(a):
    return ('const', a)


def var(x):
    return ('var', x)


def pair(s, t):
    return ('pair', s, t)


def app(f, a):
    return ('app', f, a)


def binapp(f, s, t):
    return app(f, pair(s, t))


def size(t):
    k = t[0]
    if k == 'pair':
        return 1 + size(t[1]) + size(t[2])
    if k == 'app':
        return 1 + size(t[2])
    return 1


def vars_of(t):
    k = t[0]
    if k == 'var':
        return {t[1]}
    if k == 'pair':
        return vars_of(t[1]) | vars_of(t[2])
    if k == 'app':
        return vars_of(t[2])
    return set()


def show(t):
    k = t[0]
    if k == 'const':
        return t[1]
    if k == 'var':
        return t[1]
    if k == 'unit':
        return '()'
    if k == 'pair':
        return '<%s, %s>' % (show(t[1]), show(t[2]))
    f, a = t[1], t[2]
    if a[0] == 'pair':
        return '%s(%s, %s)' % (f, show(a[1]), show(a[2]))
    return '%s(%s)' % (f, show(a))


class Signature:
    def __init__(self, A=(), C=()):
        self.A = set(A)
        self.C = set(C)

    def bin_symbol(self, f):
        return f in self.A or f in self.C

    # flattening and right-associated rebuilding (first_order_AC_terms)
    def f_app(self, f, t):
        return t[0] == 'app' and t[1] == f and t[2][0] == 'pair'

    def flat(self, f, t):
        if self.f_app(f, t):
            return self.flat(f, t[2][1]) + self.flat(f, t[2][2])
        return [t]

    def build(self, f, nel):
        assert len(nel) >= 1
        if len(nel) == 1:
            return nel[0]
        return binapp(f, nel[0], self.build(f, nel[1:]))

    def AC_term(self, t):
        k = t[0]
        if k == 'pair':
            return self.AC_term(t[1]) and self.AC_term(t[2])
        if k == 'app':
            return self.AC_term(t[2]) and (not self.bin_symbol(t[1]) or t[2][0] == 'pair')
        return True

    # normal form modulo A, C, AC: eq_AC(s, t) iff norm(s) == norm(t)
    def norm(self, t):
        k = t[0]
        if k == 'pair':
            return ('pair', self.norm(t[1]), self.norm(t[2]))
        if k != 'app':
            return t
        f, a = t[1], t[2]
        if f in self.A and a[0] == 'pair':
            args = [self.norm(x) for x in self.flat(f, t)]
            if f in self.C:
                args.sort(key=repr)
            return ('Aapp', f, tuple(args))
        if f in self.C and a[0] == 'pair':
            return ('Capp', f, tuple(sorted([self.norm(a[1]), self.norm(a[2])], key=repr)))
        return ('app', f, self.norm(a))

    def eq_AC(self, s, t):
        return self.norm(s) == self.norm(t)


# ---------------------------------------------------------------------------
# Substitutions
# ---------------------------------------------------------------------------

def subs1(X, s, t):
    k = t[0]
    if k == 'var':
        return s if t[1] == X else t
    if k == 'pair':
        return pair(subs1(X, s, t[1]), subs1(X, s, t[2]))
    if k == 'app':
        return app(t[1], subs1(X, s, t[2]))
    return t


def subs(sigma, t):
    """sigma is a tuple of bindings; the last binding is applied first."""
    for (X, s) in reversed(sigma):
        t = subs1(X, s, t)
    return t


# ---------------------------------------------------------------------------
# AUTs and configurations
# ---------------------------------------------------------------------------

AUT = namedtuple('AUT', 'label lhs rhs')
Conf = namedtuple('Conf', 'unsolved solved substitution')


def aut_size(a):
    return size(a.lhs) + size(a.rhs)


def lsize(laut):
    return sum(aut_size(a) for a in laut)


def vars_conf(c):
    V = set()
    for a in c.unsolved + c.solved:
        V |= {a.label} | vars_of(a.lhs) | vars_of(a.rhs)
    for (X, t) in c.substitution:
        V |= {X} | vars_of(t)
    return V


def vars_plc(plc):
    V = set()
    for c in plc[0] + plc[1]:
        V |= vars_conf(c)
    return V


def fresh_label(V):
    """freshLabel: some variable not in V (here: the first Y<k>)."""
    if isinstance(V, _Fresh):
        V.au.counter += 1
        return 'Y%d' % V.au.counter
    k = 0
    while 'Y%d' % k in V:
        k += 1
    return 'Y%d' % k


# ---------------------------------------------------------------------------
# Choices (AC_choices): splittings, bipartitions and their products
# ---------------------------------------------------------------------------

def splits(tl):
    """All (prefix, suffix) with nonempty prefix and suffix, in the order of AC_choices.splits."""
    if len(tl) <= 1:
        return []
    res = [([tl[0]], tl[1:])]
    for (l, r) in splits(tl[1:]):
        res.append(([tl[0]] + l, r))
    return res


def parts(tl):
    if not tl:
        return [([], [])]
    rest = parts(tl[1:])
    return [([tl[0]] + l, r) for (l, r) in rest] + [(l, [tl[0]] + r) for (l, r) in rest]


def bipartitions(tl):
    return [(l, r) for (l, r) in parts(tl) if l and r]


def prod(lch1, lch2):
    return [(c1, c2) for c1 in lch1 for c2 in lch2]


# ---------------------------------------------------------------------------
# The algorithm
# ---------------------------------------------------------------------------

class AntiUnifier:
    def __init__(self, sig, check=True, fresh='counter'):
        """fresh='pvs' computes freshLabel(vars(plc)) literally (quadratic);
        fresh='counter' takes a never used label, which is also fresh for vars(plc)."""
        self.sig = sig
        self.check = check
        self.fresh = fresh
        self.counter = 0
        self.labels = {}          # label -> (lhs, rhs) of every AUT created so far
        self.stats = {'steps': 0, 'DecF': 0, 'DecFC': 0, 'DecFA': 0, 'DecFAC': 0,
                      'DecP': 0, 'Synt': 0, 'Solve': 0, 'move': 0, 'max_list': 0}

    # --- classification of the first AUT ---------------------------------
    def rule(self, aut):
        l, r = aut.lhs, aut.rhs
        if l[0] == 'app' and r[0] == 'app' and l[1] == r[1]:
            f = l[1]
            if f in self.sig.A and f in self.sig.C:
                return 'DecFAC'
            if f in self.sig.A:
                return 'DecFA'
            if f in self.sig.C:
                return 'DecFC'
            return 'DecF'
        if l[0] == 'pair' and r[0] == 'pair':
            return 'DecP'
        if l[0] not in ('app', 'pair') and l == r:
            return 'Synt'
        return 'Solve'

    # --- the rules: each returns the list step(plc) of new configurations ---
    def step(self, plc):
        c = plc[0][0]
        aut = c.unsolved[0]
        rest = c.unsolved[1:]
        X, l, r = aut.label, aut.lhs, aut.rhs
        rule = self.rule(aut)
        self.stats[rule] += 1
        V = vars_plc(plc) if self.fresh == 'pvs' else _Fresh(self)
        if rule == 'DecF':
            y = fresh_label(V)
            return [Conf((AUT(y, l[2], r[2]),) + rest, c.solved,
                         ((X, app(l[1], var(y))),) + c.substitution)]
        if rule == 'DecP':
            y1 = fresh_label(V)
            y2 = fresh_label(V | {y1})
            return [Conf((AUT(y1, l[1], r[1]), AUT(y2, l[2], r[2])) + rest, c.solved,
                         ((X, pair(var(y1), var(y2))),) + c.substitution)]
        if rule == 'DecFC':
            f = l[1]
            s1, s2, t1, t2 = l[2][1], l[2][2], r[2][1], r[2][2]
            y1 = fresh_label(V)
            y2 = fresh_label(V | {y1})
            y3 = fresh_label(V | {y1, y2})
            y4 = fresh_label(V | {y1, y2, y3})
            cp = Conf((AUT(y1, s1, t1), AUT(y2, s2, t2)) + rest, c.solved,
                      ((X, binapp(f, var(y1), var(y2))),) + c.substitution)
            cpp = Conf((AUT(y3, s1, t2), AUT(y4, s2, t1)) + rest, c.solved,
                       ((X, binapp(f, var(y3), var(y4))),) + c.substitution)
            return [cpp, cp]
        if rule in ('DecFA', 'DecFAC'):
            f = l[1]
            choose = splits if rule == 'DecFA' else bipartitions
            Q = prod(choose(self.sig.flat(f, l)), choose(self.sig.flat(f, r)))
            return self.decl(c, f, Q, V)
        if rule == 'Synt':
            return [Conf(rest, c.solved, ((X, l),) + c.substitution)]
        # Solve
        for s in c.solved:
            if self.sig.eq_AC(aut.lhs, s.lhs) and self.sig.eq_AC(aut.rhs, s.rhs):
                return [Conf(rest, c.solved, ((X, var(s.label)),) + c.substitution)]
        return [Conf(rest, (aut,) + c.solved, c.substitution)]

    def quad_ok(self, c, f, q):
        """quad_ok? of antiunif_AC_decl (admissibility of a pair of choices)."""
        sig = self.sig
        (L1, L2), (R1, R2) = q
        aut = c.unsolved[0]
        if not (L1 and L2 and R1 and R2):
            return False
        bl1, bl2, br1, br2 = (sig.build(f, x) for x in (L1, L2, R1, R2))
        ok = all(sig.AC_term(u) for u in L1 + L2 + R1 + R2)
        ok = ok and set().union(*map(vars_of, L1 + L2)) == vars_of(aut.lhs)
        ok = ok and set().union(*map(vars_of, R1 + R2)) == vars_of(aut.rhs)
        ok = ok and size(bl1) + size(bl2) < size(aut.lhs)
        ok = ok and size(br1) + size(br2) < size(aut.rhs)
        ok = ok and sig.eq_AC(binapp(f, bl1, bl2), aut.lhs)
        ok = ok and sig.eq_AC(binapp(f, br1, br2), aut.rhs)
        return ok

    def decl(self, c, f, Q, W):
        """decl of antiunif_AC_decl: one configuration per admissible pair of
        choices; the fresh labels are threaded through W."""
        out = []
        W = set(W) if self.fresh == 'pvs' else W
        for q in Q:
            V = (vars_conf(c) | W) if self.fresh == 'pvs' else _Fresh(self)
            y1 = fresh_label(V)
            y2 = fresh_label(V | {y1})
            if self.quad_ok(c, f, q):
                (L1, L2), (R1, R2) = q
                b = self.sig.build
                aut = c.unsolved[0]
                out.append(Conf((AUT(y1, b(f, L1), b(f, R1)), AUT(y2, b(f, L2), b(f, R2)))
                                + c.unsolved[1:], c.solved,
                                ((aut.label, binapp(f, var(y1), var(y2))),) + c.substitution))
            elif self.check:
                raise AssertionError('quad_ok? fails for a generated choice')
            if self.fresh == 'pvs':
                W |= {y1, y2}
        return out

    # --- the main loop: antiunifyAC --------------------------------------
    def antiunify(self, plc, max_steps=10 ** 7):
        L1, L2 = list(plc[0]), list(plc[1])
        if self.check:
            self.check_valid_plc((L1, L2))
            for c in L1 + L2:
                for a in c.unsolved + c.solved:
                    self.labels[a.label] = (a.lhs, a.rhs)
        while L1:
            c = L1[0]
            if c.unsolved:
                new = self.step((L1, L2))
                if self.check:
                    assert new, 'step(plc) is empty'
                    for n in new:   # termination measure: each new configuration is smaller
                        assert lsize(n.unsolved) < lsize(c.unsolved), 'measure does not decrease'
                        self.check_valid_conf(n)
                        for a in n.unsolved + n.solved:   # valid_plc?: unique labels
                            if a.label in self.labels:
                                assert self.labels[a.label] == (a.lhs, a.rhs), \
                                    'label shared by different AUTs'
                            self.labels[a.label] = (a.lhs, a.rhs)
                L1 = new + L1[1:]
            else:
                self.stats['move'] += 1
                L2 = [c] + L2
                L1 = L1[1:]
            self.stats['steps'] += 1
            self.stats['max_list'] = max(self.stats['max_list'], len(L1))
            if self.stats['steps'] > max_steps:
                raise RuntimeError('too many steps')
        return (L1, L2)

    # --- invariants of the PVS development -------------------------------
    def check_valid_conf(self, c):
        sig = self.sig
        allA = c.unsolved + c.solved
        labels = [a.label for a in allA]
        tvars = set()
        for a in allA:
            tvars |= vars_of(a.lhs) | vars_of(a.rhs)
            assert sig.AC_term(a.lhs) and sig.AC_term(a.rhs), 'non AC-term'
        assert len(set(labels)) == len(labels), 'repeated label in a configuration'
        assert not (set(labels) & tvars), 'label occurs in a term'
        dom = {X for (X, _) in c.substitution}
        assert not (dom & set(labels)), 'label in the domain of the substitution'
        assert not (dom & tvars), 'term variable in the domain of the substitution'
        for i, a in enumerate(c.solved):            # validSolvedAUTs?
            assert self.rule(a) == 'Solve', 'solved AUT not in solved form'
            for b in c.solved[i + 1:]:
                assert not (sig.eq_AC(a.lhs, b.lhs) and sig.eq_AC(a.rhs, b.rhs)), 'repeated solved AUT'

    def check_valid_plc(self, plc):
        seen = {}
        for c in plc[0] + plc[1]:
            self.check_valid_conf(c)
            for a in c.unsolved + c.solved:
                if a.label in seen:
                    assert seen[a.label] == (a.lhs, a.rhs), 'label shared by different AUTs'
                seen[a.label] = (a.lhs, a.rhs)


class _Fresh:
    """Stand-in for the set of used variables in fresh_label (counter mode)."""
    def __init__(self, au):
        self.au = au

    def __or__(self, other):
        return self

    def __contains__(self, y):
        return False


def antiunify_terms(sig, s, t, check=True, fresh='counter'):
    """Anti-unify s and t: returns the list of final configurations, the generalizations
    subs(sigma)(X), and the statistics."""
    X = 'X'
    assert X not in vars_of(s) | vars_of(t)
    au = AntiUnifier(sig, check, fresh)
    c0 = Conf((AUT(X, s, t),), (), ())
    _, finals = au.antiunify(([c0], []))
    gens = [subs(c.substitution, var(X)) for c in finals]
    return finals, gens, au.stats


def build_subs_left(solved):
    return tuple((a.label, a.lhs) for a in solved)


def build_subs_right(solved):
    return tuple((a.label, a.rhs) for a in solved)


def is_generalizer(sig, c, X, s, t):
    """generalizer_AC? of the PVS soundness theorem for the AUT X: s =? t."""
    sigma = c.substitution
    g = subs(sigma, var(X))
    return (sig.eq_AC(subs(build_subs_left(c.solved), g), s) and
            sig.eq_AC(subs(build_subs_right(c.solved), g), t))


# ---------------------------------------------------------------------------
# Matching modulo A, C, AC on normal forms (for the generalization order)
# ---------------------------------------------------------------------------

def _bind(sigma, X, v):
    if X in sigma:
        if sigma[X] == v:
            yield sigma
    else:
        s2 = dict(sigma)
        s2[X] = v
        yield s2


def _match(sig, p, t, sigma):
    """Matching of the normalized pattern p against the normalized term t; the
    variables of t are treated as constants."""
    k = p[0]
    if k == 'var':
        yield from _bind(sigma, p[1], t)
        return
    if k in ('const', 'unit'):
        if p == t:
            yield sigma
        return
    if k == 'pair':
        if t[0] == 'pair':
            for s1 in _match(sig, p[1], t[1], sigma):
                yield from _match(sig, p[2], t[2], s1)
        return
    if k == 'app':
        if t[0] == 'app' and t[1] == p[1]:
            yield from _match(sig, p[2], t[2], sigma)
        return
    if k == 'Capp':
        if t[0] == 'Capp' and t[1] == p[1]:
            (a, b), (c, d) = p[2], t[2]
            for s1 in _match(sig, a, c, sigma):
                yield from _match(sig, b, d, s1)
            for s1 in _match(sig, a, d, sigma):
                yield from _match(sig, b, c, s1)
        return
    # 'Aapp'
    f = p[1]
    if not (t[0] == 'Aapp' and t[1] == f):
        return
    if f in sig.C:
        yield from _match_ms(sig, f, list(p[2]), list(t[2]), sigma)
    else:
        yield from _match_seq(sig, f, list(p[2]), list(t[2]), sigma)


def _seg_value(sig, f, seg):
    if len(seg) == 1:
        return seg[0]
    args = list(seg)
    if f in sig.C:
        args.sort(key=repr)
    return ('Aapp', f, tuple(args))


def _match_seq(sig, f, ps, ts, sigma):
    if not ps:
        if not ts:
            yield sigma
        return
    p0 = ps[0]
    if p0[0] == 'var':
        for k in range(1, len(ts) - len(ps) + 2):
            for s1 in _bind(sigma, p0[1], _seg_value(sig, f, ts[:k])):
                yield from _match_seq(sig, f, ps[1:], ts[k:], s1)
    elif ts:
        for s1 in _match(sig, p0, ts[0], sigma):
            yield from _match_seq(sig, f, ps[1:], ts[1:], s1)


def _match_ms(sig, f, ps, ts, sigma):
    if not ps:
        if not ts:
            yield sigma
        return
    ps = sorted(ps, key=lambda p: p[0] == 'var')   # non-variables first
    p0 = ps[0]
    if p0[0] != 'var':
        for i in range(len(ts)):
            for s1 in _match(sig, p0, ts[i], sigma):
                yield from _match_ms(sig, f, ps[1:], ts[:i] + ts[i + 1:], s1)
        return
    n = len(ts)
    rest_needed = len(ps) - 1
    for mask in range(1, 2 ** n):
        chosen = [ts[i] for i in range(n) if mask >> i & 1]
        if n - len(chosen) < rest_needed:
            continue
        left = [ts[i] for i in range(n) if not mask >> i & 1]
        for s1 in _bind(sigma, p0[1], _seg_value(sig, f, chosen)):
            yield from _match_ms(sig, f, ps[1:], left, s1)


def more_general(sig, g, G):
    """g <= G modulo A, C, AC: some substitution rho gives g rho =AC= G."""
    return next(_match(sig, sig.norm(g), sig.norm(G), {}), None) is not None


def minimal_set(sig, gens):
    """Remove the generalizations strictly more general than another one, and the
    duplicates up to renaming modulo AC."""
    keep = []
    for i, g in enumerate(gens):
        dominated = False
        for j, h in enumerate(gens):
            if i == j:
                continue
            if more_general(sig, g, h):
                if not more_general(sig, h, g) or j < i:   # strictly below, or equivalent and earlier
                    dominated = True
                    break
        if not dominated:
            keep.append(g)
    return keep
