#!/usr/bin/env python3
"""
Run the examples of the C viewer (../extension_adt_to_Csymbols20261208/
report_completeness/antiunify_trace.py, engine of antiunif_C) and the same
problems with antiunifyAC (antiunify_ac_trace.py), and compare:
  1. the final configurations one by one: the C engine names the crossed branch
     of DecFC (2) and the direct one (1), antiunifyAC the other way round, so
     the names are mapped by swapping 1 <-> 2; the generalizations must be
     equal up to renaming of variables (syntactically, not only modulo C);
  2. the solved parts (rho_L, rho_R) up to the same renaming;
  3. the minimal complete sets, up to equivalence modulo C.
The reference folder is only read (no bytecode is written there).
"""
import os
import sys

sys.dont_write_bytecode = True
REF = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                   'extension_adt_to_Csymbols20261208', 'report_completeness')
sys.path.insert(0, REF)
import antiunify_trace as old                       # noqa: E402
sys.path.pop(0)
import antiunify_ac_trace as new                     # noqa: E402
from antiunify_ac import subs, var                   # noqa: E402


def canon(t, ren):
    """Rename variables in order of first occurrence (ren is shared)."""
    k = t[0]
    if k == 'var':
        ren.setdefault(t[1], 'V%d' % len(ren))
        return ('var', ren[t[1]])
    if k == 'pair':
        return ('pair', canon(t[1], ren), canon(t[2], ren))
    if k == 'app':
        return ('app', t[1], canon(t[2], ren))
    return t


def swap12(name):
    return name.replace('(1)', '(x)').replace('(2)', '(1)').replace('(x)', '(2)')


def old_finals(R):
    """name -> (generalization, solved AUTs [(label, lhs, rhs)])."""
    out = {}
    cs = R['finals']
    for c in cs:
        nm = '' if R['syntactic'] else c.name[1:]
        out[swap12(nm)] = (c.image(R['X']), list(c.S))
    return out


def new_finals(R):
    return {R['names'][id(c)]: (subs(c.substitution, var('X')),
                                [(x.label, x.lhs, x.rhs) for x in c.solved])
            for c in R['finals']}


def same(g1, S1, g2, S2):
    r1, r2 = {}, {}
    if canon(g1, r1) != canon(g2, r2):
        return False
    d1 = {r1[l]: (s, t) for l, s, t in S1 if l in r1}
    d2 = {r2[l]: (s, t) for l, s, t in S2 if l in r2}
    return d1 == d2 and len(S1) == len(S2)


def equiv_sets(sig, A, B):
    eq = lambda g, h: new.matcher(sig, g, h) is not None and new.matcher(sig, h, g) is not None
    return all(any(eq(g, h) for h in B) for g in A) and all(any(eq(g, h) for h in A) for g in B)


def main():
    ok_all = True
    for ex in new.EXAMPLES:
        if 'c_ref' not in ex:
            continue
        comm, syn = ex['c_ref']
        s, t = ex['problem']
        Ro = old.run('X', s, t, comm=comm, syntactic=syn)
        Rn = new.run(s, t, sig=ex['sig'])
        fo, fn = old_finals(Ro), new_finals(Rn)
        names_ok = sorted(fo) == sorted(fn)
        per = names_ok and all(same(*fo[k], *fn[k]) for k in fo)
        ro, rn = old.results(Ro), new.results(Rn)
        mo = [r['r'] for r in ro if r['red'] is None]
        mn = [r['r'] for r in rn if r['red'] is None]
        mins = len(mo) == len(mn) and equiv_sets(ex['sig'], mo, mn)
        ok = names_ok and per and mins
        ok_all &= ok
        print(f'{ex["id"]:15} finals {len(fo):2} vs {len(fn):2}   per configuration: '
              f'{"same" if per else "DIFFERENT"}   minimal sets: {len(mo)} vs {len(mn)} '
              f'{"equivalent" if mins else "DIFFERENT"}   {"OK" if ok else "FAIL"}')
        for g in mn:
            print('                  minimal:', new.txt(g))
    print('ALL SAME' if ok_all else 'DIFFERENCES FOUND')
    return 0 if ok_all else 1


if __name__ == '__main__':
    sys.exit(main())
