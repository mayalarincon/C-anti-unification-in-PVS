#!/usr/bin/env python3
r"""
Step-by-step traces of antiunifyAC (theory antiunif_AC_algorithm) on running
examples with free, C, A and AC symbols, rendered as an interactive HTML viewer
(KaTeX), in the style of report_completeness/traces.html of the C development.

The engine is the executable model antiunify_ac.py (same rule order, same
choices, same fresh labels Y1, Y2, ...).  Each step of the main loop is one
event: a rule applied to the first AUT of the first configuration of L, or the
move of a configuration without unsolved AUTs from L to F.

  python3 antiunify_ac_trace.py                     text trace of all examples
  python3 antiunify_ac_trace.py -e A-crossed        one example (see --list)
  python3 antiunify_ac_trace.py --html F.html       interactive viewer

Symbols:  fa  is A (not C)  -> DecFA,  all pairs of splittings
          fc  is C (not A)  -> DecFC,  crossed and direct
          fac is A and C    -> DecFAC, all pairs of bipartitions
          g, h free         -> DecF
Terms with an A or AC symbol at the root are displayed flattened, f(a,b,c);
internally they are right-associated binary terms, build(f)([a,b,c]).
"""

import argparse
import json
import sys

from antiunify_ac import (AntiUnifier, Conf, AUT, Signature, splits, bipartitions,
                          prod, subs, var, const, binapp, app, pair, lsize, size,
                          _match)

SIG = Signature(A={'fa', 'fac'}, C={'fc', 'fac'})


def F(f, *args):
    """f(a1,...,an): binary symbols right-associated, unary ones plain."""
    if len(args) == 1:
        return app(f, args[0])
    if len(args) == 2:
        return binapp(f, args[0], args[1])
    assert f in SIG.A, 'more than two arguments only for A and AC symbols'
    return binapp(f, args[0], F(f, *args[1:]))


a, b, c, d, e = (const(x) for x in 'abcde')


# ----------------------------------------------------------------- engine ---
def rule_name(au, aut):
    return au.rule(aut)


def run(s, t, sig=SIG):
    """Run antiunifyAC on X: s =? t and record the events.  Every configuration
    gets a name: the root is C, the children of a branching rule get the
    suffixes (1), (2), ... in the order of the list step(plc)."""
    au = AntiUnifier(sig, check=True)
    c0 = Conf((AUT('X', s, t),), (), ())
    names = {id(c0): ''}
    L, Fin = [c0], []
    events = [dict(n=0, rule='init', conf=None, active=None, new=[], solved=None,
                   rep=None, children=[], L=list(L), F=[])]
    while L:
        c = L[0]
        nm = names[id(c)]
        if not c.unsolved:
            L.pop(0)
            Fin.insert(0, c)
            ev = dict(rule='Final', conf=nm, active=None, new=[], solved=None,
                      rep=None, children=[])
        else:
            aut = c.unsolved[0]
            rule = au.rule(aut)
            choices = None
            if rule in ('DecFA', 'DecFAC'):
                f = aut.lhs[1]
                ch = splits if rule == 'DecFA' else bipartitions
                choices = prod(ch(sig.flat(f, aut.lhs)), ch(sig.flat(f, aut.rhs)))
            elif rule == 'DecFC':
                choices = ['crossed', 'direct']
            new = au.step(([c] + L[1:], Fin))
            if choices is not None:
                assert len(choices) == len(new)
            labels_before = {x.label for x in c.unsolved + c.solved}
            children = []
            for i, n in enumerate(new):
                names[id(n)] = nm if len(new) == 1 else f'{nm}({i + 1})'
                fresh = [x.label for x in n.unsolved if x.label not in labels_before]
                children.append(dict(conf=n, name=names[id(n)], fresh=fresh,
                                     choice=None if choices is None else choices[i],
                                     bind=n.substitution[0] if len(n.substitution) >
                                     len(c.substitution) else None))
            solved = rep = None
            if rule == 'Solve':
                n = new[0]
                if len(n.solved) > len(c.solved):
                    rule, solved = 'SolNR', aut.label
                else:
                    rule, rep = 'SolR', n.substitution[0][1][1]
            L[0:1] = new
            ev = dict(rule=rule, conf=nm, active=aut, solved=solved, rep=rep,
                      new=sorted({y for ch_ in children for y in ch_['fresh']}),
                      children=children)
        ev.update(n=len(events), L=list(L), F=list(Fin))
        events.append(ev)
    return dict(s=s, t=t, sig=sig, events=events, finals=Fin, names=names)


# ---------------------------------------------- generalization order -------
def denorm(sig, n):
    """Back from the normal form of antiunify_ac.Signature.norm to a term."""
    k = n[0]
    if k == 'Aapp':
        return sig.build(n[1], [denorm(sig, x) for x in n[2]])
    if k == 'Capp':
        return binapp(n[1], denorm(sig, n[2][0]), denorm(sig, n[2][1]))
    if k == 'app':
        return app(n[1], denorm(sig, n[2]))
    if k == 'pair':
        return pair(denorm(sig, n[1]), denorm(sig, n[2]))
    return n


def matcher(sig, g, G):
    """sigma with g sigma =AC= G, or None."""
    m = next(_match(sig, sig.norm(g), sig.norm(G), {}), None)
    return None if m is None else {x: denorm(sig, v) for x, v in m.items()}


def results(R):
    sig, out = R['sig'], []
    for cf in reversed(R['finals']):          # in the order of creation
        r = subs(cf.substitution, var('X'))
        rl = tuple((x.label, x.lhs) for x in cf.solved)
        rr = tuple((x.label, x.rhs) for x in cf.solved)
        checks = []
        for rho, goal in ((rl, R['s']), (rr, R['t'])):
            inst = subs(rho, r)
            rel = '=' if inst == goal else ('=_AC' if sig.eq_AC(inst, goal) else '!=')
            assert rel != '!=', 'unsound result'
            checks.append((inst, rel, goal))
        out.append(dict(conf=cf, name=R['names'][id(cf)], r=r, rl=rl, rr=rr,
                        checks=checks, red=None))
    n = len(out)
    geq = [[matcher(sig, out[i]['r'], out[j]['r']) if i != j else {}
            for j in range(n)] for i in range(n)]
    strict = lambda i, j: geq[i][j] is not None and geq[j][i] is None
    minimal = []
    for i in range(n):
        if any(strict(i, j) for j in range(n)):
            continue
        if any(geq[i][j] is not None for j in minimal):
            continue
        minimal.append(i)
    for i in range(n):
        if i not in minimal:
            j = next((j for j in minimal if geq[i][j] is not None and strict(i, j)), None)
            if j is None:
                j = next(j for j in minimal if geq[i][j] is not None)
            out[i]['red'] = dict(by=j, sigma=geq[i][j], strict=strict(i, j))
    return out


# ------------------------------------------------------------- display -----
SYM = {'fa': r'f_{\mathsf{A}}', 'fc': r'f_{\mathsf{C}}', 'fac': r'f_{\mathsf{AC}}'}
SYM_TXT = {'fa': 'fA', 'fc': 'fC', 'fac': 'fAC'}


def tsym(f):
    if f in SYM:
        return SYM[f]
    if f == '*':
        return r'\ast'
    return rf'\mathit{{{f}}}' if len(f) > 1 and f.isalpha() else f


def tvar(x):
    if x[1:].isdigit():
        return f'{x[0]}_{{{x[1:]}}}'
    return x


def tex(t, sig=SIG):
    k = t[0]
    if k == 'const':
        return tsym(t[1])
    if k == 'var':
        return tvar(t[1])
    if k == 'unit':
        return r'\langle\rangle'
    if k == 'pair':
        return f'({tex(t[1])},{tex(t[2])})'
    f, arg = t[1], t[2]
    if f in sig.A and arg[0] == 'pair':
        return f'{tsym(f)}(' + ','.join(tex(u) for u in sig.flat(f, t)) + ')'
    if arg[0] == 'pair':
        return f'{tsym(f)}({tex(arg[1])},{tex(arg[2])})'
    return f'{tsym(f)}({tex(arg)})'


def txt(t, sig=SIG):
    k = t[0]
    if k in ('const', 'var'):
        return t[1]
    if k == 'unit':
        return '<>'
    if k == 'pair':
        return f'<{txt(t[1])}, {txt(t[2])}>'
    f, arg = t[1], t[2]
    g = SYM_TXT.get(f, f)
    if f in sig.A and arg[0] == 'pair':
        return f'{g}(' + ', '.join(txt(u) for u in sig.flat(f, t)) + ')'
    if arg[0] == 'pair':
        return f'{g}({txt(arg[1])}, {txt(arg[2])})'
    return f'{g}({txt(arg)})'


def taut(x, color=None):
    out = rf'\aut{{{tex(x.lhs)}}}{{{tvar(x.label)}}}{{{tex(x.rhs)}}}'
    return rf'\textcolor{{{color}}}{{{out}}}' if color else out


def tlst(l, colors):
    if not l:
        return r'\emptyset'
    return r'\{' + r',\ '.join(taut(x, colors.get(x.label)) for x in l) + r'\}'


def tconf(cf, colors=None):
    colors = colors or {}
    return (rf'\langle {tlst(cf.unsolved, colors)}\mid {tlst(cf.solved, colors)}'
            rf'\mid X\sigma={tex(subs(cf.substitution, var("X")))}\rangle')


def tsub(bs):
    if not bs:
        return r'\{\}'
    return r'\{' + r',\ '.join(f'{tvar(x)}\\mapsto {tex(v)}' for x, v in bs) + r'\}'


def tname(nm, final=False):
    return r'\mathcal{C}' + (f'^{{{nm}}}' if nm else '') + ('_f' if final else '')


def tseq(ts):
    return ','.join(tex(u) for u in ts)


def tchoice(rule, ch):
    """The pair of choices of a branch of DecFA / DecFAC / DecFC."""
    if rule == 'DecFC':
        return r'\text{' + ch + '}'
    (l1, l2), (r1, r2) = ch
    if rule == 'DecFA':
        return (rf'({tseq(l1)}\,\mid\,{tseq(l2)})\ \text{{vs}}\ '
                rf'({tseq(r1)}\,\mid\,{tseq(r2)})')
    return (rf'\{{{tseq(l1)}\}}\uplus\{{{tseq(l2)}\}}\ \text{{vs}}\ '
            rf'\{{{tseq(r1)}\}}\uplus\{{{tseq(r2)}\}}')


def measure(ev):
    return [lsize(cf.unsolved) for cf in ev['L']]


def tmeasure(ev):
    return r'\ms{' + ','.join(map(str, measure(ev))) + '}'


RULE_TXT = {'DecFA': 'pairs of splittings', 'DecFAC': 'pairs of bipartitions',
            'DecFC': 'crossed and direct'}


def detail(ev, tex_=True):
    r = ev['rule']
    if r == 'init':
        return 'initial state'
    if r == 'Final':
        return (rf'{tname(ev["conf"])}\text{{ has no unsolved AUT: it moves to }}F'
                if tex_ else f'C{ev["conf"]} moves to F')
    ch = ev['children']
    if r in ('DecFA', 'DecFAC', 'DecFC'):
        k = len(ch)
        if tex_:
            return (rf'{tvar(ev["active"].label)}\text{{: {k} configurations, one per '
                    rf'{"pair of splittings" if r == "DecFA" else "pair of bipartitions" if r == "DecFAC" else "argument pairing (crossed first)"}}}')
        return f'{ev["active"].label}: {k} configurations ({RULE_TXT[r]})'
    if r == 'SolNR':
        return (taut(ev['active']) + r'\text{ moves to the solved part}' if tex_
                else f'{ev["active"].label} moves to the solved part')
    x, v = ch[0]['bind']
    if tex_:
        out = f'{tvar(x)}\\mapsto {tex(v)}'
        if r == 'SolR':
            out += rf'\quad\text{{(repeated modulo AC as }}{tvar(ev["rep"])}\text{{)}}'
        return out
    return f'{x} -> {txt(v)}' + (f'  (repeated as {ev["rep"]})' if r == 'SolR' else '')


NEXT, NEW, SOLVED = '#c2410c', '#1d4ed8', '#047857'


def tex_red(rs, r):
    red = r['red']
    if red is None:
        return None
    other = rs[red['by']]
    how = 'strictly more general' if red['strict'] else 'equivalent modulo AC'
    sig = r'\tau=' + tsub(sorted(red['sigma'].items()))
    return (f'{how}|(X\\sigma)\\tau=_{{AC}}{tex(other["r"])}\\ '
            rf'\text{{(the result of }}{tname(other["name"], True)}\text{{) with }}{sig}')


def tree(R, rs):
    """Derivation tree: for every configuration, its rules up to the branching
    (or the move to F), its children with their choices, and its result."""
    nodes = {}
    for ev in R['events'][1:]:
        nm = ev['conf']
        nd = nodes.setdefault(nm, dict(name=nm, rules=[], first=ev['n'], kids=[],
                                       choice=None, result=None))
        nd['rules'].append(ev['rule'])
        if len(ev['children']) > 1:
            for ch in ev['children']:
                kid = nodes.setdefault(ch['name'], dict(name=ch['name'], rules=[],
                                                        first=ev['n'] + 1, kids=[],
                                                        choice=None, result=None))
                kid['choice'] = tchoice(ev['rule'], ch['choice'])
                kid['born'] = ev['n']
                nd['kids'].append(ch['name'])
    for i, r in enumerate(rs):
        nodes[r['name']]['result'] = dict(r=tex(r['r']), minimal=r['red'] is None)
    for nd in nodes.values():
        rl = []
        for x in nd['rules']:
            if rl and rl[-1][0] == x:
                rl[-1][1] += 1
            else:
                rl.append([x, 1])
        nd['rules'] = rl
        nd['tname'] = tname(nd['name'])
    return nodes


def html_data(ex, R):
    evs, data = R['events'], []
    for ev in evs:
        colors = {x: NEW for x in ev['new']}
        if ev['solved']:
            colors[ev['solved']] = SOLVED
        born = {id(ch['conf']): ch for ch in ev['children']}
        confs = []
        for j, cf in enumerate(ev['L']):
            col = dict(colors)
            if j == 0 and cf.unsolved:
                col[cf.unsolved[0].label] = NEXT
            ch = born.get(id(cf))
            confs.append(dict(name=tname(R['names'][id(cf)]), tex=tconf(cf, col),
                              size=lsize(cf.unsolved),
                              choice=tchoice(ev['rule'], ch['choice'])
                              if ch and ch['choice'] is not None else None,
                              new=ch is not None and len(ev['children']) > 1))
        finals = [dict(name=tname(R['names'][id(cf)], True), tex=tconf(cf))
                  for cf in ev['F']]
        data.append(dict(n=ev['n'], rule=ev['rule'],
                         conf=tname(ev['conf']) if ev['conf'] is not None else '',
                         detail=detail(ev), L=confs, F=finals, measure=tmeasure(ev)))
    rs, res = results(R), []
    for r in rs:
        (il, rel1, gl), (ir, rel2, gr) = r['checks']
        rel = lambda x: '=' if x == '=' else '=_{AC}'
        res.append(dict(name=tname(r['name'], True), r=tex(r['r']),
                        rl=tsub(r['rl']), rr=tsub(r['rr']),
                        cl=f'{tex(il)}{rel(rel1)}{tex(gl)}',
                        cr=f'{tex(ir)}{rel(rel2)}{tex(gr)}',
                        red=tex_red(rs, r), minimal=r['red'] is None))
    nodes = tree(R, rs)
    return dict(id=ex['id'], title=ex['title'], note=ex.get('note', ''),
                problem=taut(AUT('X', R['s'], R['t'])),
                classes=ex['classes'], events=data, results=res, tree=nodes)


# --------------------------------------------------------------- text ------
def print_text(ex, R):
    print('=' * 78)
    print(ex['title'])
    print(f'  X: {txt(R["s"])}  =?  {txt(R["t"])}')
    print('=' * 78)
    for ev in R['events']:
        if ev['rule'] == 'init':
            continue
        print(f'{ev["n"]:4}. [C{ev["conf"]}] {ev["rule"]:7} {detail(ev, False)}   '
              f'sizes_ms = {measure(ev)}')
        if len(ev['children']) > 1:
            for ch in ev['children']:
                print(f'        C{ch["name"]}: {ch["choice"]}')
    rs = results(R)
    for r in rs:
        tag = 'MINIMAL' if r['red'] is None else 'redundant'
        print(f'  C{r["name"]}_f: {txt(r["r"])}   [{tag}]')
    print(f'*** {len(rs)} generalizations, '
          f'{sum(r["red"] is None for r in rs)} in the minimal complete set\n')


# ---------------------------------------------------------------- HTML -----
HTML = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<title>Anti-unification modulo A, C and AC: traces</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="claude:search" content="Interactive step-by-step traces of an anti-unification algorithm for terms with free, commutative, associative and associative-commutative function symbols. Pick an example, step through rule applications, and inspect the list of configurations, a clickable derivation tree, and the computed generalizations marked least general or redundant. Examples include constructed ones, those of an earlier commutative viewer, and worked examples from the literature on A, C and AC generalization. Formulas are typeset with KaTeX.">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<style>
 :root{--ink:#1f2328;--mute:#656d76;--line:#d0d7de;--bg:#f6f8fa;--acc:#c2410c;--new:#1d4ed8;--sol:#047857}
 *{box-sizing:border-box} body{margin:0;font:15px/1.45 system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--ink);background:#fff}
 header{position:sticky;top:0;z-index:5;background:#fff;border-bottom:1px solid var(--line);padding:10px 20px}
 .row{display:flex;gap:12px;align-items:center;flex-wrap:wrap}
 h1{font-size:17px;margin:0 12px 0 0} select,button{font:inherit;padding:4px 10px;border:1px solid var(--line);border-radius:6px;background:#fff;cursor:pointer}
 button:hover{background:var(--bg)} button.on{background:var(--ink);color:#fff}
 input[type=range]{flex:1;min-width:160px}
 #counter{font-variant-numeric:tabular-nums;color:var(--mute);min-width:90px}
 main{padding:16px 20px;max-width:1400px;margin:auto}
 .problem{margin:4px 0 2px;overflow-x:auto} .note{color:var(--mute);font-size:13px;max-width:1000px}
 .classes{font-size:13px;margin:4px 0} .classes>span{margin-right:18px}
 .rulecard{display:flex;gap:14px;align-items:center;background:var(--bg);border:1px solid var(--line);border-radius:8px;padding:10px 14px;margin:14px 0;flex-wrap:wrap}
 .badge{font-family:ui-sans-serif,system-ui;font-weight:600;background:var(--ink);color:#fff;border-radius:5px;padding:2px 9px;white-space:nowrap}
 .badge.init{background:var(--mute)} .badge.Final{background:var(--sol)}
 .badge.DecFC{background:#7c3aed} .badge.DecFA{background:#b45309} .badge.DecFAC{background:#be123c}
 .badge.SolR{background:#0e7490} .badge.SolNR{background:#047857}
 .badge.sm{font-size:11px;padding:0 6px;margin-right:3px}
 .measure{margin-left:auto;color:var(--mute);overflow-x:auto;max-width:45%}
 h2{font-size:14px;text-transform:uppercase;letter-spacing:.04em;color:var(--mute);margin:18px 0 6px}
 .conf{border:1px solid var(--line);border-radius:8px;padding:8px 12px;margin:6px 0;overflow-x:auto}
 .conf .top{display:flex;gap:12px;align-items:center}
 .conf.active{border-color:var(--acc);box-shadow:0 0 0 1px var(--acc) inset}
 .conf.born{border-left:4px solid var(--new)}
 .conf .nm{min-width:80px;color:var(--mute)} .conf .sz{margin-left:auto;color:var(--mute);font-size:12px;white-space:nowrap}
 .conf .ch{font-size:13px;color:var(--new);margin:2px 0 0 92px}
 .legend{font-size:13px;color:var(--mute);display:flex;gap:16px;flex-wrap:wrap}
 .legend span b{display:inline-block;width:10px;height:10px;border-radius:2px;margin-right:5px;vertical-align:-1px}
 .empty{color:var(--mute);font-style:italic;padding:4px 0}
 .results{border:1px solid var(--sol);border-radius:8px;padding:8px 14px;margin:10px 0;background:#f0fdf4}
 .results div{margin:4px 0;overflow-x:auto}
 .results.redundant{border-color:var(--line);background:var(--bg);opacity:.85}
 .tag{font:600 12px ui-sans-serif,system-ui;border-radius:4px;padding:1px 7px;margin-right:8px;color:#fff;background:var(--sol)}
 .results.redundant .tag{background:var(--mute)} .summary{color:var(--mute);font-size:13px;margin:4px 0}
 .tree ul{list-style:none;margin:0;padding-left:22px;border-left:1px dashed var(--line)}
 .tree>ul{border-left:none;padding-left:0}
 .tree li{margin:3px 0}
 .node{display:inline-flex;gap:8px;align-items:center;flex-wrap:wrap;padding:2px 8px;border-radius:6px;cursor:pointer}
 .node:hover{background:var(--bg)} .node.cur{background:#fff4ed;outline:1px solid var(--acc)}
 .node.future{opacity:.35} .node .chc{color:var(--new);font-size:13px}
 .node .res{font-size:13px;border-radius:4px;padding:0 6px;background:var(--bg)}
 .node .res.min{background:#dcfce7}
 .tabs{display:flex;gap:6px;margin-top:20px;border-top:1px solid var(--line);padding-top:10px}
 .hint{font-size:13px;color:var(--mute)}
</style></head><body>
<header><div class="row">
 <h1>antiunifyAC traces</h1>
 <select id="ex"></select>
 <button id="first" title="first (Home)">⏮</button><button id="prev" title="back (←)">◀</button>
 <button id="next" title="next (→)">▶</button><button id="last" title="last (End)">⏭</button>
 <button id="jump" title="jump to the next branching rule (b)">next branching ⤳</button>
 <input type="range" id="slider" min="0" value="0"><span id="counter"></span>
</div></header>
<main>
 <div class="problem" id="problem"></div>
 <div class="classes" id="classes"></div>
 <div class="note" id="note"></div>
 <div class="rulecard"><span class="badge" id="badge"></span><span id="where"></span><span id="detail"></span><span class="measure" id="measure"></span></div>
 <div class="legend"><span><b style="background:var(--acc)"></b>AUT processed next</span><span><b style="background:var(--new)"></b>AUTs created by this step / configurations created by a branching rule, with their choice</span><span><b style="background:var(--sol)"></b>AUT just moved to the solved part</span></div>
 <div class="tabs"><button id="tState" class="on">State (L | F)</button><button id="tTree">Derivation tree</button><button id="tRes">Results</button>
  <span class="hint" id="hint"></span></div>
 <div id="state"></div>
 <div id="treeview" class="tree"></div>
 <div id="results"></div>
</main>
<script>
const DATA = __DATA__;
const MACROS = {"\\aut":"#1 \\triangleq_{#2} #3","\\ms":"\\{\\!\\{#1\\}\\!\\}"};
const $ = id => document.getElementById(id);
function k(s){ const e=document.createElement('span');
  katex.render(s, e, {throwOnError:false, macros:MACROS}); return e; }
function el(tag, cls, ...kids){ const e=document.createElement(tag); if(cls) e.className=cls;
  kids.forEach(x=>e.append(x)); return e; }
let ex=0, step=0, tab='state';
DATA.forEach((d,i)=>{ const o=document.createElement('option'); o.value=i; o.textContent=d.title; $('ex').append(o); });
const RULES={DecF:'DecF',DecP:'DecP',DecFC:'DecFC',DecFA:'DecFA',DecFAC:'DecFAC',Synt:'Synt',SolR:'Solve (repeated)',SolNR:'Solve (new)',Final:'move to F',init:'initial'};
function confBox(c, active){
  const b=el('div','conf'+(active?' active':'')+(c.new?' born':''));
  const top=el('div','top', el('span','nm',k(c.name)), k(c.tex));
  if(c.size!==undefined) top.append(el('span','sz','size '+c.size));
  b.append(top);
  if(c.choice) b.append(el('div','ch', document.createTextNode('choice: '), k(c.choice)));
  return b; }
function renderState(D,e){
  const st=$('state'); st.replaceChildren();
  st.append(el('h2','', `L — configurations to process (${e.L.length})`));
  if(!e.L.length) st.append(el('div','empty','[ ]'));
  e.L.forEach((c,i)=>st.append(confBox(c, i===0)));
  st.append(el('h2','', `F — final configurations (${e.F.length})`));
  if(!e.F.length) st.append(el('div','empty','[ ]'));
  e.F.forEach(c=>st.append(confBox(c,false)));
}
function renderTree(D){
  const T=D.tree, tv=$('treeview'); tv.replaceChildren();
  tv.append(el('h2','','Derivation tree (click a configuration to jump to its first step)'));
  function node(nm){
    const n=T[nm], li=el('li','');
    const curConf = D.events[step].conf;
    const nd=el('span','node'+((n.born!==undefined?n.born:0)>=step && nm!==''?' future':'')+(D.events[step].conf===n.tname?' cur':''));
    nd.append(k(n.tname));
    if(n.choice) nd.append(el('span','chc',k(n.choice)));
    n.rules.forEach(([r,c])=>nd.append(el('span','badge sm '+r, RULES[r]+(c>1?' ×'+c:''))));
    if(n.result) nd.append(el('span','res'+(n.result.minimal?' min':''), k('X\\sigma='+n.result.r)),
                            document.createTextNode(n.result.minimal?' least general':' redundant'));
    nd.onclick=()=>{ step=n.first; tab='state'; render(); };
    li.append(nd);
    if(n.kids.length){ const ul=el('ul',''); n.kids.forEach(x=>ul.append(node(x))); li.append(ul); }
    return li; }
  const ul=el('ul',''); ul.append(node('')); tv.append(ul);
}
function renderResults(D){
  const rs=$('results'); rs.replaceChildren();
  const nm=D.results.filter(r=>r.minimal).length;
  rs.append(el('h2','','Results'));
  rs.append(el('div','summary',
    `${D.results.length} final configurations; ${nm} generalization(s) in the minimal complete set (green); `+
    `${D.results.length-nm} redundant (grey: strictly more general than, or equivalent modulo AC to, a computed one).`));
  D.results.forEach(r=>{ const b=el('div','results'+(r.red?' redundant':''));
    const head=el('div','');
    head.append(el('span','tag', r.minimal?'least general':'redundant'));
    head.append(k(r.name+':\\ X\\sigma='+r.r)); b.append(head);
    b.append(el('div','', k('\\rho_L='+r.rl+',\\quad\\rho_R='+r.rr)));
    b.append(el('div','', k('X\\sigma\\rho_L='+r.cl)));
    b.append(el('div','', k('X\\sigma\\rho_R='+r.cr)));
    if(r.red){ const [how,w]=r.red.split('|');
      b.append(el('div','', document.createTextNode('Redundant ('+how+'): '), k(w))); }
    rs.append(b); });
}
function render(){
  const D=DATA[ex], E=D.events, e=E[step], N=E.length-1; $('ex').value=ex;
  $('slider').max=N; $('slider').value=step; $('counter').textContent=`step ${step} / ${N}`;
  $('problem').replaceChildren(k('P=\\{'+D.problem+'\\}'));
  $('classes').replaceChildren(...D.classes.map(([s,c])=>el('span','',k(s),document.createTextNode(': '+c))));
  $('note').textContent=D.note;
  $('badge').textContent=RULES[e.rule]; $('badge').className='badge '+e.rule;
  $('where').replaceChildren(e.conf? k('\\text{on }'+e.conf) : '');
  $('detail').replaceChildren(e.rule==='init'? 'initial state' : k(e.detail));
  $('measure').replaceChildren(k('\\text{sizes\\_ms}='+e.measure));
  ['tState','tTree','tRes'].forEach(t=>$(t).className='');
  $('state').style.display=tab==='state'?'':'none';
  $('treeview').style.display=tab==='tree'?'':'none';
  $('results').style.display=tab==='res'?'':'none';
  $({state:'tState',tree:'tTree',res:'tRes'}[tab]).className='on';
  $('hint').textContent= tab==='res'? '' : (step===N? 'end of the run: see Results' : '');
  if(tab==='state') renderState(D,e); else if(tab==='tree') renderTree(D); else renderResults(D);
}
function go(s){ step=Math.max(0,Math.min(DATA[ex].events.length-1,s)); render(); }
function nextBranch(){ const E=DATA[ex].events;
  for(let i=step+1;i<E.length;i++) if(['DecFA','DecFAC','DecFC'].includes(E[i].rule)) return go(i);
  go(1e9); }
$('ex').onchange=()=>{ ex=+$('ex').value; step=0; render(); };
$('first').onclick=()=>go(0); $('last').onclick=()=>go(1e9);
$('prev').onclick=()=>go(step-1); $('next').onclick=()=>go(step+1); $('jump').onclick=nextBranch;
$('slider').oninput=()=>go(+$('slider').value);
$('tState').onclick=()=>{tab='state';render();}; $('tTree').onclick=()=>{tab='tree';render();};
$('tRes').onclick=()=>{tab='res';render();};
document.addEventListener('keydown',ev=>{ if(ev.target.tagName==='SELECT') return;
  if(ev.key==='ArrowRight') go(step+1); else if(ev.key==='ArrowLeft') go(step-1);
  else if(ev.key==='Home') go(0); else if(ev.key==='End') go(1e9);
  else if(ev.key==='b') nextBranch(); });
{ const h=new URLSearchParams(location.hash.slice(1));      // e.g. #ex=A-4x4&step=12&tab=tree
  const i=DATA.findIndex(d=>d.id===h.get('ex')); if(i>=0) ex=i;
  if(h.get('step')) step=Math.min(+h.get('step'), DATA[ex].events.length-1);
  if(['state','tree','res'].includes(h.get('tab'))) tab=h.get('tab'); }
render();
</script></body></html>
"""


def write_html(path, runs):
    data = [html_data(ex, R) for ex, R in runs]
    with open(path, 'w') as fh:
        fh.write(HTML.replace('__DATA__', json.dumps(data)))
    print(f'wrote {path}')


# ------------------------------------------------------------- examples ----
A_ = (r'f_{\mathsf{A}}', 'associative (rule DecFA)')
C_ = (r'f_{\mathsf{C}}', 'commutative (rule DecFC)')
AC_ = (r'f_{\mathsf{AC}}', 'associative and commutative (rule DecFAC)')
G_ = ('g', 'free binary (rule DecF)')
H_ = ('h', 'free unary (rule DecF)')
F2_ = ('f', 'free binary (rule DecF)')
FC_ = ('f', 'commutative (rule DecFC)')
G1_ = ('g', 'free unary (rule DecF)')
RUNNING = (pair(F('f', F('g', a), b), pair(F('g', a), d)),
           pair(F('f', b, F('g', c)), pair(b, d)))

EXAMPLES = [
    dict(id='A-3x3', title='A: fA(a,b,c) vs fA(a,d,c), three arguments on each side',
         problem=(F('fa', a, b, c), F('fa', a, d, c)), classes=[A_],
         note='Two splittings per side give 2 x 2 = 4 configurations. The aligned pairs '
              '(a | b,c vs a | d,c) and (a,b | c vs a,d | c) both decompose to a, b vs d, c and '
              'give fA(a,Y,c) twice; the crossed pairs give fA(Y1,Y2), strictly more general.'),
    dict(id='A-crossed', title='A: fA(a,b,c) vs fA(a,c), different lengths: crossed cut needed',
         problem=(F('fa', a, b, c), F('fa', a, c)), classes=[A_],
         note='Two minimal generalizations, fA(a,Y) and fA(Y,c); fA(Y,c) comes from the cut '
              'after two arguments on the left and after one on the right.'),
    dict(id='A-4x4', title='A: fA(a,b,c,c) vs fA(a,a,b,c): crossed cuts for equal lengths',
         problem=(F('fa', a, b, c, c), F('fa', a, a, b, c)), classes=[A_],
         note='19 final configurations. The two incomparable minimal generalizations are '
              'fA(a,Y,Z,c) (aligned cuts) and fA(Y,b,Z) with Y -> a / fA(a,a), Z -> fA(c,c) / c, '
              'which needs the cut after 1 argument on the left and after 2 on the right '
              '(configuration C(6)(2)). fA(a,Y,Z,c) is computed twice, in C(1)(1) and C(9)(4).'),
    dict(id='fC-swap', title='C: fC(a,b) vs fC(b,a)',
         problem=(F('fc', a, b), F('fc', b, a)), classes=[C_],
         note='DecFC: the crossed configuration (first in L) gives fC(a,b), the direct one '
              'the redundant fC(Y1,Y2).'),
    dict(id='AC-2x2', title='AC: fAC(a,b) vs fAC(b,a)',
         problem=(F('fac', a, b), F('fac', b, a)), classes=[AC_],
         note='Each side has the bipartitions {a}+{b} and {b}+{a}, so 2 x 2 = 4 configurations; '
              'the two that pair a with a and b with b give fAC(a,b).'),
    dict(id='AC-3x2', title='AC: fAC(a,b,c) vs fAC(c,a)',
         problem=(F('fac', a, b, c), F('fac', c, a)), classes=[AC_],
         note='6 bipartitions on the left times 2 on the right: 12 configurations. '
              'Two incomparable minimal generalizations, fAC(a,Y) and fAC(c,Y): Y absorbs two '
              'arguments on the left (b,c, resp. a,b) and one on the right.'),
    dict(id='mixed', title='Mixed: g(fC(a,b), fA(a,b,c)) vs g(fC(b,c), fA(a,c))',
         problem=(F('g', F('fc', a, b), F('fa', a, b, c)),
                  F('g', F('fc', b, c), F('fa', a, c))),
         classes=[G_, C_, A_],
         note='DecF on g, then DecFC on the first argument (2 branches) and DecFA on the '
              'second (2 branches in each): 4 final configurations, 2 minimal.'),
    dict(id='mixed-AC', title='Mixed: h(fAC(a, fA(b,c))) vs h(fAC(fA(b,d), a))',
         problem=(F('h', F('fac', a, F('fa', b, c))), F('h', F('fac', F('fa', b, d), a))),
         classes=[H_, AC_, A_],
         note='An A-term inside an AC-term: DecFAC pairs a with a and fA(b,c) with fA(b,d) in '
              'one of its branches, where DecFA then yields fA(b,Y).'),
    # ---- the examples of the C viewer (report_completeness/traces.html of
    #      ../extension_adt_to_Csymbols20261208), run with antiunifyAC; c_ref
    #      gives the commutative symbols for the comparison with the C engine
    #      (compare_C_examples.py)
    dict(id='C-running-syn', title='[C viewer] Running example, syntactic (JSC paper, Sect. 2)',
         problem=RUNNING, sig=Signature(), c_ref=((), True), classes=[F2_, G1_],
         note='No A or C symbols: only DecF, DecP, Synt and Solve apply, and there is a single '
              'configuration, as in the syntactic algorithm antiunify.'),
    dict(id='C-running-C', title='[C viewer] Running example modulo C (Sect. 4, Appendix A)',
         problem=RUNNING, sig=Signature(C={'f'}), c_ref=(('f',), False),
         classes=[FC_, G1_],
         note='f commutative. Labels are the fresh Y1, Y2, ... of antiunifyAC (the C viewer '
              'renamed them as in the paper). Here the crossed branch of DecFC is (1) and the '
              'direct one (2); the C viewer named them (2) and (1).'),
    dict(id='C-swap', title='[C viewer] f(a,b) versus f(b,a) modulo C (Sect. 4)',
         problem=(F('f', a, b), F('f', b, a)), sig=Signature(C={'f'}), c_ref=(('f',), False),
         classes=[FC_], note='Two generalizers: f(a,b) (crossed) and f(Y1,Y2) (direct).'),
    dict(id='C-solR', title='[C viewer] Solve with a repeated AUT modulo C (Sect. 4)',
         problem=(pair(F('f', a, b), F('f', b, a)), pair(c, c)), sig=Signature(C={'f'}),
         c_ref=(('f',), False), classes=[FC_],
         note='The solved AUTs f(a,b) vs c and f(b,a) vs c are merged by Solve (repeated '
              'modulo C).'),
    dict(id='C-sibling', title='[C viewer] sibling, one commutative symbol (Alpuente et al., AMAI)',
         problem=(F('sib', const('sam'), const('john')), F('sib', const('tom'), const('sam'))),
         sig=Signature(C={'sib'}), c_ref=(('sib',), False), classes=[(r'\mathit{sib}', 'commutative (rule DecFC)')],
         note='With sibling commutative, the lgg is sib(x, sam); the direct branch gives the '
              'redundant sib(Y1,Y2).'),
    dict(id='C-two', title='[C viewer] Two commutative symbols f and g (constructed)',
         problem=(F('g', F('g', b, c), F('f', c, b)), F('g', F('f', a, c), F('g', a, b))),
         sig=Signature(C={'f', 'g'}), c_ref=(('f', 'g'), False),
         classes=[FC_, ('g', 'commutative (rule DecFC)')],
         note='The outer swap of g lines up g with g and f with f; three incomparable lggs.'),
    dict(id='C-plus-times', title='[C viewer] + and * commutative (signature of Alpuente et al., Ex. 6)',
         problem=(F('*', F('+', b, c), F('+', c, c)), F('*', F('+', c, b), F('+', b, b))),
         sig=Signature(C={'+', '*'}), c_ref=(('+', '*'), False),
         classes=[('+', 'commutative (rule DecFC)'), (r'\ast', 'commutative (rule DecFC)')],
         note='DecFC under DecFC: four branches for each argument.'),
    dict(id='C-injectivity', title='[C viewer] Injectivity fails modulo C (report, Sect. 6, item 5)',
         problem=(pair(F('f', a, c), F('f', a, c)), pair(F('f', b, d), F('f', d, b))),
         sig=Signature(C={'f'}), c_ref=(('f',), False), classes=[FC_],
         note='The final configuration C(2)(2) (direct, direct; C(1)(1) in the C viewer) solves '
              'a vs b, c vs d in the first component and a vs d, c vs b in the second: '
              'v = f(Y3,Y4) and w = f(Y11,Y12) satisfy v rho_L = w rho_L and v rho_R =C w rho_R, '
              'but v and w differ modulo C. Its generalizer is redundant: C(1)(2) gives the '
              'less general one.'),
    # ---- examples from the literature.  ALP14: M. Alpuente, S. Escobar, J. Espert,
    #      J. Meseguer, A modular order-sorted equational generalization algorithm,
    #      Information and Computation 235 (2014) 98-136.  FER22: G. de Souza Ferreira,
    #      Syntactic, Commutative and Associative Anti-Unification, MSc thesis,
    #      Universidade de Brasilia, 2022.  Terms as printed in the sources.
    dict(id='L-ALP-rec', title='[Literature] Syntactic, repeated pair: Alpuente et al. 2014, Sect. 3',
         problem=(F('f', F('f', a, a), a), F('f', F('f', b, b), a)), sig=Signature(),
         classes=[F2_],
         note='Source: the lgg is f(f(y,y),a) (rule Recover). Here Solve merges the two '
              'AUTs a vs b into one label.'),
    dict(id='L-ALP-8', title='[Literature] C: f(a,b) vs f(b,a), Alpuente et al. 2014, Ex. 8',
         problem=(F('f', a, b), F('f', b, a)), sig=Signature(C={'f'}), classes=[FC_],
         note='Source: the lgg modulo C is f(b,a) (equal modulo C to f(a,b)); the other '
              'derivations give f(x,y), more general.'),
    dict(id='L-ALP-10', title='[Literature] A: f(f(a,c),b) vs f(c,b), Alpuente et al. 2014, Ex. 10',
         problem=(F('f', F('f', a, c), b), F('f', c, b)), sig=Signature(A={'f'}),
         classes=[(r'f', 'associative (rule DecFA)')],
         note='Source: unique lgg modulo A, f(x3,b) (trace in their Fig. 9).'),
    dict(id='L-ALP-11', title='[Literature] A: f(f(a,a),f(b,b)) vs f(f(b,b),b), Alpuente et al. 2014, Ex. 11',
         problem=(F('f', F('f', a, a), F('f', b, b)), F('f', F('f', b, b), b)),
         sig=Signature(A={'f'}), classes=[(r'f', 'associative (rule DecFA)')],
         note='Source: two incomparable lggs modulo A, f(f(x,x),y) and f(f(y,b),b).'),
    dict(id='L-ALP-6', title='[Literature] AC: f(f(a,a),b) vs f(f(b,b),a), Alpuente et al. 2014, Ex. 6',
         problem=(F('f', F('f', a, a), b), F('f', F('f', b, b), a)),
         sig=Signature(A={'f'}, C={'f'}),
         classes=[(r'f', 'associative and commutative (rule DecFAC)')],
         note='Source: u = f(f(x,x),y) and u\' = f(f(x,a),b) are incomparable modulo AC, and '
              'both are most specific generalizers.'),
    dict(id='L-ALP-14', title='[Literature] AC: f(a,f(a,b)) vs f(f(b,b),a), Alpuente et al. 2014, Ex. 14',
         problem=(F('f', a, F('f', a, b)), F('f', F('f', b, b), a)),
         sig=Signature(A={'f'}, C={'f'}),
         classes=[(r'f', 'associative and commutative (rule DecFAC)')],
         note='Source: the lggs modulo AC are f(x1,x1,x4) and f(x1,a,b) (trace in their Fig. 11). '
              'The input terms are equal modulo AC to those of Ex. 6, and the computed lggs '
              'coincide with those of Ex. 6.'),
    dict(id='L-FER-3.3', title='[Literature] C: g(a,b) vs g(b,c), Ferreira 2022, Ex. 3.1 and 3.3',
         problem=(F('g', a, b), F('g', b, c)), sig=Signature(C={'g'}),
         classes=[('g', 'commutative (rule DecFC)')],
         note='Source: the syntactic algorithm gives g(x1,x2); modulo C the only lgg is g(x1,b).'),
    dict(id='L-FER-3.4', title='[Literature] C: g(g(a,b),b) vs g(a,g(b,a)), Ferreira 2022, Ex. 3.2 and 3.4',
         problem=(F('g', F('g', a, b), b), F('g', a, F('g', b, a))), sig=Signature(C={'g'}),
         classes=[('g', 'commutative (rule DecFC)')],
         note='Source: the outputs are g(x1,x2), g(g(y1,x2),x2) and g(g(a,b),x2); the last two '
              'are incomparable lggs modulo C (the set of lggs is not unitary).'),
    dict(id='L-FER-4.1', title='[Literature] A: h(h(a,a),f(b,c)) vs h(f(b,c),h(a,b)), Ferreira 2022, Ex. 4.1',
         problem=(F('h', F('h', a, a), F('f', b, c)), F('h', F('f', b, c), F('h', a, b))),
         sig=Signature(A={'h'}),
         classes=[('h', 'associative (rule DecFA)'), F2_],
         note='Source: the syntactic algorithm gives h(x1,x2), but h(x1,h(a,y)), flattened '
              'h(x1,a,y), is a less general generalizer modulo A.'),
    dict(id='L-FER-4.2', title='[Literature] A: h(h(a,b),h(b,c)) vs h(h(b,b),c), Ferreira 2022, Ex. 4.2',
         problem=(F('h', F('h', a, b), F('h', b, c)), F('h', F('h', b, b), c)),
         sig=Signature(A={'h'}), classes=[('h', 'associative (rule DecFA)')],
         note='Source: r1 = h(x1,h(x1,x4)) and r2 = h(x1,h(b,c)) are incomparable generalizers '
              'modulo A (the set of lggs is not unitary). Computed: the only lgg is '
              'h(Y5,h(b,c)), i.e. r2. Note: r1 is not a generalizer of s, since s flattens to '
              'h(a,b,b,c), whose argument list does not begin with a repeated block (A-matching '
              'of r1 against s fails; against t it gives x1 -> b, x4 -> c).'),
    dict(id='L-FER-4.4', title='[Literature] A: h(a,h(b,b)) vs h(h(a,c),c), Ferreira 2022, Ex. 4.4',
         problem=(F('h', a, F('h', b, b)), F('h', F('h', a, c), c)),
         sig=Signature(A={'h'}), classes=[('h', 'associative (rule DecFA)')],
         note='Source: the algorithm outputs h(a,h(y,y)) and h(x1,x2); the first is less general.'),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('-e', '--example', action='append', help='example id (repeatable)')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--html', metavar='FILE')
    args = ap.parse_args()
    if args.list:
        for ex in EXAMPLES:
            print(f'{ex["id"]:10} {ex["title"]}')
        return
    chosen = [ex for ex in EXAMPLES if not args.example or ex['id'] in args.example]
    if not chosen:
        sys.exit('unknown example; see --list')
    runs = [(ex, run(*ex['problem'], sig=ex.get('sig', SIG))) for ex in chosen]
    if args.html:
        write_html(args.html, runs)
    else:
        for ex, R in runs:
            print_text(ex, R)


if __name__ == '__main__':
    main()
