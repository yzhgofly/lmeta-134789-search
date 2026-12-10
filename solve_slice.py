# V2 Exact Synthesis Runner for GitHub Actions (4-core Linux runners: kissat404 / cadical300 / cadical195)
# Features: Canonical NOT(t-1) (0 vars/clauses for NOT), FIXED strict co-lex (w2,w1,op), --sat preset, CEGAR & Eager
import os, sys, json, time, random, argparse, multiprocessing as mp
from pysat.solvers import Solver
from pysat.card import CardEnc

TARGET_INT = 4801809954
N_IN, N_ROWS, K = 12, 36, 13
in_vals = [[1 if (r // 6) == i else 0 for r in range(N_ROWS)] for i in range(6)] + \
          [[1 if (r % 6) == j else 0 for r in range(N_ROWS)] for j in range(6)]

def verify_gates(gates):
    if len(gates) > 13 or sum(1 for op, _ in gates if op == 'not') > 1: return False
    for i in range(6):
        for j in range(6):
            v = [1 if k == i else 0 for k in range(6)] + [1 if k == j else 0 for k in range(6)]
            for op, ins in gates:
                if op == 'and': v.append(v[ins[0]] & v[ins[1]])
                elif op == 'or': v.append(v[ins[0]] | v[ins[1]])
                else: v.append(1 - v[ins[0]])
            if v[-1] != ((TARGET_INT >> (6*i + j)) & 1): return False
    return True

def _add_strict_colex(add_cl, nv, sel1, sel2, is_or, g):
    nw_prev = N_IN + g - 1
    p2 = [nv() for _ in range(nw_prev)]
    add_cl([-sel2[g-1][0], p2[0]]); add_cl([sel2[g-1][0], -p2[0]])
    for w in range(1, nw_prev):
        add_cl([-p2[w-1], p2[w]]); add_cl([-sel2[g-1][w], p2[w]]); add_cl([p2[w-1], sel2[g-1][w], -p2[w]])
    p1 = [nv() for _ in range(nw_prev)]
    add_cl([-sel1[g-1][0], p1[0]]); add_cl([sel1[g-1][0], -p1[0]])
    for w in range(1, nw_prev):
        add_cl([-p1[w-1], p1[w]]); add_cl([-sel1[g-1][w], p1[w]]); add_cl([p1[w-1], sel1[g-1][w], -p1[w]])
    eq2 = nv()
    for w in range(nw_prev):
        add_cl([-sel2[g][w], p2[w]]); add_cl([-sel2[g-1][w], -sel2[g][w], eq2])
    for w1 in range(nw_prev - 1):
        add_cl([-eq2, -sel1[g][w1], p1[w1]])
        add_cl([-eq2, -sel1[g-1][w1], -sel1[g][w1], -is_or[g-1]])
        add_cl([-eq2, -sel1[g-1][w1], -sel1[g][w1],  is_or[g]])

def solve_one(spec, out_dir, deadline):
    solver_name, root_op, not_pos, nu1, not_root, use_cegar, seed, use_lex, extra_opt = spec
    sol_file = os.path.join(out_dir, 'solved_134789.json')
    if os.path.exists(sol_file) or time.time() >= deadline:
        return

    tag = f'{solver_name}_{root_op}_t{not_pos}_lex{int(use_lex)}_{extra_opt}_{("cegar" if use_cegar else "eager")}_s{seed}'
    t0 = time.time()
    eff_T = (((1 << 36) - 1) ^ TARGET_INT) if not_root else TARGET_INT
    target = [(eff_T >> r) & 1 for r in range(N_ROWS)]
    M = (K - 2) if not_root else (K - 1)
    if not_root: not_pos = None

    nxt = 1
    def nv():
        nonlocal nxt; v = nxt; nxt += 1; return v

    is_or = [None if g == not_pos else nv() for g in range(M)]
    sel1 = [None] * M; sel2 = [None] * M
    for g in range(M):
        if g == not_pos:
            if not_pos == 0: sel1[0] = [nv() for _ in range(N_IN)]
        else:
            sel1[g] = [nv() for _ in range(N_IN + g)]
            sel2[g] = [nv() for _ in range(N_IN + g)]
    a_sel = [nv() for _ in range(M - 1)]

    s = Solver(name=solver_name)
    if solver_name in ('cadical195', 'cadical153', 'cadical300'):
        try:
            cfg = {'target': 0, 'stabilizeonly': 0, 'walk': 0, 'seed': seed} if extra_opt == 'unsat' else {'target': 2, 'stabilizeonly': 1, 'walk': 1, 'rephaseint': 500, 'seed': seed}
            s.configure(cfg)
        except Exception:
            pass
    add_cl = s.add_clause

    if not_pos == 0:
        if isinstance(extra_opt, tuple) and extra_opt[0] == 'fix_w0':
            add_cl([sel1[0][extra_opt[1]]])
        add_cl(list(sel1[0]))
        for a in range(N_IN):
            for b in range(a+1, N_IN): add_cl([-sel1[0][a], -sel1[0][b]])

    for g in range(M):
        if g == not_pos: continue
        nw = N_IN + g
        add_cl(list(sel1[g])); add_cl(list(sel2[g]))
        for a in range(nw):
            for b in range(a+1, nw):
                add_cl([-sel1[g][a], -sel1[g][b]]); add_cl([-sel2[g][a], -sel2[g][b]])
        for w2 in range(nw):
            for w1 in range(w2, nw): add_cl([-sel1[g][w1], -sel2[g][w2]])
        for w1 in range(6):
            for w2 in range(w1+1, 6): add_cl([is_or[g], -sel1[g][w1], -sel2[g][w2]])
        for w1 in range(6, 12):
            for w2 in range(w1+1, 12): add_cl([is_or[g], -sel1[g][w1], -sel2[g][w2]])
        if not_pos is not None:
            if not_pos == 0:
                for w0 in range(N_IN): add_cl([-sel1[0][w0], -sel1[g][w0], -sel2[g][N_IN]])
            elif g > not_pos:
                add_cl([-sel1[g][N_IN + not_pos - 1], -sel2[g][N_IN + not_pos]])
        can_lex = use_lex and (g > 0) and (g - 1 != not_pos) and (not_pos is None or not_pos == 0 or g != not_pos - 1)
        if can_lex:
            _add_strict_colex(add_cl, nv, sel1, sel2, is_or, g)
        for k in range(g):
            if k == not_pos: continue
            wk = N_IN + k
            for u in range(wk):
                add_cl([-sel2[g][wk], -sel1[g][u], -sel1[k][u]])
                add_cl([-sel2[g][wk], -sel1[g][u], -sel2[k][u]])

    if isinstance(extra_opt, tuple) and extra_opt[0] == 'fix_ag':
        add_cl([a_sel[extra_opt[1]]])
    elif isinstance(extra_opt, tuple) and extra_opt[0] == 'fix_ag_op':
        ag_f, op_f = extra_opt[1], extra_opt[2]
        add_cl([a_sel[ag_f]])
        tgt_g = (M - 1) if (is_or[ag_f] is None) else ag_f
        if is_or[tgt_g] is not None:
            add_cl([is_or[tgt_g] if op_f else -is_or[tgt_g]])
    elif isinstance(extra_opt, tuple) and extra_opt[0] == 'fix_ag_op2':
        ag_f, op1_f, op2_f = extra_opt[1], extra_opt[2], extra_opt[3]
        add_cl([a_sel[ag_f]])
        if is_or[ag_f] is not None:
            add_cl([is_or[ag_f] if op1_f else -is_or[ag_f]])
        g_hi = (M - 1) if (is_or[M - 1] is not None and (M - 1) != ag_f) else (M - 2 if is_or[M - 2] is not None and (M - 2) != ag_f else M - 3)
        if is_or[g_hi] is not None:
            add_cl([is_or[g_hi] if op2_f else -is_or[g_hi]])
    elif isinstance(extra_opt, tuple) and extra_opt[0] == 'fix_ag_op3':
        ag_f, op1_f, op2_f, op3_f = extra_opt[1], extra_opt[2], extra_opt[3], extra_opt[4]
        add_cl([a_sel[ag_f]])
        if is_or[ag_f] is not None and op1_f is not None:
            add_cl([is_or[ag_f] if op1_f else -is_or[ag_f]])
        other_gates = [g for g in range(M - 1, -1, -1) if is_or[g] is not None and g != ag_f]
        add_cl([is_or[other_gates[0]] if op2_f else -is_or[other_gates[0]]])
        add_cl([is_or[other_gates[1]] if op3_f else -is_or[other_gates[1]]])
    add_cl(list(a_sel))
    for i in range(M - 1):
        for j in range(i+1, M - 1): add_cl([-a_sel[i], -a_sel[j]])
    if not_pos == M - 1 and not_pos >= 1: add_cl([-a_sel[not_pos - 1]])
    for g in range(M - 1):
        if not_pos is not None and not_pos >= 1 and g == not_pos - 1: continue
        w = N_IN + g
        uses = [a_sel[g]]
        for g2 in range(g+1, M):
            if g2 == not_pos: continue
            uses.extend([sel1[g2][w], sel2[g2][w]])
        if nu1 and g == not_pos:
            enc = CardEnc.equals(lits=uses, bound=1, top_id=nxt-1, encoding=1)
            for cl in enc.clauses: add_cl(cl)
            nxt = enc.nv + 1
        else:
            add_cl(uses)

    added_rows = set()
    def add_row(r):
        if r in added_rows: return
        added_rows.add(r)
        val_r = [None] * M
        for g in range(M):
            if g == not_pos:
                if not_pos == 0:
                    val_r[0] = nv()
                    for w0 in range(N_IN): add_cl([-sel1[0][w0], -val_r[0]] if in_vals[w0][r] else [-sel1[0][w0], val_r[0]])
                else:
                    val_r[g] = -val_r[g - 1]
                continue
            val_r[g] = nv(); nw = N_IN + g; op1 = nv(); op2 = nv()
            for w in range(nw):
                s1, s2 = sel1[g][w], sel2[g][w]
                if w < N_IN:
                    add_cl([-s1, op1] if in_vals[w][r] else [-s1, -op1])
                    add_cl([-s2, op2] if in_vals[w][r] else [-s2, -op2])
                else:
                    vw = val_r[w - N_IN]
                    add_cl([-s1, -vw, op1]); add_cl([-s1, vw, -op1])
                    add_cl([-s2, -vw, op2]); add_cl([-s2, vw, -op2])
            ior = is_or[g]; v = val_r[g]
            add_cl([ior,-op1,-op2,v]); add_cl([ior,op1,-v]); add_cl([ior,op2,-v])
            add_cl([-ior,op1,op2,-v]); add_cl([-ior,-op1,v]); add_cl([-ior,-op2,v])
        if root_op == 'or':
            if target[r] == 0:
                add_cl([-val_r[M - 1]])
                for g in range(M - 1): add_cl([-a_sel[g], -val_r[g]])
            else:
                for g in range(M - 1): add_cl([-a_sel[g], val_r[M - 1], val_r[g]])
        else:
            if target[r] == 1:
                add_cl([val_r[M - 1]])
                for g in range(M - 1): add_cl([-a_sel[g], val_r[g]])
            else:
                for g in range(M - 1): add_cl([-a_sel[g], -val_r[M - 1], -val_r[g]])

    def extract(m):
        gs = []
        for g in range(M):
            if g == not_pos:
                w1 = [w for w in range(N_IN) if sel1[0][w] in m][0] if not_pos == 0 else (N_IN + g - 1)
                gs.append(['not', [w1]])
            else:
                w1 = [w for w in range(N_IN + g) if sel1[g][w] in m][0]
                w2 = [w for w in range(N_IN + g) if sel2[g][w] in m][0]
                gs.append(['or' if is_or[g] in m else 'and', [w1, w2]])
        ag = [g for g in range(M - 1) if a_sel[g] in m][0]
        gs.append([root_op, [N_IN + ag, N_IN + M - 1]])
        if not_root: gs.append(['not', [N_IN + M]])
        return gs

    print(f'[START] {tag}', flush=True)
    if not use_cegar:
        row_order = list(range(N_ROWS))
        random.Random(seed).shuffle(row_order)
        for r in row_order: add_row(r)
        if solver_name == 'kissat404':
            # Kissat doesn't support solve_limited; parent process enforces deadline
            res = s.solve()
        else:
            while time.time() < deadline and not os.path.exists(sol_file):
                s.conf_budget(500000)
                res = s.solve_limited()
                if res is not None: break
            else:
                res = None
        el = time.time() - t0
        if res is True:
            gs = extract(set(l for l in s.get_model() if l > 0))
            ok = verify_gates(gs)
            if ok:
                with open(sol_file, 'w') as f: json.dump({'tag': tag, 'gates': gs}, f)
            print(f'[SOLVED!!] {tag} in {el:.1f}s ok={ok} gates={gs}', flush=True)
        else:
            print(f'[DONE] {tag} res={("UNSAT" if res is False else "TIME")} in {el:.1f}s', flush=True)
        s.delete()
        return

    # CEGAR mode
    ones = [r for r in range(N_ROWS) if target[r] == 1]
    zeros = [r for r in range(N_ROWS) if target[r] == 0]
    rng = random.Random(seed)
    rng.shuffle(ones); rng.shuffle(zeros)
    for k in range(6):
        if k < len(ones): add_row(ones[k * len(ones) // 6])
        if k < len(zeros): add_row(zeros[k * len(zeros) // 6])

    for it in range(30):
        while time.time() < deadline and not os.path.exists(sol_file):
            s.conf_budget(500000)
            res = s.solve_limited()
            if res is not None: break
        else:
            res = None
        if res is not True:
            print(f'[DONE] {tag} res={("UNSAT" if res is False else "TIME")} it={it} rows={len(added_rows)} in {time.time()-t0:.1f}s', flush=True)
            s.delete(); return
        gs = extract(set(l for l in s.get_model() if l > 0))
        wrong = []
        for r in range(N_ROWS):
            v = [in_vals[w][r] for w in range(N_IN)]
            for op, ins in gs:
                if op == 'not': v.append(1 - v[ins[0]])
                elif op == 'or': v.append(v[ins[0]] | v[ins[1]])
                else: v.append(v[ins[0]] & v[ins[1]])
            if v[-1] != ((TARGET_INT >> r) & 1): wrong.append(r)
        if not wrong:
            ok = verify_gates(gs)
            if ok:
                with open(sol_file, 'w') as f: json.dump({'tag': tag, 'gates': gs}, f)
            print(f'[SOLVED!!] {tag} in {time.time()-t0:.1f}s it={it} rows={len(added_rows)}/36 ok={ok} gates={gs}', flush=True)
            s.delete(); return
        add_row(wrong[0])
        if len(wrong) > 1: add_row(wrong[-1])
    s.delete()

# Wave 9: 80-way Balanced Shard Sweep (close t=11 + t=10 + low-ag=0..4 + fix_ag_op3; skipping 147 proven UNSAT & 16 Kaggle W4)
ALL_SPECS = [
    ('kissat404', 'or', 11, False, False, False, 9001, True, ('fix_ag_op3', 9, 0, 1, 0)),
    ('kissat404', 'or', 10, False, False, False, 9002, True, ('fix_ag_op', 5, 0)),
    ('kissat404', 'and', 11, False, False, False, 9003, True, ('fix_ag', 0)),
    ('kissat404', 'and', 1, False, False, False, 9004, True, ('fix_ag', 0)),
    ('kissat404', 'or', 11, False, False, False, 9005, True, ('fix_ag_op3', 9, 0, 1, 1)),
    ('kissat404', 'or', 10, False, False, False, 9006, True, ('fix_ag_op', 5, 1)),
    ('kissat404', 'or', 11, False, False, False, 9007, True, ('fix_ag', 0)),
    ('kissat404', 'or', 1, False, False, False, 9008, True, ('fix_ag', 0)),
    ('kissat404', 'or', 11, False, False, False, 9009, True, ('fix_ag_op3', 9, 1, 1, 0)),
    ('kissat404', 'and', 10, False, False, False, 9010, True, ('fix_ag_op', 6, 0)),
    ('kissat404', 'and', 10, False, False, False, 9011, True, ('fix_ag', 0)),
    ('kissat404', 'or', 10, False, False, False, 9012, True, ('fix_ag', 1)),
    ('kissat404', 'or', 11, False, False, False, 9013, True, ('fix_ag_op3', 9, 1, 1, 1)),
    ('kissat404', 'and', 10, False, False, False, 9014, True, ('fix_ag_op', 6, 1)),
    ('kissat404', 'or', 10, False, False, False, 9015, True, ('fix_ag', 0)),
    ('kissat404', 'and', 9, False, False, False, 9016, True, ('fix_ag', 1)),
    ('kissat404', 'or', 11, False, False, False, 9017, True, ('fix_ag_op2', 8, 1, 0)),
    ('kissat404', 'or', 10, False, False, False, 9018, True, ('fix_ag_op', 6, 0)),
    ('kissat404', 'and', 9, False, False, False, 9019, True, ('fix_ag', 0)),
    ('kissat404', 'or', 9, False, False, False, 9020, True, ('fix_ag', 1)),
    ('kissat404', 'or', 11, False, False, False, 9021, True, ('fix_ag_op2', 8, 1, 1)),
    ('kissat404', 'or', 10, False, False, False, 9022, True, ('fix_ag_op', 6, 1)),
    ('kissat404', 'or', 9, False, False, False, 9023, True, ('fix_ag', 0)),
    ('kissat404', 'and', 8, False, False, False, 9024, True, ('fix_ag', 1)),
    ('kissat404', 'or', 10, False, False, False, 9025, True, ('fix_ag_op3', 10, None, 1, 0)),
    ('kissat404', 'or', 10, False, False, False, 9026, True, ('fix_ag_op', 7, 0)),
    ('kissat404', 'and', 8, False, False, False, 9027, True, ('fix_ag', 0)),
    ('kissat404', 'or', 8, False, False, False, 9028, True, ('fix_ag', 1)),
    ('kissat404', 'and', 10, False, False, False, 9029, True, ('fix_ag_op3', 10, None, 0, 0)),
    ('kissat404', 'or', 10, False, False, False, 9030, True, ('fix_ag_op', 7, 1)),
    ('kissat404', 'or', 8, False, False, False, 9031, True, ('fix_ag', 0)),
    ('kissat404', 'and', 7, False, False, False, 9032, True, ('fix_ag', 1)),
    ('kissat404', 'or', 10, False, False, False, 9033, True, ('fix_ag_op3', 10, None, 1, 1)),
    ('kissat404', 'or', 9, False, False, False, 9034, True, ('fix_ag_op2', 7, 1, 0)),
    ('kissat404', 'and', 7, False, False, False, 9035, True, ('fix_ag', 0)),
    ('kissat404', 'or', 7, False, False, False, 9036, True, ('fix_ag', 1)),
    ('kissat404', 'and', 10, False, False, False, 9037, True, ('fix_ag_op3', 10, None, 0, 1)),
    ('kissat404', 'or', 9, False, False, False, 9038, True, ('fix_ag_op2', 6, 1, 0)),
    ('kissat404', 'or', 7, False, False, False, 9039, True, ('fix_ag', 0)),
    ('kissat404', 'and', 6, False, False, False, 9040, True, ('fix_ag', 1)),
    ('kissat404', 'or', 10, False, False, False, 9041, True, ('fix_ag_op2', 8, 1, 0)),
    ('kissat404', 'or', 9, False, False, False, 9042, True, ('fix_ag_op2', 7, 1, 1)),
    ('kissat404', 'and', 6, False, False, False, 9043, True, ('fix_ag', 0)),
    ('kissat404', 'or', 6, False, False, False, 9044, True, ('fix_ag', 1)),
    ('kissat404', 'or', 10, False, False, False, 9045, True, ('fix_ag_op2', 8, 1, 1)),
    ('kissat404', 'or', 9, False, False, False, 9046, True, ('fix_ag_op2', 6, 1, 1)),
    ('kissat404', 'or', 6, False, False, False, 9047, True, ('fix_ag', 0)),
    ('kissat404', 'and', 5, False, False, False, 9048, True, ('fix_ag', 1)),
    ('kissat404', 'or', 9, False, False, False, 9049, True, ('fix_ag_op3', 9, None, 1, 0)),
    ('kissat404', 'or', 9, False, False, False, 9050, True, ('fix_ag_op', 5, 0)),
    ('kissat404', 'and', 5, False, False, False, 9051, True, ('fix_ag', 0)),
    ('kissat404', 'or', 5, False, False, False, 9052, True, ('fix_ag', 1)),
    ('kissat404', 'and', 9, False, False, False, 9053, True, ('fix_ag_op3', 9, None, 0, 0)),
    ('kissat404', 'or', 9, False, False, False, 9054, True, ('fix_ag_op', 5, 1)),
    ('kissat404', 'or', 5, False, False, False, 9055, True, ('fix_ag', 0)),
    ('kissat404', 'and', 4, False, False, False, 9056, True, ('fix_ag', 1)),
    ('kissat404', 'or', 9, False, False, False, 9057, True, ('fix_ag_op3', 9, None, 1, 1)),
    ('kissat404', 'or', 8, False, False, False, 9058, True, ('fix_ag_op', 4, 0)),
    ('kissat404', 'and', 4, False, False, False, 9059, True, ('fix_ag', 0)),
    ('kissat404', 'or', 4, False, False, False, 9060, True, ('fix_ag', 1)),
    ('kissat404', 'and', 9, False, False, False, 9061, True, ('fix_ag_op3', 9, None, 0, 1)),
    ('kissat404', 'or', 8, False, False, False, 9062, True, ('fix_ag_op', 4, 1)),
    ('kissat404', 'or', 4, False, False, False, 9063, True, ('fix_ag', 0)),
    ('kissat404', 'and', 3, False, False, False, 9064, True, ('fix_ag', 1)),
    ('kissat404', 'and', 8, False, False, False, 9065, True, ('fix_ag_op3', 8, None, 1, 0)),
    ('kissat404', 'or', 7, False, False, False, 9066, True, ('fix_ag_op', 4, 0)),
    ('kissat404', 'and', 3, False, False, False, 9067, True, ('fix_ag', 0)),
    ('kissat404', 'or', 3, False, False, False, 9068, True, ('fix_ag', 1)),
    ('kissat404', 'and', 8, False, False, False, 9069, True, ('fix_ag_op3', 8, None, 1, 1)),
    ('kissat404', 'or', 7, False, False, False, 9070, True, ('fix_ag_op', 4, 1)),
    ('kissat404', 'or', 3, False, False, False, 9071, True, ('fix_ag', 0)),
    ('kissat404', 'and', 2, False, False, False, 9072, True, ('fix_ag', 1)),
    ('kissat404', 'or', 9, False, False, False, 9073, True, ('fix_ag_op2', 8, 1, 0)),
    ('kissat404', 'or', 6, False, False, False, 9074, True, ('fix_ag_op', 4, 0)),
    ('kissat404', 'and', 2, False, False, False, 9075, True, ('fix_ag', 0)),
    ('kissat404', 'or', 2, False, False, False, 9076, True, ('fix_ag', 1)),
    ('kissat404', 'or', 9, False, False, False, 9077, True, ('fix_ag_op2', 8, 1, 1)),
    ('kissat404', 'or', 6, False, False, False, 9078, True, ('fix_ag_op', 4, 1)),
    ('kissat404', 'or', 2, False, False, False, 9079, True, ('fix_ag', 0)),
    ('kissat404', 'and', 0, False, False, False, 9080, True, ('fix_ag', 1)),
]

assert len(ALL_SPECS) == 80, len(ALL_SPECS)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--shard', type=int, required=True)  # 0..19
    ap.add_argument('--minutes', type=int, default=315)  # 5h15m safely under 6h GitHub cap
    ap.add_argument('--out', default='out')
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    specs = ALL_SPECS[args.shard * 4 : (args.shard + 1) * 4]
    deadline = time.time() + args.minutes * 60
    print(f'Shard {args.shard}: launching 4 concurrent workers for {args.minutes}m: {specs}', flush=True)
    procs = [mp.Process(target=solve_one, args=(sp, args.out, deadline)) for sp in specs]
    for p in procs: p.start()
    sol_file = os.path.join(args.out, 'solved_134789.json')
    while any(p.is_alive() for p in procs):
        if os.path.exists(sol_file) or time.time() >= deadline + 30:
            for p in procs:
                if p.is_alive(): p.terminate()
            break
        time.sleep(5)
    for p in procs: p.join(5)
    if os.path.exists(sol_file):
        print('=== FINAL VERIFIED SOLUTION ===', open(sol_file).read(), flush=True)
    else:
        print(f'Shard {args.shard} finished cleanly at time limit.', flush=True)

if __name__ == '__main__':
    main()

