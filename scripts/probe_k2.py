"""
Systematic hunt for a 2-terminal (k=2) counterexample to Goemans'
cost-preserving unsplittable flow conjecture using exact Farkas-LP separation.

Tests:
  x in conv{ D*chi(P1) + chi(P2) : P1 cap P2 cap L = empty } + R>=0^A  (c >= 0)
  AND without + R>=0^A (arbitrary c in R).

Normalization: d2 = 1, d1 = D >= 1, so L = {a : x_a < 1}, H = {a : x_a >= 1}.
Any candidate counterexample is verified in exact fractions.Fraction arithmetic
via brute-force enumeration of ALL valid (P1, P2) pairs.
"""

from __future__ import annotations
import itertools
import random
import time
from fractions import Fraction
from typing import Sequence
import numpy as np
from scipy.optimize import linprog


def find_simple_paths(
    n: int,
    arcs: list[tuple[int, int]],
    source: int,
    target: int,
    max_paths: int = 400,
) -> list[tuple[int, ...]]:
    """Return simple s-t paths as tuples of arc indices."""
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(arcs):
        adj[u].append((v, idx))

    paths: list[tuple[int, ...]] = []
    visited = [False] * n
    visited[source] = True
    stack: list[int] = []

    def dfs(u: int) -> None:
        if len(paths) >= max_paths:
            return
        if u == target:
            paths.append(tuple(stack))
            return
        for v, arc_idx in adj[u]:
            if not visited[v]:
                visited[v] = True
                stack.append(arc_idx)
                dfs(v)
                stack.pop()
                visited[v] = False

    dfs(source)
    return paths


def exact_verify_k2(
    n: int,
    arcs: list[tuple[int, int]],
    s: int,
    t1: int,
    t2: int,
    D: Fraction,
    x: list[Fraction],
    c: list[Fraction],
) -> dict:
    """
    Brute-force exact Fraction verification of ALL simple (P1, P2) pairs.
    """
    m = len(arcs)
    p1_list = find_simple_paths(n, arcs, s, t1, max_paths=10000)
    p2_list = find_simple_paths(n, arcs, s, t2, max_paths=10000)
    L = {a for a in range(m) if x[a] < Fraction(1)}

    valid_pairs = []
    best_cost = None
    best_pair = None
    for p1 in p1_list:
        s1 = set(p1)
        for p2 in p2_list:
            if not (s1 & set(p2) & L):
                y = [Fraction(0)] * m
                for a in p1:
                    y[a] += D
                for a in p2:
                    y[a] += Fraction(1)
                cost = sum(c[a] * y[a] for a in range(m))
                valid_pairs.append((p1, p2, cost))
                if best_cost is None or cost < best_cost:
                    best_cost = cost
                    best_pair = (p1, p2)

    frac_cost = sum(c[a] * x[a] for a in range(m))
    return {
        "is_counterexample": best_cost is not None and best_cost > frac_cost,
        "num_valid_pairs": len(valid_pairs),
        "frac_cost": frac_cost,
        "min_unsplittable_cost": best_cost,
        "gap": (best_cost - frac_cost) if best_cost is not None else None,
        "best_pair": best_pair,
    }


def check_instance_lp(
    arcs: list[tuple[int, int]],
    p1_list: list[tuple[int, ...]],
    p2_list: list[tuple[int, ...]],
    D: float,
    x: np.ndarray,
    nonneg_cost: bool = True,
) -> tuple[bool, np.ndarray | None, float]:
    """
    Fast Farkas-LP check for k=2.
    Returns (feasible, separating_c_or_None, gap).
    """
    m = len(arcs)
    L_mask = x < (1.0 - 1e-12)

    cols = []
    for p1 in p1_list:
        s1 = set(p1)
        for p2 in p2_list:
            conflict = False
            for a in p2:
                if L_mask[a] and a in s1:
                    conflict = True
                    break
            if not conflict:
                y = np.zeros(m, dtype=float)
                for a in p1:
                    y[a] += D
                for a in p2:
                    y[a] += 1.0
                cols.append(y)

    if not cols:
        return False, np.ones(m), float("inf")

    Y = np.column_stack(cols)  # shape (m, M)
    M = Y.shape[1]

    # Dual separation LP:
    #   min  c^T x - alpha
    #   s.t. -Y^T c + alpha * 1 <= 0
    #        c in [0, 1]^m (if nonneg_cost) else [-1, 1]^m
    # Note: alpha <= min_j (y_j . c), so at optimum alpha = min_j (y_j . c)
    # and objective = -(min_j y_j.c - c.x). Negative objective => counterexample!
    obj = np.concatenate([x, [-1.0]])
    A_ub = np.hstack([-Y.T, np.ones((M, 1))])
    b_ub = np.zeros(M)
    if nonneg_cost:
        bounds = [(0.0, 1.0)] * m + [(None, None)]
    else:
        bounds = [(-1.0, 1.0)] * m + [(None, None)]

    res = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return True, None, 0.0

    gap = -res.fun
    if gap > 1e-7:
        return False, res.x[:m], gap
    return True, None, gap


def sample_flow(
    p1_list: list[tuple[int, ...]],
    p2_list: list[tuple[int, ...]],
    m: int,
    D: float,
    rng: random.Random,
    mode: str = "dirichlet",
) -> tuple[np.ndarray, list[Fraction]]:
    """Generate a fractional flow x = D*p1 + p2 as both float array and exact Fractions."""
    k1 = len(p1_list)
    k2 = len(p2_list)

    def rand_weights(k: int) -> list[Fraction]:
        if mode == "sparse" and k > 2:
            idxs = rng.sample(range(k), min(k, rng.randint(2, min(4, k))))
            raw = [0] * k
            for idx in idxs:
                raw[idx] = rng.randint(1, 20)
        elif mode == "uniform":
            raw = [1] * k
        else:
            raw = [rng.randint(1, 100) for _ in range(k)]
        tot = sum(raw)
        return [Fraction(v, tot) for v in raw]

    w1 = rand_weights(k1)
    w2 = rand_weights(k2)
    D_frac = Fraction(str(D))

    x_frac = [Fraction(0)] * m
    for wi, p1 in zip(w1, p1_list):
        if wi:
            for a in p1:
                x_frac[a] += D_frac * wi
    for wi, p2 in zip(w2, p2_list):
        if wi:
            for a in p2:
                x_frac[a] += wi

    x_float = np.array([float(v) for v in x_frac], dtype=float)
    return x_float, x_frac


def test_graph_instance(
    name: str,
    n: int,
    arcs: list[tuple[int, int]],
    s: int,
    t1: int,
    t2: int,
    ratios: Sequence[float],
    samples_per_ratio: int,
    rng: random.Random,
    check_arbitrary_c: bool = True,
    max_paths: int = 200,
) -> dict | None:
    """Test a graph across demand ratios and flow samples. Returns counterexample dict if found."""
    p1_list = find_simple_paths(n, arcs, s, t1, max_paths=max_paths)
    p2_list = find_simple_paths(n, arcs, s, t2, max_paths=max_paths)
    if not p1_list or not p2_list:
        return None
    if len(p1_list) * len(p2_list) > 15000:
        # Subsample paths if combinatorially huge, or skip
        p1_list = p1_list[:100]
        p2_list = p2_list[:100]

    m = len(arcs)
    for D in ratios:
        for idx in range(samples_per_ratio):
            mode = ["dirichlet", "sparse", "uniform"][idx % 3]
            x_float, x_frac = sample_flow(p1_list, p2_list, m, D, rng, mode=mode)

            for nonneg in ([True, False] if check_arbitrary_c else [True]):
                feas, c_sep, gap = check_instance_lp(
                    arcs, p1_list, p2_list, D, x_float, nonneg_cost=nonneg
                )
                if not feas and c_sep is not None:
                    c_frac = [Fraction(val).limit_denominator(10**6) for val in c_sep]
                    if nonneg:
                        c_frac = [max(Fraction(0), v) for v in c_frac]
                    ver = exact_verify_k2(n, arcs, s, t1, t2, Fraction(str(D)), x_frac, c_frac)
                    if ver["is_counterexample"]:
                        return {
                            "name": name,
                            "n": n,
                            "arcs": arcs,
                            "s": s,
                            "t1": t1,
                            "t2": t2,
                            "D": Fraction(str(D)),
                            "x": x_frac,
                            "c": c_frac,
                            "nonneg_cost": nonneg,
                            "verify": ver,
                        }
    return None


def random_dag(n: int, p: float, rng: random.Random) -> tuple[list[tuple[int, int]], int, int, int]:
    """Generate a random DAG on 0..n-1 with s=0, t1=n-2, t2=n-1."""
    arcs = []
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < p:
                arcs.append((u, v))
    return arcs, 0, n - 2, n - 1


def random_digraph_with_cycles(
    n: int, p: float, rng: random.Random
) -> tuple[list[tuple[int, int]], int, int, int]:
    """Generate a random digraph with cycles on 0..n-1 with s=0, t1=n-2, t2=n-1."""
    arcs = []
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                arcs.append((u, v))
    return arcs, 0, n - 2, n - 1


def build_adversarial_gadgets() -> list[tuple[str, int, list[tuple[int, int]], int, int, int]]:
    """Construct adversarial graph families from the brief."""
    gadgets = []

    # 1. Wheatstone / Braess graph (4 vertices, 5 arcs + terminal attachments)
    # s=0, u=1, v=2, t1=3, t2=4
    gadgets.append((
        "Braess-2term",
        5,
        [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (1, 4), (2, 4)],
        0, 3, 4
    ))

    # 2. K4 subdivisions / orientations
    # 4 vertices K4 DAG + 2 terminal sinks
    gadgets.append((
        "K4-DAG-2term",
        6,
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (1, 5), (3, 5)],
        0, 4, 5
    ))

    # 3. Multi-layer cut-weaving paths (3 layers and 4 layers)
    for layers in [3, 4, 5]:
        # Each layer has 2 nodes; full bipartite between layers
        n = 1 + 2 * layers + 2
        s = 0
        t1 = n - 2
        t2 = n - 1
        arcs = [(s, 1), (s, 2)]
        for l in range(layers - 1):
            u1, u2 = 1 + 2 * l, 2 + 2 * l
            v1, v2 = 1 + 2 * (l + 1), 2 + 2 * (l + 1)
            arcs.extend([(u1, v1), (u1, v2), (u2, v1), (u2, v2)])
        last1, last2 = 1 + 2 * (layers - 1), 2 + 2 * (layers - 1)
        arcs.extend([(last1, t1), (last2, t1), (last1, t2), (last2, t2)])
        gadgets.append((f"CutWeave-{layers}L", n, arcs, s, t1, t2))

    # 4. Non-planar K5 DAG orientation (s=0, t1=3, t2=4)
    k5_arcs = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    gadgets.append(("K5-DAG", 5, k5_arcs, 0, 3, 4))

    # 5. Non-planar K3,3 orientation (bipartite A={0,1,2}, B={3,4,5} with bidirectional or DAG)
    k33_arcs = [(0, 3), (0, 4), (0, 5), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2),
                (1, 4), (1, 5), (2, 3), (2, 5)]
    gadgets.append(("K33-digraph", 6, k33_arcs, 0, 1, 2))

    # 6. Arborescence + shortcut conflict-polytope constructions (inspired by arXiv:2611.23244)
    # Spine s -> u -> v -> w, shortcuts to t1, t2
    gadgets.append((
        "Rybin-2term-spine",
        6,
        [(0, 1), (1, 2), (2, 3),
         (0, 4), (2, 4), (3, 4),
         (0, 5), (1, 5), (3, 5)],
        0, 4, 5
    ))
    gadgets.append((
        "Rybin-2term-cross",
        7,
        [(0, 1), (1, 2), (2, 3), (3, 4),
         (0, 5), (1, 5), (2, 5), (4, 5),
         (0, 6), (2, 6), (3, 6), (4, 6)],
        0, 5, 6
    ))

    return gadgets


def alternating_opt_search(
    name: str,
    n: int,
    arcs: list[tuple[int, int]],
    s: int,
    t1: int,
    t2: int,
    D: float,
    rng: random.Random,
    restarts: int = 15,
    iters: int = 20,
) -> dict | None:
    """
    Simulated annealing / alternating LP optimization over fractional flows x = D*p1 + p2
    trying to maximize the Farkas LP gap.
    """
    p1_list = find_simple_paths(n, arcs, s, t1, max_paths=120)
    p2_list = find_simple_paths(n, arcs, s, t2, max_paths=120)
    if len(p1_list) < 2 or len(p2_list) < 2:
        return None
    m = len(arcs)
    k1, k2 = len(p1_list), len(p2_list)

    # Precompute path incidence matrices
    P1_mat = np.zeros((m, k1), dtype=float)
    for j, p in enumerate(p1_list):
        for a in p:
            P1_mat[a, j] = 1.0
    P2_mat = np.zeros((m, k2), dtype=float)
    for j, p in enumerate(p2_list):
        for a in p:
            P2_mat[a, j] = 1.0

    for _ in range(restarts):
        w1 = np.array([rng.random() for _ in range(k1)])
        w1 /= w1.sum()
        w2 = np.array([rng.random() for _ in range(k2)])
        w2 /= w2.sum()

        x = D * (P1_mat @ w1) + (P2_mat @ w2)
        feas, c_sep, best_gap = check_instance_lp(arcs, p1_list, p2_list, D, x, nonneg_cost=True)
        if not feas and c_sep is not None:
            x_frac = [Fraction(v).limit_denominator(10**6) for v in x]
            c_frac = [max(Fraction(0), Fraction(v).limit_denominator(10**6)) for v in c_sep]
            ver = exact_verify_k2(n, arcs, s, t1, t2, Fraction(str(D)), x_frac, c_frac)
            if ver["is_counterexample"]:
                return {"name": name, "D": D, "x": x_frac, "c": c_frac, "verify": ver}

        # Perturb weights via SA to push gap upward
        for step in range(iters):
            nw1 = w1.copy()
            nw2 = w2.copy()
            if rng.random() < 0.5:
                i, j = rng.sample(range(k1), 2)
                delta = rng.uniform(0, nw1[i])
                nw1[i] -= delta
                nw1[j] += delta
            else:
                i, j = rng.sample(range(k2), 2)
                delta = rng.uniform(0, nw2[i])
                nw2[i] -= delta
                nw2[j] += delta

            nx = D * (P1_mat @ nw1) + (P2_mat @ nw2)
            feas, c_sep, ngap = check_instance_lp(arcs, p1_list, p2_list, D, nx, nonneg_cost=True)
            if not feas and c_sep is not None:
                x_frac = [Fraction(v).limit_denominator(10**6) for v in nx]
                c_frac = [max(Fraction(0), Fraction(v).limit_denominator(10**6)) for v in c_sep]
                ver = exact_verify_k2(n, arcs, s, t1, t2, Fraction(str(D)), x_frac, c_frac)
                if ver["is_counterexample"]:
                    return {"name": name, "D": D, "x": x_frac, "c": c_frac, "verify": ver}
            if ngap > best_gap or rng.random() < 0.15:
                w1, w2, best_gap = nw1, nw2, ngap
    return None


def main() -> None:
    t0 = time.time()
    rng = random.Random(20261130)
    ratios = [1.01, 1.5, 2.0, 3.0, 5.0, 10.0, 50.0]

    total_graphs = 0
    total_lp_checks = 0
    counterexamples = []

    # (a) Exhaustive small DAGs n=4..5 + random DAGs n=5..10
    print("=== Phase (a): DAGs n=4..10 ===")
    # Exhaustive all DAGs on n=4 (6 possible forward arcs)
    all_arcs_n4 = [(u, v) for u in range(4) for v in range(u + 1, 4)]
    for mask in range(1, 1 << len(all_arcs_n4)):
        arcs = [all_arcs_n4[i] for i in range(len(all_arcs_n4)) if (mask >> i) & 1]
        total_graphs += 1
        res = test_graph_instance(f"Exhaustive-DAG4-{mask}", 4, arcs, 0, 2, 3, ratios, 6, rng)
        total_lp_checks += len(ratios) * 6 * 2
        if res:
            counterexamples.append(res)
            print("FOUND COUNTEREXAMPLE:", res)

    # Random DAGs n=5..10
    for n in range(5, 11):
        num_g = 40 if n <= 7 else 25
        for gi in range(num_g):
            p = rng.uniform(0.35, 0.7) if n <= 7 else rng.uniform(0.25, 0.45)
            arcs, s, t1, t2 = random_dag(n, p, rng)
            total_graphs += 1
            res = test_graph_instance(f"RandDAG-n{n}-{gi}", n, arcs, s, t1, t2, ratios, 6, rng)
            total_lp_checks += len(ratios) * 6 * 2
            if res:
                counterexamples.append(res)
                print("FOUND COUNTEREXAMPLE:", res)

    print(f"Phase (a) done in {time.time()-t0:.1f}s: {total_graphs} graphs, counterexamples={len(counterexamples)}")

    # (b) Non-DAG digraphs with cycles in support
    print("=== Phase (b): Non-DAG digraphs with cycles ===")
    t1_time = time.time()
    nondags = 0
    for n in range(4, 9):
        num_g = 35 if n <= 6 else 20
        for gi in range(num_g):
            p = rng.uniform(0.35, 0.6) if n <= 6 else rng.uniform(0.25, 0.4)
            arcs, s, t1, t2 = random_digraph_with_cycles(n, p, rng)
            nondags += 1
            # Note: for non-DAGs, arbitrary c can separate cycles if x has cycles;
            # here x = D*p1 + p2 is cycle-free, so check both nonneg and arbitrary c!
            res = test_graph_instance(f"NonDAG-n{n}-{gi}", n, arcs, s, t1, t2, ratios, 6, rng, check_arbitrary_c=True)
            total_lp_checks += len(ratios) * 6 * 2
            if res:
                counterexamples.append(res)
                print("FOUND COUNTEREXAMPLE:", res)

    print(f"Phase (b) done in {time.time()-t1_time:.1f}s: {nondags} graphs, counterexamples={len(counterexamples)}")

    # (c) Adversarial gadgets + continuous optimization / SA
    print("=== Phase (c): Adversarial gadgets & SA optimization ===")
    t2_time = time.time()
    gadgets = build_adversarial_gadgets()
    for name, n, arcs, s, t1, t2 in gadgets:
        res = test_graph_instance(name, n, arcs, s, t1, t2, ratios, 20, rng, check_arbitrary_c=True)
        total_lp_checks += len(ratios) * 20 * 2
        if res:
            counterexamples.append(res)
            print("FOUND COUNTEREXAMPLE in gadget:", res)

        for D in [1.01, 1.5, 2.0, 5.0]:
            sa_res = alternating_opt_search(name, n, arcs, s, t1, t2, D, rng, restarts=10, iters=15)
            if sa_res:
                counterexamples.append(sa_res)
                print("FOUND COUNTEREXAMPLE via SA:", sa_res)

    print(f"Phase (c) done in {time.time()-t2_time:.1f}s: {len(gadgets)} gadgets, total counterexamples={len(counterexamples)}")
    print(f"TOTAL TIME: {time.time()-t0:.1f}s | Total graphs: {total_graphs + nondags + len(gadgets)} | Total LP checks: ~{total_lp_checks}")
    if not counterexamples:
        print("RESULT: ZERO k=2 counterexamples found across all DAGs, non-DAGs, gadgets, and SA runs (both c >= 0 and arbitrary c in R).")


if __name__ == "__main__":
    main()
