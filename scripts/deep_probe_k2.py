"""
Deep targeted search for a k=2 counterexample with c >= 0 using
alternating LP over (H, c) and fractional flow x = D*p1 + p2.

Given a subset H subset A (and L = A \\ H) and cost c >= 0:
  Minimize  c^T (D*p1 + p2)
  s.t.      p1 is a unit s-t1 flow, p2 is a unit s-t2 flow
            D*p1_a + p2_a >= 1        for a in H
            D*p1_a + p2_a <= 1 - eps  for a in L
Then compare c^T x* against min_{(P1,P2): P1 cap P2 subset H} c^T (D*chi(P1)+chi(P2)).
Alternate c <- Farkas-LP(x*) and x* <- Flow-LP(H, c).
"""

from __future__ import annotations
import random
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from probe_k2 import (
    find_simple_paths,
    check_instance_lp,
    exact_verify_k2,
    build_adversarial_gadgets,
    random_dag,
    random_digraph_with_cycles,
)


def solve_min_cost_flow_for_H(
    n: int,
    arcs: list[tuple[int, int]],
    s: int,
    t1: int,
    t2: int,
    D: float,
    H_mask: np.ndarray,
    c: np.ndarray,
    eps: float = 1e-4,
) -> np.ndarray | None:
    """
    Solve LP for (p1, p2) minimizing c^T(D*p1 + p2) subject to:
      flow conservation for p1 (unit s->t1) and p2 (unit s->t2),
      D*p1 + p2 >= 1 on H, D*p1 + p2 <= 1 - eps on L.
    Returns x = D*p1 + p2 if feasible, else None.
    """
    m = len(arcs)
    # Variables: [p1_0..p1_{m-1}, p2_0..p2_{m-1}]
    obj = np.concatenate([D * c, c])

    # Flow conservation: A_flow * p = b
    N = np.zeros((n, m), dtype=float)
    for a, (u, v) in enumerate(arcs):
        N[u, a] += 1.0
        N[v, a] -= 1.0

    b1 = np.zeros(n, dtype=float)
    b1[s] = 1.0
    b1[t1] = -1.0

    b2 = np.zeros(n, dtype=float)
    b2[s] = 1.0
    b2[t2] = -1.0

    A_eq = np.block([
        [N, np.zeros((n, m))],
        [np.zeros((n, m)), N],
    ])
    b_eq = np.concatenate([b1, b2])

    # Inequality constraints for H and L
    A_ub_rows = []
    b_ub_vals = []
    for a in range(m):
        row = np.zeros(2 * m, dtype=float)
        if H_mask[a]:
            # -(D*p1_a + p2_a) <= -1
            row[a] = -D
            row[m + a] = -1.0
            A_ub_rows.append(row)
            b_ub_vals.append(-1.0)
        else:
            # D*p1_a + p2_a <= 1 - eps
            row[a] = D
            row[m + a] = 1.0
            A_ub_rows.append(row)
            b_ub_vals.append(1.0 - eps)

    A_ub = np.array(A_ub_rows)
    b_ub = np.array(b_ub_vals)

    res = linprog(
        obj,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs",
    )
    if not res.success:
        return None
    p1 = res.x[:m]
    p2 = res.x[m:]
    return D * p1 + p2


def deep_search_graph(
    name: str,
    n: int,
    arcs: list[tuple[int, int]],
    s: int,
    t1: int,
    t2: int,
    ratios: list[float],
    rng: random.Random,
    num_trials: int = 25,
) -> dict | None:
    p1_list = find_simple_paths(n, arcs, s, t1, max_paths=150)
    p2_list = find_simple_paths(n, arcs, s, t2, max_paths=150)
    if not p1_list or not p2_list:
        return None
    m = len(arcs)

    for D in ratios:
        for _ in range(num_trials):
            # Pick a random H mask (bias toward small H so more conflicts occur)
            prob_h = rng.uniform(0.15, 0.65)
            H_mask = np.array([rng.random() < prob_h for _ in range(m)], dtype=bool)
            c = np.array([rng.choice([0.0, 0.0, 1.0, 2.0, 3.0]) for _ in range(m)], dtype=float)
            if c.sum() == 0:
                c[rng.randrange(m)] = 1.0

            for _step in range(5):
                x = solve_min_cost_flow_for_H(n, arcs, s, t1, t2, D, H_mask, c)
                if x is None:
                    break
                feas, c_sep, gap = check_instance_lp(arcs, p1_list, p2_list, D, x, nonneg_cost=True)
                if not feas and c_sep is not None:
                    x_frac = [Fraction(v).limit_denominator(10**6) for v in x]
                    c_frac = [max(Fraction(0), Fraction(v).limit_denominator(10**6)) for v in c_sep]
                    ver = exact_verify_k2(n, arcs, s, t1, t2, Fraction(str(D)), x_frac, c_frac)
                    if ver["is_counterexample"]:
                        return {"name": name, "D": D, "x": x_frac, "c": c_frac, "verify": ver}
                # Update c from Farkas dual or random perturbation
                if c_sep is not None:
                    c = np.maximum(0.0, c_sep)
                else:
                    break
    return None


def main() -> None:
    t0 = time.time()
    rng = random.Random(424242)
    ratios = [1.01, 1.5, 2.0, 3.0, 5.0, 10.0, 50.0]

    checked = 0
    # 1. Gadgets
    for name, n, arcs, s, t1, t2 in build_adversarial_gadgets():
        checked += 1
        res = deep_search_graph(name, n, arcs, s, t1, t2, ratios, rng, num_trials=40)
        if res:
            print("FOUND k=2 c>=0 COUNTEREXAMPLE:", res)
            return

    # 2. Random DAGs n=5..9
    for n in range(5, 10):
        for gi in range(30):
            arcs, s, t1, t2 = random_dag(n, rng.uniform(0.35, 0.65), rng)
            checked += 1
            res = deep_search_graph(f"DeepDAG-n{n}-{gi}", n, arcs, s, t1, t2, ratios, rng, num_trials=20)
            if res:
                print("FOUND k=2 c>=0 COUNTEREXAMPLE:", res)
                return

    # 3. Random non-DAGs n=5..8
    for n in range(5, 9):
        for gi in range(25):
            arcs, s, t1, t2 = random_digraph_with_cycles(n, rng.uniform(0.35, 0.55), rng)
            checked += 1
            res = deep_search_graph(f"DeepNonDAG-n{n}-{gi}", n, arcs, s, t1, t2, ratios, rng, num_trials=20)
            if res:
                print("FOUND k=2 c>=0 COUNTEREXAMPLE:", res)
                return

    print(f"Deep alternating-LP search complete in {time.time()-t0:.1f}s: {checked} graphs, ZERO k=2 c>=0 counterexamples found.")


if __name__ == "__main__":
    main()
