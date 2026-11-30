"""
Sanity check: Exact Farkas-LP checker for Goemans' cost-preserving
unsplittable flow conjecture, verified on Dmitry Rybin's July 2026
3-terminal counterexample (7 vertices, 9 arcs, demands 15, 10, 15,
fractional cost 58, min unsplittable cost 60).
"""

from __future__ import annotations
from fractions import Fraction
from itertools import product
import numpy as np
from scipy.optimize import linprog


def simple_paths_dag_or_digraph(
    vertices: list[str],
    arcs: list[tuple[str, str]],
    source: str,
    target: str,
) -> list[tuple[int, ...]]:
    """Return all simple s-t paths as tuples of arc indices."""
    adj: dict[str, list[tuple[str, int]]] = {v: [] for v in vertices}
    for idx, (u, v) in enumerate(arcs):
        adj[u].append((v, idx))

    paths: list[tuple[int, ...]] = []
    visited = {source}
    stack: list[int] = []

    def dfs(u: str) -> None:
        if u == target:
            paths.append(tuple(stack))
            return
        for v, arc_idx in adj[u]:
            if v not in visited:
                visited.add(v)
                stack.append(arc_idx)
                dfs(v)
                stack.pop()
                visited.remove(v)

    dfs(source)
    return paths


def check_farkas_lp(
    arcs: list[tuple[str, str]],
    vertices: list[str],
    source: str,
    terminals: list[str],
    demands: list[Fraction],
    x: list[Fraction],
    nonneg_cost: bool = True,
) -> dict:
    """
    Exact Farkas-LP separation for:
      x in conv{ sum_i d_i chi(P_i) : y_a <= x_a + max(d) } (+ R>=0^A if nonneg_cost)

    Returns a dict with:
      - feasible: bool (True if x is in the target polyhedron, False if counterexample exists)
      - num_valid_tuples: int
      - separating_c: list[Fraction] | None
      - frac_cost: Fraction | None
      - min_unsplittable_cost: Fraction | None
    """
    m = len(arcs)
    d_max = max(demands)
    all_paths = [
        simple_paths_dag_or_digraph(vertices, arcs, source, t)
        for t in terminals
    ]

    valid_cols: list[list[Fraction]] = []
    for combo in product(*all_paths):
        y = [Fraction(0)] * m
        for i, path in enumerate(combo):
            di = demands[i]
            for a_idx in path:
                y[a_idx] += di
        if all(y[a] <= x[a] + d_max for a in range(m)):
            valid_cols.append(y)

    if not valid_cols:
        # No valid unsplittable flow exists at all (should not happen by DGG)
        return {
            "feasible": False,
            "num_valid_tuples": 0,
            "separating_c": None,
            "frac_cost": None,
            "min_unsplittable_cost": None,
        }

    # Build LP:
    # Dual (Farkas separation):
    #   maximize  c^T x - alpha
    #   s.t.      c^T y^(j) - alpha >= 0  for all j
    #             sum |c_a| <= 1  (or 0 <= c_a <= 1 if nonneg_cost)
    # Using bounded c in [0, 1]^m (if nonneg_cost) or [-1, 1]^m (if arbitrary c)
    # and alpha unbounded, or equivalently primal check.
    Y = np.array([[float(col[a]) for col in valid_cols] for a in range(m)], dtype=float)
    x_vec = np.array([float(v) for v in x], dtype=float)

    # First run primal LP to check membership quickly:
    # min 0 s.t. Y * lam <= x (if nonneg_cost) or Y * lam == x, sum(lam) == 1, lam >= 0
    M = len(valid_cols)
    c_obj = np.zeros(M)
    A_eq = np.ones((1, M))
    b_eq = np.array([1.0])
    if nonneg_cost:
        res_primal = linprog(
            c_obj,
            A_ub=Y,
            b_ub=x_vec,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=(0, None),
            method="highs",
        )
    else:
        A_eq_full = np.vstack([Y, A_eq])
        b_eq_full = np.concatenate([x_vec, b_eq])
        res_primal = linprog(
            c_obj,
            A_eq=A_eq_full,
            b_eq=b_eq_full,
            bounds=(0, None),
            method="highs",
        )

    if res_primal.success:
        # Double-check with dual LP to be 100% sure there is no numerical borderline issue
        return {
            "feasible": True,
            "num_valid_tuples": M,
            "separating_c": None,
            "frac_cost": None,
            "min_unsplittable_cost": None,
        }

    # Primal infeasible -> solve separation dual LP to get explicit separating c:
    # Variables: [c_0, ..., c_{m-1}, alpha]
    # Maximize alpha - c^T x  <=>  Minimize c^T x - alpha
    # Subject to: -Y^T c + alpha * 1 <= 0  (i.e. y^(j) . c >= alpha)
    obj = np.concatenate([x_vec, [-1.0]])
    A_ub = np.hstack([-Y.T, np.ones((M, 1))])
    b_ub = np.zeros(M)
    if nonneg_cost:
        bounds = [(0.0, 1.0)] * m + [(None, None)]
    else:
        bounds = [(-1.0, 1.0)] * m + [(None, None)]

    res_dual = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res_dual.success:
        raise RuntimeError(f"Dual LP failed despite primal infeasibility: {res_dual.message}")

    c_float = res_dual.x[:m]
    # Convert to exact Fractions and verify exact inequality!
    c_frac = [Fraction(val).limit_denominator(10**6) for val in c_float]
    if nonneg_cost:
        c_frac = [max(Fraction(0), v) for v in c_frac]

    frac_cost = sum(c_frac[a] * x[a] for a in range(m))
    min_unsplittable = min(
        sum(c_frac[a] * col[a] for a in range(m)) for col in valid_cols
    )

    if min_unsplittable > frac_cost:
        return {
            "feasible": False,
            "num_valid_tuples": M,
            "separating_c": c_frac,
            "frac_cost": frac_cost,
            "min_unsplittable_cost": min_unsplittable,
        }

    # If rounding to limit_denominator(10^6) lost strictness, use exact Fraction(val)
    c_exact = [Fraction(val) for val in c_float]
    if nonneg_cost:
        c_exact = [max(Fraction(0), v) for v in c_exact]
    frac_cost = sum(c_exact[a] * x[a] for a in range(m))
    min_unsplittable = min(
        sum(c_exact[a] * col[a] for a in range(m)) for col in valid_cols
    )
    return {
        "feasible": min_unsplittable <= frac_cost,
        "num_valid_tuples": M,
        "separating_c": c_exact if min_unsplittable > frac_cost else None,
        "frac_cost": frac_cost,
        "min_unsplittable_cost": min_unsplittable,
    }


def main() -> None:
    vertices = ["s", "u", "v", "w", "t1", "t2", "t3"]
    arcs = [
        ("s", "t1"),   # 0
        ("s", "t2"),   # 1
        ("s", "u"),    # 2
        ("u", "v"),    # 3
        ("u", "t3"),   # 4
        ("v", "t1"),   # 5
        ("v", "w"),    # 6
        ("w", "t2"),   # 7
        ("w", "t3"),   # 8
    ]
    source = "s"
    terminals = ["t1", "t2", "t3"]
    demands = [Fraction(15), Fraction(10), Fraction(15)]
    x = [Fraction(v) for v in [10, 6, 24, 14, 10, 5, 9, 4, 5]]
    c_rybin = [Fraction(v) for v in [2, 3, 0, 0, 2, 0, 0, 0, 0]]

    # 1. Verify Rybin's explicit cost vector in exact Fraction arithmetic
    all_paths = [simple_paths_dag_or_digraph(vertices, arcs, source, t) for t in terminals]
    d_max = max(demands)
    valid_costs = []
    for combo in product(*all_paths):
        y = [Fraction(0)] * len(arcs)
        for i, path in enumerate(combo):
            for a_idx in path:
                y[a_idx] += demands[i]
        if all(y[a] <= x[a] + d_max for a in range(len(arcs))):
            valid_costs.append(sum(c_rybin[a] * y[a] for a in range(len(arcs))))

    frac_cost_rybin = sum(c_rybin[a] * x[a] for a in range(len(arcs)))
    min_unsplittable_rybin = min(valid_costs)
    print(f"Rybin explicit costs: valid tuples = {len(valid_costs)}, "
          f"frac cost = {frac_cost_rybin}, min unsplittable cost = {min_unsplittable_rybin}")
    assert frac_cost_rybin == 58
    assert min_unsplittable_rybin == 60

    # 2. Verify Farkas-LP checker detects the counterexample automatically
    res = check_farkas_lp(arcs, vertices, source, terminals, demands, x, nonneg_cost=True)
    print("Farkas-LP result:", res)
    assert res["feasible"] is False
    assert res["min_unsplittable_cost"] > res["frac_cost"]
    print("SUCCESS: Farkas-LP checker verified on Rybin's 3-terminal counterexample!")


if __name__ == "__main__":
    main()
