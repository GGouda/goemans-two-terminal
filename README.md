# Two-Terminal Goemans Cost-Preserving Unsplittable Flow Conjecture (Lean 4 Proof)

A complete, standalone Lean 4 proof (zero `sorry`, zero `native_decide`, zero Mathlib dependencies) settling the **two-terminal ($k = 2$) case** of Goemans' Cost-Preserving Unsplittable Flow Conjecture.

## Summary of Results

| Variant | Status | Details |
|---|---|---|
| **$k = 2$, nonnegative costs ($c \ge 0$), all finite digraphs** | **TRUE** | Proved in [proof/analysis.md](proof/analysis.md) and formalized in [lean/GoemansTwoTerminal/Main.lean](lean/GoemansTwoTerminal/Main.lean) |
| **$k = 2$, arbitrary real costs ($c \in \mathbb{R}^A$), DAGs** | **TRUE** | Equivalent to $c \ge 0$ via topological vertex potentials |
| **$k = 2$, arbitrary real costs ($c \in \mathbb{R}^A$), general digraphs** | **FALSE** | Counterexample on `K33-digraph` ($n=6$, $13$ arcs, $D=101/100$, strict gap $6588/30295 > 0$) |

Together with Rybin's July 2026 3-terminal counterexample, this pins down $k = 3$ as the **exact minimum** number of terminals where Goemans' cost-preserving conjecture fails.

## Theorem Statement (`TwoTerminalConjecture`)

From [`lean/GoemansTwoTerminal/Defs.lean`](lean/GoemansTwoTerminal/Defs.lean):

```lean
def TwoTerminalConjecture : Prop :=
  ∀ (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (d₁ d₂ : Rat) (c x : Fin G.numArcs → Rat),
    0 < d₁ →
    0 < d₂ →
    (∀ a, 0 ≤ c a) →
    IsFractionalFlow G s t₁ t₂ d₁ d₂ x →
    ∃ P₁ P₂, IsValidUnsplittableSolution G s t₁ t₂ d₁ d₂ c x P₁ P₂
```

That is, for any finite directed multigraph $G = (V, A)$, source $s$, terminals $t_1, t_2$, demands $d_1, d_2 > 0$, nonnegative arc costs $c \ge 0$, and fractional flow $x \ge 0$ satisfying flow conservation, there exist simple directed paths $P_1$ ($s \to t_1$) and $P_2$ ($s \to t_2$) such that $y := d_1 \chi(P_1) + d_2 \chi(P_2)$ satisfies:
1. **Congestion bound:** $y_a \le x_a + \max(d_1, d_2)$ for all $a \in A$, and
2. **Cost preservation:** $\sum_{a \in A} c_a y_a \le \sum_{a \in A} c_a x_a$.

## Proof Overview

1. **Normalize & Symmetry:** WLOG $d_1 \ge d_2 > 0$. Set $D = d_1/d_2 = k + \theta$ ($k \in \mathbb{Z}_{\ge 1}$, $\theta \in [0, 1)$), $f_0 = x/d_2$, $H = \{a : f_{0,a} \ge 1\}$, $L = A \setminus H$.
2. **Optimal Forest-Supported Extreme Point $f^*$:** Minimize $c^T f$ over $\mathcal{F}_D(L)$ ($f \ge 0$, $f_a \le 1$ on $L$, demands $(D, 1)$). Canceling undirected cycles in the free-arc set $F(f) = \{a : 0 < f_a < u_a\}$ reduces any feasible flow to a forest-supported basic feasible flow; taking the minimum over the finite set of forest-supported basic feasible flows yields a global optimum $f^*$ with $F(f^*)$ acyclic.
3. **Bellman–Ford Residual Potentials $\pi$:** Since $f^*$ has no negative-cost residual cycles, Bellman–Ford gives potentials $\pi$ with $c^\pi_a = 0$ on $F(f^*)$ and $c^\pi_a \le 0$ on $\operatorname{supp}(f^*)$.
4. **Forest Rounding & Path Extraction:** When $\theta > 0$, $s$ and $t_1$ lie in the same tree of $F(f^*)$ along a unique path $\Pi$. By forest integrality, $y^{(k)} = f^* - \theta \chi(\Pi)$ is a nonnegative integer $(k, 1)$-flow with $y^{(k)}_a \le 1$ on $L$, $\operatorname{supp}(y^{(k)}) \subseteq \operatorname{supp}(f^*)$, and $(c^\pi)^T y^{(k)} = (c^\pi)^T f^*$. Decomposing $y^{(k)}$ into $k$ simple $s$-$t_1$ paths $Q_1, \dots, Q_k$, one simple $s$-$t_2$ path $P_2$, and a nonnegative circulation $m_{\mathrm{rem}}$ (with $(c^\pi)^T m_{\mathrm{rem}} = c^T m_{\mathrm{rem}} \ge 0$), and picking $P_1 = \arg\min_i c^\pi(Q_i)$ yields $D c^\pi(P_1) + c^\pi(P_2) \le (c^\pi)^T f^*$, hence $D c(P_1) + c(P_2) \le c^T f_0$.

## Repository Structure

- `lean/` — Standalone Lean 4 (`v4.36.0`) formalization:
  - `GoemansTwoTerminal/Defs.lean` — Core definitions and `TwoTerminalConjecture`
  - `GoemansTwoTerminal/RatUtils.lean` — Rational arithmetic helpers
  - `GoemansTwoTerminal/BasicFlow.lean` — Normalization, symmetry, degenerate terminal cases, potential shift
  - `GoemansTwoTerminal/Forest.lean` — Undirected forest structure, cycle-canceling, finite-BFS global optimum, forest integrality
  - `GoemansTwoTerminal/BellmanFord.lean` — Residual graph Bellman–Ford potentials
  - `GoemansTwoTerminal/Main.lean` — Rounding, Nat-flow path extraction, and `two_terminal_goemans_conjecture`
  - `GoemansTwoTerminal/CheckAxioms.lean` — `#print axioms` verification
- `proof/analysis.md` — Full mathematical proof and analysis
- `scripts/` — Python Farkas-LP search scripts (`sanity_rybin.py`, `probe_k2.py`, `deep_probe_k2.py`)

## Reproduction & Verification

```bash
cd lean
lake build
lake env lean GoemansTwoTerminal/CheckAxioms.lean
```

Expected output of `CheckAxioms.lean`:
```text
'GoemansTwoTerminal.two_terminal_goemans_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Contributors

- **Ahmed Gouda** — Project lead & direction
- **Gemini** — AI research, proof discovery, and Lean 4 formalization contributor
