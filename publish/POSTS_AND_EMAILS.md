# Publishing Drafts & Commands (Awaiting Approval)

---

## 1. GitHub Push Command (`gh` is authenticated as `GGouda`)

Run from `d:\Antigravity\Projects\goemans-two-terminal`:
```powershell
gh repo create GGouda/goemans-two-terminal --public --source=. --remote=origin --push --description "Complete Lean 4 proof of the Two-Terminal Goemans Cost-Preserving Unsplittable Flow Conjecture (k=2)"
```

---

## 2. Zenodo Upload Metadata (after GitHub tag `v1.0.0`)

- **Title:** Lean 4 Formalization and Proof of the Two-Terminal Goemans Cost-Preserving Unsplittable Flow Conjecture
- **Upload type:** Software / Publication
- **License:** MIT
- **Keywords:** `unsplittable flow`, `Goemans conjecture`, `combinatorial optimization`, `Lean 4`, `formal verification`
- **Description:**
  > We settle the two-terminal ($k=2$) case of Goemans' Cost-Preserving Unsplittable Flow Conjecture, proving it holds for all finite directed multigraphs with nonnegative arc costs $c \ge 0$ (and for arbitrary real costs on DAGs, while failing for arbitrary real costs on general digraphs). Together with Rybin's July 2026 3-terminal counterexample, this establishes $k=3$ as the exact minimum number of terminals where the conjecture fails. Includes a standalone Lean 4.36.0 proof (`0` sorry, `0` native_decide, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## 3. Lean Zulip Post (`#announce` or `#maths`)

**Topic:** `Two-Terminal Goemans Cost-Preserving Unsplittable Flow Conjecture (k=2) proved in standalone Lean 4`

> Hi everyone!
>
> Following the July 2026 disproof of Goemans' Cost-Preserving Unsplittable Flow Conjecture for $k=3$ terminals (Rybin), the $k=2$ (two-terminal) case remained open. We proved that **$k=2$ is TRUE** for all finite directed multigraphs with nonnegative costs $c \ge 0$ (pinning down $k=3$ as the exact threshold), and formalized the complete proof in **standalone Lean 4.36.0** (no Mathlib, zero `sorry`, zero `native_decide`):
>
> - Repo: `https://github.com/GGouda/goemans-two-terminal`
> - Statement (`Defs.lean`): `TwoTerminalConjecture` over exact `Rat` flows and simple paths (`IsSimplePath`).
> - Proof outline: finite-BFS forest extreme point $f^*$, Bellman–Ford residual potentials $\pi$ on $G_{f^*}$, forest integrality rounding $y^{(k)} = f^* - \theta \chi(\Pi)$, and `Nat`-flow path extraction.
> - Verified via `lake build` and `CheckAxioms.lean` (`[propext, Classical.choice, Quot.sound]`).
>
> Feedback on the formalization or definitions is very welcome!

---

## 4. arXiv Submission (`cs.DS`, cross-list `math.OC`)

- **Source:** `paper/two_terminal_goemans.tex` (update `\author{...}` before compiling/uploading).
- **Title:** The Two-Terminal Case of Goemans' Cost-Preserving Unsplittable Flow Conjecture
- **Categories:** Primary `cs.DS` (Data Structures and Algorithms), Secondary `math.OC` (Optimization and Control).

---

## 5. Email Drafts (for Gmail)

> **Note:** No Gmail plugin is currently installed in this environment. Once you approve these drafts and push the GitHub repo, we can send them via a Gmail plugin or the browser.

### Email A — Michel Goemans / Martin Skutella
**To:** `goemans@mit.edu`, `martin.skutella@tu-berlin.de`
**Subject:** Two-terminal ($k=2$) case of the unsplittable-flow cost conjecture (proof + Lean 4 formalization)

> Dear Professors Goemans and Skutella,
>
> Following the recent July 2026 counterexample for $k=3$ terminals to the cost-preserving unsplittable flow conjecture, I wanted to share a short proof settling the **$k=2$ (two-terminal) case** in the affirmative for all finite directed graphs with nonnegative costs $c \ge 0$ (together with a full standalone Lean 4 formalization):
>
> - GitHub repository & LaTeX note: https://github.com/GGouda/goemans-two-terminal
>
> In brief, normalizing by $d_2$, taking an optimal forest-supported basic feasible flow $f^*$ in the single-commodity polytope with capacity $1$ on $L = \{a : x_a < d_2\}$ and $\infty$ on $H$, and computing residual Bellman–Ford potentials $\pi$, all fractionality of $f^*$ lies on a single $s$--$t_1$ tree path $\Pi$ of zero reduced cost. Rounding $f^* - \theta \chi(\Pi)$ gives an integer $(k, 1)$-flow with $c^\pi \le 0$ on its support, from which two compatible simple paths $(P_1, P_2)$ with $D c(P_1) + c(P_2) \le c^T f_0$ follow immediately.
>
> Together with the $k=3$ counterexample, this shows $k=3$ is the exact minimum number of terminals where the conjecture fails. Any feedback or comments would be greatly appreciated.
>
> Best regards,
> Ahmed Gouda (with Gemini as AI research & Lean 4 formalization contributor)

### Email B — Dmitry Rybin
**To:** *(look up current address from July 2026 paper / Zenodo)*
**Subject:** Settling the $k=2$ case of Goemans' unsplittable-flow cost conjecture (Lean 4)

> Hi Dmitry,
>
> Congrats on the $k=3$ counterexample to Goemans' conjecture! In the follow-up notes, the two-terminal ($k=2$) case was left open—I wanted to share a short elementary proof that **$k=2$ actually holds** for all finite digraphs with $c \ge 0$ (so $k=3$ is minimal), along with a standalone Lean 4 formalization:
>
> - Repo & writeup: https://github.com/GGouda/goemans-two-terminal
>
> Let me know if you have any comments!
>
> Best,
> Ahmed Gouda (with Gemini as AI research & Lean 4 formalization contributor)
