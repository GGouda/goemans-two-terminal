Dear Professors Goemans and Skutella,

Following the recent July 2026 counterexample for $k=3$ terminals to the cost-preserving unsplittable flow conjecture, I wanted to share a short proof settling the **$k=2$ (two-terminal) case** in the affirmative for all finite directed graphs with nonnegative costs $c \ge 0$, together with a full standalone Lean 4 formalization (with research, proof discovery, and Lean 4 formalization contributions by Gemini):

- GitHub repository & LaTeX note: https://github.com/GGouda/goemans-two-terminal

In brief, normalizing by $d_2$, taking an optimal forest-supported basic feasible flow $f^*$ in the single-commodity polytope with capacity $1$ on $L = \{a : x_a < d_2\}$ and $\infty$ on $H$, and computing residual Bellman–Ford potentials $\pi$, all fractionality of $f^*$ lies on a single $s$--$t_1$ tree path $\Pi$ of zero reduced cost. Rounding $f^* - \theta \chi(\Pi)$ gives an integer $(k, 1)$-flow with $c^\pi \le 0$ on its support, from which two compatible simple paths $(P_1, P_2)$ with $D c(P_1) + c(P_2) \le c^T f_0$ follow immediately.

Together with the $k=3$ counterexample, this shows $k=3$ is the exact minimum number of terminals where the conjecture fails. Any feedback or comments would be greatly appreciated.

Best regards,
Ahmed Gouda
(with Gemini as research contributor)