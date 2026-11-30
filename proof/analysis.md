# Settling the Two-Terminal Goemans Cost-Preserving Unsplittable Flow Conjecture ($k=2$)

## 1. Main Results

Let $G = (V, A)$ be a finite directed graph (allowing parallel arcs, self-loops, and directed cycles), with source $s \in V$, terminals $t_1, t_2 \in V$, demands $d_1 \ge d_2 > 0$, arc costs $c \in \mathbb{R}^A$, and a fractional flow $x \in \mathbb{R}_{\ge 0}^A$ satisfying flow conservation with net demands $(d_1, d_2)$ at $(t_1, t_2)$ and net supply $d_1 + d_2$ at $s$ (summed if any of $s, t_1, t_2$ coincide).

We settle all variants of the $k=2$ conjecture:

1. **Nonnegative costs ($c \ge 0$), all finite digraphs (acyclic or general):** **TRUE.** There always exist simple paths $P_1$ ($s \to t_1$) and $P_2$ ($s \to t_2$) such that $y := d_1 \chi(P_1) + d_2 \chi(P_2)$ satisfies:
   - **Congestion bound:** $y_a \le x_a + d_1$ for all $a \in A$ (equivalently, $P_1 \cap P_2 \subseteq H := \{a \in A : x_a \ge d_2\}$).
   - **Cost bound:** $\sum_{a \in A} c_a y_a \le \sum_{a \in A} c_a x_a$.

2. **Arbitrary real costs ($c \in \mathbb{R}^A$) on DAGs:** **TRUE.** On any DAG, topological vertex potentials shift any $c \in \mathbb{R}^A$ to an equivalent $c' \ge 0$, reducing to (1).

3. **Arbitrary real costs ($c \in \mathbb{R}^A$) on general digraphs:** **FALSE.** Even when $x$ is restricted to a convex combination of simple paths (no cycles in $x$ itself), `@search-probe` found an exact counterexample on `K33-digraph` ($n=6, m=13, D = 101/100$) with strict gap $6588/30295 > 0$. (Additionally, if $x$ may contain negative-cost cycles, even $k=1$ fails.)

---

## 2. Complete Proof for $c \ge 0$ (All Finite Digraphs)

### 2.1 Normalization and Edge Cases

Normalize by $d_2 > 0$: set $D := d_1 / d_2 \ge 1$ and $f_0 := x / d_2 \in \mathbb{R}_{\ge 0}^A$. Then $f_0$ satisfies flow conservation for demands $(D, 1)$ at $(t_1, t_2)$ and supply $D + 1$ at $s$. Let
$$H := \{a \in A : f_{0,a} \ge 1\}, \qquad L := A \setminus H = \{a \in A : f_{0,a} < 1\}.$$
For any simple $s$-$t_1$ path $P_1$ and simple $s$-$t_2$ path $P_2$, the congestion bound $y_a \le x_a + d_1$ holds for all $a \in A$ if and only if $P_1 \cap P_2 \subseteq H$ (since $d_1 + d_2 \le x_a + d_1 \iff x_a \ge d_2 \iff a \in H$, while for $a \notin P_1 \cap P_2$ we have $y_a \le d_1 \le x_a + d_1$). The cost bound is equivalent to $D c(P_1) + c(P_2) \le c^T f_0$.

**Degenerate terminal cases:**
- If $s = t_1$: take $P_1 = \emptyset$ (cost $0$), so $P_1 \cap P_2 = \emptyset \subseteq H$. Since $f_0$ has net demand $1$ at $t_2$ (or $0$ if $s = t_1 = t_2$), $f_0$ contains a unit $s$-$t_2$ flow (or $P_2 = \emptyset$ if $s = t_2$), and since $c \ge 0$, the minimum-cost simple $s$-$t_2$ path $P_2$ in $\operatorname{supp}(f_0)$ satisfies $c(P_2) \le c^T f_0$.
- If $s = t_2$: symmetrically, take $P_2 = \emptyset$ and $P_1$ the minimum-cost simple $s$-$t_1$ path in $\operatorname{supp}(f_0)$, giving $D c(P_1) \le c^T f_0$.

Henceforth assume $s \ne t_1$ and $s \ne t_2$. (Note: $t_1 = t_2$ is allowed below, though it also has a direct 5-line proof via $\frac{2}{D+1} f_0$.)

### 2.2 The Single-Commodity Flow Polytope $\mathcal{F}_D(L)$

Define capacities $u_a := 1$ for $a \in L$ and $u_a := +\infty$ for $a \in H$, and consider the single-commodity flow polytope:
$$\mathcal{F}_D(L) := \left\{ f \in \mathbb{R}_{\ge 0}^A : \sum_{a \in \delta^+(v)} f_a - \sum_{a \in \delta^-(v)} f_a = b_v \ \forall v \in V,\ \text{and } f_a \le 1 \ \forall a \in L \right\},$$
where $b_s = D + 1$, $b_{t_1} = -D$, $b_{t_2} = -1$ (if $t_1 = t_2$, $b_{t_1} = -(D+1)$), and $b_v = 0$ otherwise.

1. **Feasibility:** $f_0 \in \mathcal{F}_D(L)$, since $f_{0,a} < 1$ for all $a \in L$.
2. **Existence of an optimal extreme point:** Since $f \ge 0$ for all $f \in \mathcal{F}_D(L)$, $\mathcal{F}_D(L)$ is a pointed polyhedron. Since $c \ge 0$, the objective $c^T f$ is bounded below by $0$ on $\mathcal{F}_D(L)$. Therefore, $\min \{ c^T f : f \in \mathcal{F}_D(L) \}$ attains its minimum at an **extreme point** (vertex) $f^* \in \mathcal{F}_D(L)$, which satisfies $c^T f^* \le c^T f_0$.

### 2.3 Reduced Costs via Residual Shortest-Path Potentials (or LP Duality)

In the residual graph $G_{f^*}$ of $f^*$:
- For every $a = (u, v) \in A$ with $f^*_a < u_a$, include forward residual arc $(u, v)$ of cost $c_a$.
- For every $a = (u, v) \in A$ with $f^*_a > 0$, include backward residual arc $(v, u)$ of cost $-c_a$.

By optimality of $f^*$, $G_{f^*}$ contains no negative-cost directed cycle. Adding a virtual super-source $s_0$ with $0$-cost arcs $(s_0, v)$ for all $v \in V$, let $\pi(v)$ be the shortest-path distance from $s_0$ to $v$ in $G_{f^*}$. Define the reduced cost for $a = (u, v) \in A$:
$$c^\pi_{uv} := c_{uv} + \pi(u) - \pi(v).$$
By the triangle inequality in $G_{f^*}$:
- If $f^*_a < u_a$: $\pi(v) \le \pi(u) + c_{uv} \implies c^\pi_a \ge 0$.
- If $f^*_a > 0$: $\pi(u) \le \pi(v) - c_{uv} \implies c^\pi_a \le 0$.

Consequently:
- On $F := \{a \in A : 0 < f^*_a < u_a\}$, we have **$c^\pi_a = 0$**.
- On $\operatorname{supp}(f^*) = \{a \in A : f^*_a > 0\}$, we have **$c^\pi_a \le 0$**.

Moreover, for any flow $f$ with net supply/demand vector $b$ (including $f^*$ and $D \chi(P_1) + \chi(P_2)$):
$$(c^\pi)^T f = c^T f + D(\pi(s) - \pi(t_1)) + (\pi(s) - \pi(t_2)),$$
so shifting $c \to c^\pi$ shifts both $D c(P_1) + c(P_2)$ and $c^T f^*$ by the exact same constant.

### 2.4 Extreme-Point Forest Structure and Integer Rounding to $y^{(k)}$

Write $D = k + \theta$ with $k = \lfloor D \rfloor \in \mathbb{Z}_{\ge 1}$ and $\theta \in [0, 1)$.

- **Case $\theta = 0$ ($D = k \in \mathbb{Z}_{\ge 1}$):** Set $y^{(k)} := f^*$.
- **Case $\theta \in (0, 1)$:**
  1. **Forest property:** $F = \{a \in A : 0 < f^*_a < u_a\}$ contains no undirected cycle $C$ (otherwise $f^* \pm \epsilon \chi(C) \in \mathcal{F}_D(L)$ for small $\epsilon > 0$, contradicting that $f^*$ is an extreme point). Thus $F$ is a forest.
  2. **Integrality outside $F$:** Every arc $a \in A \setminus F$ has $f^*_a \in \{0, 1\}$ (specifically $0$ if $a \in H$, and $0$ or $1$ if $a \in L$).
  3. **Unique fractional path $\Pi$:** Subtracting $f^*|_{A \setminus F}$ from $f^*$ leaves a flow on $F$ whose net supply/demand at every vertex $v \notin \{s, t_1\}$ is an integer, while the net demand at $t_1$ is $\equiv \theta \pmod 1$ (if $t_1 = t_2$, net demand is $k + 1 + \theta \equiv \theta \pmod 1$). Since the sum of net demands in any component of $F$ is $0$ and $\theta \notin \mathbb{Z}$, $s$ and $t_1$ must lie in the same tree component of $F$. Let $\Pi$ be the unique undirected simple path in $F$ from $s$ to $t_1$, oriented from $s$ to $t_1$, with incidence vector $\chi(\Pi) \in \{-1, 0, +1\}^A$.
  4. **Mod-$1$ values on $F$:** Removing any edge $a \in F \setminus \Pi$ leaves $s$ and $t_1$ in the same component, so $f^*_a \in \mathbb{Z}$. Removing any edge $a \in \Pi$ separates $s$ and $t_1$, so $f^*_a \equiv \theta \pmod 1$ on forward arcs of $\Pi$ and $f^*_a \equiv 1 - \theta \pmod 1$ on backward arcs of $\Pi$. Since $f^*_a > 0$ on $F$ and $\theta \in (0, 1)$, forward arcs of $\Pi$ have $f^*_a \ge \theta$ (with $f^*_a = \theta$ on $L \cap \Pi$), and backward arcs of $\Pi$ have $f^*_a \ge 1 - \theta$ (with $f^*_a = 1 - \theta$ on $L \cap \Pi$).
  5. **Rounding to $y^{(k)}$:** Define
     $$y^{(k)} := f^* - \theta \chi(\Pi).$$
     Then:
     - $y^{(k)} \in \mathbb{Z}_{\ge 0}^A$ (on forward arcs of $\Pi$, $f^*_a - \theta \ge 0$ and $\in \mathbb{Z}$; on backward arcs of $\Pi$, $f^*_a + \theta \ge 1$ and $\in \mathbb{Z}$; outside $\Pi$, $f^*_a \in \mathbb{Z}_{\ge 0}$).
     - On $L$: $y^{(k)}_a \in \{0, 1\}$ for all $a \in L$ (forward arcs of $\Pi \cap L$ drop from $\theta$ to $0$; backward arcs of $\Pi \cap L$ rise from $1-\theta$ to $1$; arcs outside $\Pi$ are unchanged).
     - $y^{(k)}$ satisfies flow conservation for integer demands $(k, 1)$ at $(t_1, t_2)$ and supply $k + 1$ at $s$.
     - $\operatorname{supp}(y^{(k)}) \subseteq \operatorname{supp}(f^*)$, so $c^\pi_a \le 0$ for every $a \in \operatorname{supp}(y^{(k)})$.
     - Since $\Pi \subseteq F$ and $c^\pi_a = 0$ on $F$, we have $c^\pi(\Pi) = 0$, hence:
       $$(c^\pi)^T y^{(k)} = (c^\pi)^T f^* - \theta c^\pi(\Pi) = (c^\pi)^T f^*.$$

### 2.5 Cycle Stripping and Path Extraction

For any directed cycle $C$ in $\operatorname{supp}(y^{(k)})$, we have $c^\pi(C) = c(C) \ge 0$; since $c^\pi_a \le 0$ on $\operatorname{supp}(y^{(k)})$, we must have $c^\pi(C) = 0$. Iteratively subtracting all directed cycles from $y^{(k)}$ yields an acyclic integral $(k, 1)$-flow $\tilde{y}$ with $\tilde{y}_a \in \{0, 1\}$ on $L$, $\operatorname{supp}(\tilde{y}) \subseteq \operatorname{supp}(f^*)$, and $(c^\pi)^T \tilde{y} = (c^\pi)^T f^*$.

Decompose $\tilde{y}$ into $k$ simple $s$-$t_1$ paths $Q_1, \dots, Q_k$ and one simple $s$-$t_2$ path $P_2$:
$$\tilde{y} = \sum_{i=1}^k \chi(Q_i) + \chi(P_2).$$
Since $\tilde{y}_a \le 1$ on $L$, we have $Q_i \cap P_2 \subseteq H$ for every $i \in \{1, \dots, k\}$. Moreover, since every arc $a \in Q_i$ lies in $\operatorname{supp}(\tilde{y}) \subseteq \operatorname{supp}(f^*)$, we have $c^\pi_a \le 0$ on $Q_i$, so **$c^\pi(Q_i) \le 0$ for all $i = 1, \dots, k$**.

Choose $P_1 := Q_{i^*}$ minimizing $c^\pi(Q_i)$ over $i \in \{1, \dots, k\}$. Then $P_1 \cap P_2 \subseteq H$, $c^\pi(P_1) \le 0$, and since $\theta \ge 0$:
$$D c^\pi(P_1) + c^\pi(P_2) = (k + \theta) c^\pi(P_1) + c^\pi(P_2) \le k c^\pi(P_1) + c^\pi(P_2) \le \sum_{i=1}^k c^\pi(Q_i) + c^\pi(P_2) = (c^\pi)^T \tilde{y} = (c^\pi)^T f^*.$$
Shifting back from $c^\pi$ to $c$ gives:
$$D c(P_1) + c(P_2) \le c^T f^* \le c^T f_0 = D c^T p_1 + c^T p_2.$$
$\blacksquare$

---

## 3. Arbitrary Real Costs ($c \in \mathbb{R}^A$)

### 3.1 DAGs: Holds for All $c \in \mathbb{R}^A$
If $G$ is a DAG, fix a topological ordering $v_1, \dots, v_n$ (every arc $(v_i, v_j)$ has $i < j$) and set $\phi(v_i) := -M \cdot i$ with $M := \max_{a \in A} |c_a| + 1$. Then $c'_{v_i v_j} := c_{v_i v_j} + \phi(v_i) - \phi(v_j) = c_{v_i v_j} + M(j - i) > 0$ for all $(v_i, v_j) \in A$, while $c'^T f - c^T f = (D+1)\phi(s) - D\phi(t_1) - \phi(t_2)$ is constant over all flows of demands $(D, 1)$. Applying Section 2 to $c' > 0$ yields the result for $c$.

### 3.2 General Digraphs: Fails for Arbitrary $c \in \mathbb{R}^A$
Even when $x$ is a convex combination of simple paths (no cycles in $x$), the conjecture fails for arbitrary $c \in \mathbb{R}^A$ on general digraphs. In particular, `@search-probe` verified an exact counterexample on `K33-digraph` ($n=6$, $13$ arcs, $s=0, t_1=1, t_2=2$, $D=101/100$) where all $24$ valid $(P_1, P_2)$ pairs have cost $\ge -301/50$ while the fractional cost is $-1889639/302950$ (strict gap $6588/30295 > 0$). Thus $c \ge 0$ (or acyclicity of $G$) is strictly necessary.

---

## 4. Why $k=2$ Succeeds Where $k=3$ Fails (and Why Cut-Weaving Ties)

- **Why cut-weaving gadgets never break $k=2$:** In an $m$-arc cut-weaving gadget, $Q_1$ conflicts with $R_1, \dots, R_m$ on $e_1, \dots, e_m \in L$. The conditions $D \alpha + \beta_j < 1$ sum to $m D \alpha + 1 < m \implies D \alpha < (m-1)/m$, which forces the fractional cost to stay $\ge$ the optimal spliced pair $(P_1, P_2)$ (and in fact $D p_1 + p_2$ remains inside $\operatorname{conv}\{D \chi(P_1) + \chi(P_2) : P_1 \cap P_2 \subseteq H\}$).
- **Why $k=3$ fails (Rybin 2026):** With 3 terminals (demands $(15, 10, 15)$ on 7 vertices, 9 arcs), pairwise incompatibilities along a spine `s -> u -> v -> w` create a 3-way obstruction that cannot be resolved by a single-commodity residual-potential rounding. For $k=2$, the fractionality of an extreme point of $\mathcal{F}_D(L)$ is supported on a single $s$-$t_1$ path $\Pi$ in a forest $F$, allowing exact zero-reduced-cost rounding to $y^{(k)}$.

---

## 5. Lean 4 Formalization Blueprint (for `@lean-builder`)

To formalize `TwoTerminalConjecture` in standalone Lean 4 (`GoemansTwoTerminal/Proof.lean`):
1. **Normalize** by $d_2 > 0$: $D = d_1 / d_2 \ge 1$, $f_0 = x / d_2$, $H = \{a : f_{0,a} \ge 1\}$, $L = \{a : f_{0,a} < 1\}$.
2. **Handle $s = t_1$ and $s = t_2$** directly via path extraction from $f_0$.
3. **Construct an optimal extreme point $f^* \in \mathcal{F}_D(L)$** (e.g., by finiteness of extreme points / vertex enumeration or Simplex/BFS over $\mathbb{Q}$, or directly by taking a feasible $f \in \mathcal{F}_D(L)$ minimizing $c^T f$ and iteratively canceling cycles in $F = \{a : 0 < f_a < u_a\}$ in the cost-nonincreasing direction until $F$ is a forest!).
   - *Tip for standalone Lean 4:* Canceling undirected cycles in $F$ in the cost-nonincreasing direction is purely combinatorial/finite and avoids needing general LP vertex theory! Once $F$ has no undirected cycles and no negative-cost residual cycles, Bellman-Ford on $G_{f^*}$ gives $\pi : V \to \mathbb{Q}$ in ~50 lines!
4. **Compute Bellman-Ford potentials $\pi : V \to \mathbb{Q}$** on $G_{f^*}$, proving $c^\pi_a = 0$ on $F$ and $c^\pi_a \le 0$ on $\operatorname{supp}(f^*)$.
5. **Extract $\Pi$ in the forest $F$**, define $y^{(k)} = f^* - \theta \chi(\Pi)$, prove $y^{(k)}$ is integral on $A$ and $\le 1$ on $L$ with $(c^\pi)^T y^{(k)} = (c^\pi)^T f^*$.
6. **Strip directed cycles** from $y^{(k)}$ (each has $c^\pi(C) = c(C) \ge 0$ and $\le 0$, hence $0$), decompose into $Q_1, \dots, Q_k$ and $P_2$, pick $P_1 = \arg\min_i c^\pi(Q_i)$, and conclude $D c(P_1) + c(P_2) \le c^T f_0$.

---

## 6. Streamlined Constructive Proof (Finite-BFS + Forest-Integrality + Nat-Flow Decomposition)

For complete self-containment (and direct correspondence with the standalone Lean 4 formalization), we also record the streamlined proof that avoids general LP duality, continuous compactness, and explicit cycle stripping:

1. **Symmetry & Normalization:** If $d_1 < d_2$, swap $(t_1, d_1) \leftrightarrow (t_2, d_2)$ (preserving `netSupply`, `max d1 d2`, and `unsplittableFlow`). Set $D := d_1 / d_2 \ge 1$, $f_0 := x / d_2$, $H := \{a : f_{0,a} \ge 1\}$, $L := \{a : f_{0,a} < 1\}$. Handle $s = t_1$ and $s = t_2$ directly by path extraction from $f_0$.

2. **Finite Enumeration of Basic Feasible Solutions (BFS) via Forest Cycle-Canceling:**
   - Call $f \in \mathbb{Q}_{\ge 0}^A$ **feasible** if $f$ satisfies flow conservation for demands $(D, 1)$ at $(t_1, t_2)$ and $f_a \le 1$ for all $a \in L$. Let $F(f) := \{a \in A : 0 < f_a \text{ and } (a \in L \implies f_a < 1)\}$.
   - Define an **undirected cycle** in $T \subseteq A$ as a nonempty list of distinct arcs in $T$ (with orientations) forming a closed undirected walk (length $\ge 1$, so self-loops are $1$-cycles and parallel/antiparallel arcs are $2$-cycles). $T$ is a **forest** if it has no undirected cycle.
   - **Forest Uniqueness:** On any forest $T$, any circulation supported on $T$ is identically $0$ (by the Leaf Lemma: any nonempty forest has a degree-$1$ vertex). Hence, for any pair $(T, S)$ with $T \subseteq A$ a forest and $S \subseteq L \setminus T$ (saturated arcs $f_a = 1$), there is **at most one** feasible flow $f$ with $F(f) \subseteq T$, $f_a = 1$ on $S$, and $f_a = 0$ on $A \setminus (T \cup S)$.
   - **Cycle-Canceling Reduction:** Given any feasible $f$, if $F(f)$ contains an undirected cycle $C$, orient $C$ so that $c^T \chi(C) \le 0$. Pushing $\lambda^* := \min\{\text{slack along } C\} > 0$ along $C$ stays feasible, does not increase $c^T f$ (note: if no arc blocks $\lambda^*$ in the chosen direction, $c \ge 0$ and unboundedness force $c^T \chi(C) = 0$, so we reverse $C$ to find a blocking arc), and strictly shrinks $|F(f)|$. By strong induction on $|F(f)|$, every feasible $f$ can be converted to a feasible $f'$ with $c^T f' \le c^T f$ and $F(f')$ a forest.
   - **Global Optimum $f^*$:** Enumerate the finitely many pairs $(T, S)$ where $T$ is a forest and $S \subseteq L \setminus T$ that are realizable by a (necessarily unique) feasible flow. This finite list is nonempty (since $f_0$ reduces to one), so we may pick $f^*$ minimizing $c^T f$ over the list. By cycle-canceling, $f^*$ minimizes $c^T f$ over **all** feasible $f$ (in particular $c^T f^* \le c^T f_0$), and $F(f^*)$ is a forest.

3. **Bellman-Ford Potentials (No LP Duality):**
   - Form the residual digraph $G_{f^*}$ (forward arc $(u,v)$ of cost $c_a$ when $a \in H$ or $f^*_a < 1$; backward arc $(v,u)$ of cost $-c_a$ when $f^*_a > 0$). By global optimality of $f^*$, $G_{f^*}$ has no negative-cost simple directed cycle.
   - Running $|V|$ rounds of Bellman-Ford from `dist 0 v = 0` yields $\pi(v) := \text{dist}_{|V|-1}(v)$ satisfying $c^\pi_a = 0$ on $F(f^*)$ and $c^\pi_a \le 0$ on $\operatorname{supp}(f^*)$, where $c^\pi_{uv} := c_{uv} + \pi(u) - \pi(v)$.

4. **Forest Integrality & Single-Path Rounding:**
   - Write $D = k + \theta$ with $k \in \mathbb{Z}_{\ge 1}$ and $\theta \in [0, 1)$.
   - If $\theta = 0$, set $y := f^*$. If $\theta \in (0, 1)$, $s$ and $t_1$ lie in the same tree of $F(f^*)$ (since net demand at $t_1$ on $F(f^*)$ is $\equiv \theta \not\equiv 0 \pmod 1$), giving a unique undirected simple $s$-$t_1$ path $\Pi \subseteq F(f^*)$, and we set $y := f^* - \theta \chi(\Pi)$.
   - **Forest Integrality:** Any flow on a forest with integer net supplies at all vertices takes integer values on all arcs (proved by induction on $|T|$ via the Leaf Lemma). Applying this to $y|_{F(f^*)}$ shows $y_a \in \mathbb{Z}_{\ge 0}$ for all $a \in A$, $y_a \le 1$ on $L$, $\operatorname{supp}(y) \subseteq \operatorname{supp}(f^*)$ (so $c^\pi_a \le 0$ on $\operatorname{supp}(y)$), and $(c^\pi)^T y = (c^\pi)^T f^*$.

5. **Nat-Flow Path Extraction (No Explicit Cycle Stripping):**
   - View $y$ as a $\mathbb{N}$-valued flow $m : A \to \mathbb{N}$ with net demands $(k, 1)$ at $(t_1, t_2)$.
   - By induction on $k + 1$ using reachability in $\operatorname{supp}(m)$, extract $k$ simple $s$-$t_1$ paths $Q_1, \dots, Q_k$ and one simple $s$-$t_2$ path $P_2$, leaving a residual $\mathbb{N}$-valued circulation $m_{\text{rem}} \ge 0$:
     $$m = \sum_{i=1}^k \chi(Q_i) + \chi(P_2) + m_{\text{rem}}.$$
   - Because $m_{\text{rem}}$ is a circulation, $(c^\pi)^T m_{\text{rem}} = c^T m_{\text{rem}} \ge 0$ (since $c \ge 0$ and $m_{\text{rem}} \ge 0$).
   - Since $m_a \le 1$ on $L$, $Q_i \cap P_2 \subseteq H$ for all $i$. Since $c^\pi_a \le 0$ on $\operatorname{supp}(m)$, $c^\pi(Q_i) \le 0$ for all $i$.
   - Choosing $P_1 := \arg\min_{1 \le i \le k} c^\pi(Q_i)$ gives:
     $$D c^\pi(P_1) + c^\pi(P_2) \le k c^\pi(P_1) + c^\pi(P_2) \le \sum_{i=1}^k c^\pi(Q_i) + c^\pi(P_2) + (c^\pi)^T m_{\text{rem}} = (c^\pi)^T m = (c^\pi)^T f^*.$$
   - Shifting back from $c^\pi$ to $c$ yields $D c(P_1) + c(P_2) \le c^T f^* \le c^T f_0$, completing the proof.

