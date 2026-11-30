/-!
# Goemans' Two-Terminal Cost-Preserving Unsplittable Flow Conjecture: Definitions

This module defines finite directed graphs (allowing parallel arcs and cycles),
simple directed paths, fractional two-terminal flows with exact flow conservation,
unsplittable two-terminal flows, the congestion bound (`y_a ≤ x_a + max d₁ d₂`),
and the cost bound (`∑ c_a y_a ≤ ∑ c_a x_a`) using exact rational arithmetic (`Rat`).
-/

namespace GoemansTwoTerminal

/-- A finite directed multigraph with `numVerts` vertices and `numArcs` indexed arcs. -/
structure Digraph where
  numVerts : Nat
  numArcs : Nat
  src : Fin numArcs → Fin numVerts
  dst : Fin numArcs → Fin numVerts

/-- The sequence of vertices visited by a walk starting at `u` along the arc list `as`. -/
def walkVertices (G : Digraph) (u : Fin G.numVerts) : List (Fin G.numArcs) → List (Fin G.numVerts)
  | [] => [u]
  | a :: as => u :: walkVertices G (G.dst a) as

/-- `IsWalk G u v as` holds iff `as` is a valid directed walk from `u` to `v` in `G`. -/
def IsWalk (G : Digraph) (u v : Fin G.numVerts) : List (Fin G.numArcs) → Prop
  | [] => u = v
  | a :: as => G.src a = u ∧ IsWalk G (G.dst a) v as

/-- `IsSimplePath G u v P` holds iff `P` is a directed walk from `u` to `v` with no repeated vertices. -/
def IsSimplePath (G : Digraph) (u v : Fin G.numVerts) (P : List (Fin G.numArcs)) : Prop :=
  IsWalk G u v P ∧ (walkVertices G u P).Nodup

/-- Exact rational sum over `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

/-- Total outgoing flow of `x` at vertex `v`. -/
def outFlow (G : Digraph) (x : Fin G.numArcs → Rat) (v : Fin G.numVerts) : Rat :=
  sumFin (fun a => if G.src a = v then x a else 0)

/-- Total incoming flow of `x` at vertex `v`. -/
def inFlow (G : Digraph) (x : Fin G.numArcs → Rat) (v : Fin G.numVerts) : Rat :=
  sumFin (fun a => if G.dst a = v then x a else 0)

/-- Net supply at vertex `v` for source `s`, terminals `t₁, t₂`, and demands `d₁, d₂`.
Handles arbitrary coincidences among `s`, `t₁`, and `t₂`. -/
def netSupply (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (d₁ d₂ : Rat) (v : Fin G.numVerts) : Rat :=
  (if v = s then d₁ + d₂ else 0) - (if v = t₁ then d₁ else 0) - (if v = t₂ then d₂ else 0)

/-- `IsFractionalFlow G s t₁ t₂ d₁ d₂ x` holds iff `x` is nonnegative on all arcs and
satisfies flow conservation at every vertex with respect to `netSupply`. -/
def IsFractionalFlow (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (d₁ d₂ : Rat)
    (x : Fin G.numArcs → Rat) : Prop :=
  (∀ a, 0 ≤ x a) ∧
  (∀ v, outFlow G x v - inFlow G x v = netSupply G s t₁ t₂ d₁ d₂ v)

/-- The unsplittable flow induced by paths `P₁` (carrying `d₁`) and `P₂` (carrying `d₂`). -/
def unsplittableFlow (G : Digraph) (d₁ d₂ : Rat)
    (P₁ P₂ : List (Fin G.numArcs)) (a : Fin G.numArcs) : Rat :=
  (if a ∈ P₁ then d₁ else 0) + (if a ∈ P₂ then d₂ else 0)

/-- Goemans' congestion bound: `y_a ≤ x_a + max d₁ d₂` on every arc `a`. -/
def CongestionBound (G : Digraph) (x y : Fin G.numArcs → Rat) (d₁ d₂ : Rat) : Prop :=
  ∀ a, y a ≤ x a + max d₁ d₂

/-- Total cost `∑_a c_a x_a` of a flow `x` under arc costs `c`. -/
def totalCost (G : Digraph) (c x : Fin G.numArcs → Rat) : Rat :=
  sumFin (fun a => c a * x a)

/-- Cost-preservation bound: `∑_a c_a y_a ≤ ∑_a c_a x_a`. -/
def CostBound (G : Digraph) (c x y : Fin G.numArcs → Rat) : Prop :=
  totalCost G c y ≤ totalCost G c x

/-- A pair `(P₁, P₂)` is a valid unsplittable solution if both are simple paths from `s`
to `t₁` and `t₂` respectively, and the induced unsplittable flow satisfies both the
congestion bound and the cost bound. -/
def IsValidUnsplittableSolution (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (d₁ d₂ : Rat)
    (c x : Fin G.numArcs → Rat) (P₁ P₂ : List (Fin G.numArcs)) : Prop :=
  IsSimplePath G s t₁ P₁ ∧
  IsSimplePath G s t₂ P₂ ∧
  CongestionBound G x (unsplittableFlow G d₁ d₂ P₁ P₂) d₁ d₂ ∧
  CostBound G c x (unsplittableFlow G d₁ d₂ P₁ P₂)

/-- Goemans' Two-Terminal Cost-Preserving Unsplittable Flow Conjecture (`k = 2`, `c ≥ 0`). -/
def TwoTerminalConjecture : Prop :=
  ∀ (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (d₁ d₂ : Rat) (c x : Fin G.numArcs → Rat),
    0 < d₁ →
    0 < d₂ →
    (∀ a, 0 ≤ c a) →
    IsFractionalFlow G s t₁ t₂ d₁ d₂ x →
    ∃ P₁ P₂, IsValidUnsplittableSolution G s t₁ t₂ d₁ d₂ c x P₁ P₂

end GoemansTwoTerminal
