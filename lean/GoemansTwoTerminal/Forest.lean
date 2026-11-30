import GoemansTwoTerminal.BasicFlow

/-!
# Forest Extreme Points, Cycle-Canceling, and Forest Integrality

Provides:
- `Feasible` polytope `F_D(L)` and `freeArc L f`
- Undirected walks, trails, simple cycles, and `IsForest`
- `exists_deg1_vertex` (Leaf Lemma via longest simple trail)
- `forest_circ_zero` (Uniqueness of flows on a forest)
- `forest_int_flow` (Integrality of flows with integer net supplies on a forest)
- `exists_forest_flow_le` (Cycle-canceling on `F(f)`)
- `exists_optimal_forest_flow` (Global minimum over `Feasible` via finite `(T, S)` enumeration)
- `exists_theta_path` (Unique undirected path `Π` in `F(f*)` when `θ ∈ (0, 1)`)
-/

namespace GoemansTwoTerminal

/-- Normalized single-commodity flow polytope `F_D(L)`. -/
def Feasible (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (D : Rat)
    (L : Fin G.numArcs → Bool) (f : Fin G.numArcs → Rat) : Prop :=
  (∀ a, 0 ≤ f a) ∧
  (∀ a, L a = true → f a ≤ 1) ∧
  IsFractionalFlow G s t₁ t₂ D 1 f

/-- Free arcs `F(f) = {a : 0 < f a ∧ (L a = true → f a < 1)}`. -/
def freeArc (G : Digraph) (L : Fin G.numArcs → Bool) (f : Fin G.numArcs → Rat)
    (a : Fin G.numArcs) : Bool :=
  decide (0 < f a) && (!L a || decide (f a < 1))

theorem freeArc_iff {G : Digraph} {L : Fin G.numArcs → Bool} {f : Fin G.numArcs → Rat}
    {a : Fin G.numArcs} :
    freeArc G L f a = true ↔ 0 < f a ∧ (L a = true → f a < 1) := by
  unfold freeArc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hpos, h⟩
    refine ⟨hpos, fun hL => ?_⟩
    rcases h with hLf | hlt
    · rw [hL] at hLf; exact absurd hLf (by decide)
    · exact hlt
  · rintro ⟨hpos, h⟩
    refine ⟨hpos, ?_⟩
    cases hL : L a
    · exact Or.inl rfl
    · exact Or.inr (h hL)

/-- Source of an undirected (signed) arc `(a, dir)`. -/
def uSrc (G : Digraph) (e : Fin G.numArcs × Bool) : Fin G.numVerts :=
  if e.2 then G.src e.1 else G.dst e.1

/-- Target of an undirected (signed) arc `(a, dir)`. -/
def uDst (G : Digraph) (e : Fin G.numArcs × Bool) : Fin G.numVerts :=
  if e.2 then G.dst e.1 else G.src e.1

/-- Undirected walk from `u` to `v`. -/
def IsUWalk (G : Digraph) (u v : Fin G.numVerts) : List (Fin G.numArcs × Bool) → Prop
  | [] => u = v
  | e :: es => uSrc G e = u ∧ IsUWalk G (uDst G e) v es

/-- Vertices visited by an undirected walk starting at `u`. -/
def uWalkVertices (G : Digraph) (u : Fin G.numVerts) :
    List (Fin G.numArcs × Bool) → List (Fin G.numVerts)
  | [] => [u]
  | e :: es => u :: uWalkVertices G (uDst G e) es

/-- An undirected simple cycle in `S`: nonempty closed undirected walk with
all arcs in `S` and no repeated arc indices. -/
def IsUSimpleCycle (G : Digraph) (S : Fin G.numArcs → Bool)
    (C : List (Fin G.numArcs × Bool)) : Prop :=
  C ≠ [] ∧
  (∀ e ∈ C, S e.1 = true) ∧
  (C.map Prod.fst).Nodup ∧
  ∃ u, IsUWalk G u u C

/-- A subset of arcs `S` is a forest iff it contains no undirected simple cycle. -/
def IsForest (G : Digraph) (S : Fin G.numArcs → Bool) : Prop :=
  ¬ ∃ C, IsUSimpleCycle G S C

theorem isForest_subset {G : Digraph} {S₁ S₂ : Fin G.numArcs → Bool}
    (hsub : ∀ a, S₁ a = true → S₂ a = true) (hfor : IsForest G S₂) :
    IsForest G S₁ := by
  rintro ⟨C, hne, hmem, hnd, hu⟩
  exact hfor ⟨C, hne, fun e he => hsub e.1 (hmem e he), hnd, hu⟩

/-- Signed incidence vector `χ(W)` of an undirected walk/cycle `W` with `Nodup` arc indices. -/
def uCycleVec (C : List (Fin n × Bool)) (a : Fin n) : Rat :=
  if (a, true) ∈ C then 1 else if (a, false) ∈ C then -1 else 0

private theorem uCycleVec_cons {e : Fin n × Bool} {es : List (Fin n × Bool)}
    (hnodup : ((e :: es).map Prod.fst).Nodup) (a : Fin n) :
    uCycleVec (e :: es) a =
      (if a = e.1 then (if e.2 then 1 else -1) else 0) + uCycleVec es a := by
  have hne : e.1 ∉ es.map Prod.fst := (List.nodup_cons.mp hnodup).1
  unfold uCycleVec
  by_cases ha : a = e.1
  · subst ha
    have hnotT : (e.1, true) ∉ es := fun h => hne (List.mem_map.mpr ⟨(e.1, true), h, rfl⟩)
    have hnotF : (e.1, false) ∉ es := fun h => hne (List.mem_map.mpr ⟨(e.1, false), h, rfl⟩)
    cases hdir : e.2
    · have he : e = (e.1, false) := Prod.ext rfl hdir
      rw [he]
      simp [hnotT, hnotF, Rat.add_zero]
    · have he : e = (e.1, true) := Prod.ext rfl hdir
      rw [he]
      simp [hnotT, hnotF, Rat.add_zero]
  · have hneT : (a, true) ≠ e := fun h => ha (congrArg Prod.fst h)
    have hneF : (a, false) ≠ e := fun h => ha (congrArg Prod.fst h)
    simp [ha, hneT, hneF, Rat.zero_add]

/-- Flow-conservation balance of `uCycleVec` along any undirected walk `W` from `u` to `w`. -/
theorem uCycleVec_walk_balance (G : Digraph) (u w : Fin G.numVerts)
    (W : List (Fin G.numArcs × Bool))
    (hnodup : (W.map Prod.fst).Nodup) (hwalk : IsUWalk G u w W) :
    ∀ v, outFlow G (uCycleVec W) v - inFlow G (uCycleVec W) v =
      (if v = u then 1 else 0) - (if v = w then 1 else 0) := by
  induction W generalizing u with
  | nil =>
    simp only [IsUWalk] at hwalk
    subst hwalk
    intro v
    have h0 : uCycleVec ([] : List (Fin G.numArcs × Bool)) = fun _ => 0 := by
      funext a; simp [uCycleVec]
    unfold outFlow inFlow
    simp [h0, sumFin_const_zero, Rat.sub_self]
  | cons e es ih =>
    rcases hwalk with ⟨hsrc, hrest⟩
    have hnd := (List.nodup_cons.mp hnodup).2
    intro v
    have hvec : uCycleVec (e :: es) =
        fun a => (if a = e.1 then (if e.2 then 1 else -1) else 0) + uCycleVec es a := by
      funext a; exact uCycleVec_cons hnodup a
    have hout_add : outFlow G (uCycleVec (e :: es)) v =
        outFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v +
        outFlow G (uCycleVec es) v := by
      unfold outFlow; rw [← sumFin_add]; congr 1; funext a
      rw [hvec]; by_cases hs : G.src a = v <;> simp [hs, Rat.add_zero]
    have hin_add : inFlow G (uCycleVec (e :: es)) v =
        inFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v +
        inFlow G (uCycleVec es) v := by
      unfold inFlow; rw [← sumFin_add]; congr 1; funext a
      rw [hvec]; by_cases hd : G.dst a = v <;> simp [hd, Rat.add_zero]
    rw [hout_add, hin_add]
    have hsingle_out : outFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v =
        if G.src e.1 = v then (if e.2 then 1 else -1) else 0 := by
      unfold outFlow
      have hite : (fun a => if G.src a = v then (fun a => if a = e.1 then (if e.2 then (1 : Rat) else -1) else 0) a else 0) =
          (fun a => if a = e.1 then (if G.src e.1 = v then (if e.2 then 1 else -1) else 0) else 0) := by
        funext a; by_cases ha : a = e.1 <;> simp [ha]
      rw [hite, sumFin_ite_eq e.1]
    have hsingle_in : inFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v =
        if G.dst e.1 = v then (if e.2 then 1 else -1) else 0 := by
      unfold inFlow
      have hite : (fun a => if G.dst a = v then (fun a => if a = e.1 then (if e.2 then (1 : Rat) else -1) else 0) a else 0) =
          (fun a => if a = e.1 then (if G.dst e.1 = v then (if e.2 then 1 else -1) else 0) else 0) := by
        funext a; by_cases ha : a = e.1 <;> simp [ha]
      rw [hite, sumFin_ite_eq e.1]
    have hstep : (if G.src e.1 = v then (if e.2 then (1 : Rat) else -1) else 0) -
        (if G.dst e.1 = v then (if e.2 then 1 else -1) else 0) =
        (if v = u then 1 else 0) - (if v = uDst G e then 1 else 0) := by
      unfold uSrc at hsrc
      unfold uDst
      cases hdir : e.2
      · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hsrc ⊢
        subst hsrc
        by_cases h1 : G.src e.1 = v <;> by_cases h2 : G.dst e.1 = v
        · simp only [h1, h2, ↓reduceIte, Rat.sub_self]
        · have h2' : v ≠ G.dst e.1 := Ne.symm h2
          simp only [h1, h2, h2', ↓reduceIte, rat_sub_zero]
          rw [Rat.sub_eq_add_neg, Rat.zero_add]
        · have h1' : v ≠ G.src e.1 := Ne.symm h1
          simp only [h1, h1', h2, ↓reduceIte, rat_sub_zero]
          rw [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_neg]
        · have h1' : v ≠ G.src e.1 := Ne.symm h1
          have h2' : v ≠ G.dst e.1 := Ne.symm h2
          simp only [h1, h1', h2, h2', ↓reduceIte, Rat.sub_self]
      · simp only [hdir, ↓reduceIte] at hsrc ⊢
        subst hsrc
        by_cases h1 : G.src e.1 = v <;> by_cases h2 : G.dst e.1 = v
        · simp only [h1, h2, ↓reduceIte, Rat.sub_self]
        · have h2' : v ≠ G.dst e.1 := Ne.symm h2
          simp only [h1, h2, h2', ↓reduceIte, rat_sub_zero]
        · have h1' : v ≠ G.src e.1 := Ne.symm h1
          simp only [h1, h1', h2, ↓reduceIte]
        · have h1' : v ≠ G.src e.1 := Ne.symm h1
          have h2' : v ≠ G.dst e.1 := Ne.symm h2
          simp only [h1, h1', h2, h2', ↓reduceIte, Rat.sub_self]
    have hrearr : (outFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v +
        outFlow G (uCycleVec es) v) -
        (inFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v +
        inFlow G (uCycleVec es) v) =
        (outFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v -
        inFlow G (fun a => if a = e.1 then (if e.2 then 1 else -1) else 0) v) +
        (outFlow G (uCycleVec es) v - inFlow G (uCycleVec es) v) := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, Rat.add_assoc]
      congr 1
      rw [← Rat.add_assoc, Rat.add_comm (outFlow G (uCycleVec es) v), Rat.add_assoc]
    rw [hrearr, hsingle_out, hsingle_in, hstep, ih (uDst G e) hnd hrest v]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]

/-- Every undirected simple cycle has zero net flow at every vertex. -/
theorem uCycleVec_conservation (G : Digraph) (C : List (Fin G.numArcs × Bool))
    (hnodup : (C.map Prod.fst).Nodup) {u : Fin G.numVerts} (hwalk : IsUWalk G u u C) :
    ∀ v, outFlow G (uCycleVec C) v - inFlow G (uCycleVec C) v = 0 := by
  intro v
  rw [uCycleVec_walk_balance G u u C hnodup hwalk v, Rat.sub_self]

/-! ### Leaf Lemma, Forest Uniqueness, and Forest Integrality -/

/-- A vertex-simple undirected trail in `S`. -/
def IsUTrail (G : Digraph) (S : Fin G.numArcs → Bool) (u v : Fin G.numVerts)
    (W : List (Fin G.numArcs × Bool)) : Prop :=
  IsUWalk G u v W ∧ (∀ e ∈ W, S e.1 = true) ∧ (uWalkVertices G u W).Nodup

theorem isUWalk_append (G : Digraph) (u v w : Fin G.numVerts)
    (W₁ W₂ : List (Fin G.numArcs × Bool))
    (h1 : IsUWalk G u v W₁) (h2 : IsUWalk G v w W₂) :
    IsUWalk G u w (W₁ ++ W₂) := by
  induction W₁ generalizing u with
  | nil => simp only [IsUWalk] at h1; subst h1; exact h2
  | cons e es ih =>
    rcases h1 with ⟨hsrc, hrest⟩
    exact ⟨hsrc, ih (uDst G e) hrest⟩

theorem uWalkVertices_append (G : Digraph) (u v : Fin G.numVerts)
    (W₁ W₂ : List (Fin G.numArcs × Bool)) (h1 : IsUWalk G u v W₁) :
    uWalkVertices G u (W₁ ++ W₂) =
      (uWalkVertices G u W₁).dropLast ++ uWalkVertices G v W₂ := by
  induction W₁ generalizing u with
  | nil =>
    simp only [IsUWalk] at h1; subst h1
    simp [uWalkVertices]
  | cons e es ih =>
    rcases h1 with ⟨_, hrest⟩
    have hne : uWalkVertices G (uDst G e) es ≠ [] := by
      cases es <;> simp [uWalkVertices]
    simp only [List.cons_append, uWalkVertices, List.dropLast_cons_of_ne_nil hne,
      List.cons_append]
    rw [ih (uDst G e) hrest]

theorem uWalkVertices_length (G : Digraph) (u : Fin G.numVerts)
    (W : List (Fin G.numArcs × Bool)) :
    (uWalkVertices G u W).length = W.length + 1 := by
  induction W generalizing u with
  | nil => simp [uWalkVertices]
  | cons e es ih => simp [uWalkVertices, ih (uDst G e)]

theorem nodup_length_le_fin {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    l.length ≤ n := by
  have hgen : ∀ (r : List (Fin n)), (∀ x ∈ l, x ∈ r) → l.length ≤ r.length := by
    induction l with
    | nil => intro r _; exact Nat.zero_le _
    | cons a as ih =>
      intro r hsub
      have hnd' := List.nodup_cons.mp hnd
      have ha_r : a ∈ r := hsub a List.mem_cons_self
      have has_sub : ∀ x ∈ as, x ∈ r.erase a := by
        intro x hx
        have hxa : x ≠ a := fun heq => hnd'.1 (heq ▸ hx)
        exact List.mem_erase_of_ne hxa |>.mpr (hsub x (List.mem_cons_of_mem a hx))
      have hle := ih hnd'.2 (r.erase a) has_sub
      have hlen : (r.erase a).length = r.length - 1 := List.length_erase_of_mem ha_r
      have hr_pos : 0 < r.length := by
        cases r with
        | nil => simp at ha_r
        | cons _ _ => exact Nat.zero_lt_succ _
      have hlen_as : (a :: as).length = as.length + 1 := rfl
      omega
  have hle := hgen (List.finRange n) (fun x _ => List.mem_finRange x)
  rwa [List.length_finRange] at hle

/-- In any `IsUTrail`, the arc indices are `Nodup`. -/
theorem isUTrail_arcs_nodup {G : Digraph} {S : Fin G.numArcs → Bool}
    {u v : Fin G.numVerts} {W : List (Fin G.numArcs × Bool)}
    (ht : IsUTrail G S u v W) : (W.map Prod.fst).Nodup := by
  have hgen : ∀ (u : Fin G.numVerts) (W : List (Fin G.numArcs × Bool)),
      IsUWalk G u v W → (uWalkVertices G u W).Nodup → (W.map Prod.fst).Nodup := by
    intro u W
    induction W generalizing u with
    | nil => intro _ _; exact List.nodup_nil
    | cons e es ih =>
      intro hwalk hvnodup
      rcases hwalk with ⟨hsrc, hrest⟩
      simp only [uWalkVertices, List.nodup_cons] at hvnodup
      refine List.nodup_cons.mpr ⟨?_, ih (uDst G e) hrest hvnodup.2⟩
      intro he_mem
      have hmem : ∀ (w : Fin G.numVerts) (W' : List (Fin G.numArcs × Bool)),
          IsUWalk G w v W' → e.1 ∈ W'.map Prod.fst → u ∈ uWalkVertices G w W' := by
        clear hvnodup ih hrest he_mem
        intro w W'
        induction W' generalizing w with
        | nil => intro _ h; simp at h
        | cons f fs ihf =>
          intro hw hmem_f
          rcases hw with ⟨hfsrc, hfrest⟩
          simp only [List.map_cons, List.mem_cons] at hmem_f
          rcases hmem_f with heq | hf_in
          · unfold uSrc at hsrc hfsrc
            cases he2 : e.2 <;> cases hf2 : f.2
            · simp only [he2, Bool.false_eq_true, ↓reduceIte] at hsrc
              simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hfsrc
              rw [← hsrc, heq, hfsrc]
              exact List.mem_cons_self
            · simp only [he2, Bool.false_eq_true, ↓reduceIte] at hsrc
              rw [← hsrc, heq]
              refine List.mem_cons_of_mem _ ?_
              cases fs with
              | nil => simp only [uWalkVertices, List.mem_singleton, uDst, hf2, ↓reduceIte]
              | cons g gs => simp only [uWalkVertices, List.mem_cons, uDst, hf2, ↓reduceIte, true_or]
            · simp only [he2, ↓reduceIte] at hsrc
              rw [← hsrc, heq]
              refine List.mem_cons_of_mem _ ?_
              cases fs with
              | nil => simp only [uWalkVertices, List.mem_singleton, uDst, hf2, Bool.false_eq_true, ↓reduceIte]
              | cons g gs => simp only [uWalkVertices, List.mem_cons, uDst, hf2, Bool.false_eq_true, ↓reduceIte, true_or]
            · simp only [he2, ↓reduceIte] at hsrc
              simp only [hf2, ↓reduceIte] at hfsrc
              rw [← hsrc, heq, hfsrc]
              exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihf (uDst G f) hfrest hf_in)
      exact hvnodup.1 (hmem (uDst G e) es hrest he_mem)
  exact hgen u W ht.1 ht.2.2

/-- Helper: if `w ∈ uWalkVertices G u W`, we can split `W = W₁ ++ W₂` with `uWalkVertices G u W₁`
not containing `w` except at the end, and `IsUWalk G w v W₂`. -/
private theorem split_uWalk_at_vertex (G : Digraph) (u v w : Fin G.numVerts)
    (W : List (Fin G.numArcs × Bool)) (hwalk : IsUWalk G u v W)
    (hw : w ∈ uWalkVertices G u W) :
    ∃ W₂, IsUWalk G w v W₂ ∧ (∀ e ∈ W₂, e ∈ W) ∧
      ((W.map Prod.fst).Nodup → (W₂.map Prod.fst).Nodup) := by
  induction W generalizing u with
  | nil =>
    simp only [uWalkVertices, List.mem_singleton] at hw
    simp only [IsUWalk] at hwalk
    subst hw; subst hwalk
    refine ⟨[], rfl, ?_, ?_⟩
    · intro _ h; exact nomatch h
    · intro _; exact List.nodup_nil
  | cons e es ih =>
    simp only [uWalkVertices, List.mem_cons] at hw
    rcases hw with rfl | hw_es
    · exact ⟨e :: es, hwalk, fun _ h => h, id⟩
    · rcases hwalk with ⟨_, hrest⟩
      rcases ih (uDst G e) hrest hw_es with ⟨W₂, hW2, hsub, hnd⟩
      exact ⟨W₂, hW2, fun f hf => List.mem_cons_of_mem e (hsub f hf),
        fun h => hnd (List.nodup_cons.mp h).2⟩

private theorem nodup_append_singleton {α : Type} {l : List α} {x : α}
    (hnd : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons y ys ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hx
    refine ⟨?_, ih hnd.2 (fun h => hx (Or.inr h))⟩
    rintro (hy | rfl)
    · exact hnd.1 hy
    · exact hx (Or.inl rfl)

private theorem not_mem_of_nodup_append_singleton {α : Type} {l : List α} {x : α}
    (hnd : (l ++ [x]).Nodup) : x ∉ l := by
  induction l with
  | nil => exact List.not_mem_nil
  | cons y ys ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton] at hnd
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hy
    · exact hnd.1 (Or.inr rfl)
    · exact ih hnd.2 hy

/-- Leaf Lemma: Every nonempty forest `S` has a vertex of degree 1 in `S`. -/
theorem exists_deg1_vertex (G : Digraph) (S : Fin G.numArcs → Bool)
    (hfor : IsForest G S) (hne : ∃ a₀, S a₀ = true) :
    ∃ (v : Fin G.numVerts) (a₁ : Fin G.numArcs),
      S a₁ = true ∧ G.src a₁ ≠ G.dst a₁ ∧ (G.src a₁ = v ∨ G.dst a₁ = v) ∧
      ∀ a, S a = true → (G.src a = v ∨ G.dst a = v) → a = a₁ := by
  classical
  rcases hne with ⟨a₀, ha₀⟩
  have hno_loop : ∀ a, S a = true → G.src a ≠ G.dst a := by
    intro a ha heq
    apply hfor
    refine ⟨[(a, true)], by simp, fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact ha,
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, G.src a, ?_⟩
    exact ⟨rfl, heq.symm⟩
  -- Nonempty trail of length 1 exists
  have htr1 : ∃ (k : Nat), k ≤ G.numVerts ∧
      ∃ (u v : Fin G.numVerts) (W : List (Fin G.numArcs × Bool)),
        W ≠ [] ∧ W.length = k ∧ IsUTrail G S u v W := by
    refine ⟨1, ?_, G.src a₀, G.dst a₀, [(a₀, true)], by simp, rfl,
      ⟨rfl, rfl⟩, fun e he => by simp at he; subst he; exact ha₀, ?_⟩
    · have hlt : (G.src a₀).val < G.numVerts := (G.src a₀).isLt
      omega
    · simp only [uWalkVertices]
      exact List.nodup_cons.mpr ⟨by simp [uDst, hno_loop a₀ ha₀],
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  -- Pick maximum k ≤ G.numVerts
  let P (k : Nat) : Prop := ∃ (u v : Fin G.numVerts) (W : List (Fin G.numArcs × Bool)),
    W ≠ [] ∧ W.length = k ∧ IsUTrail G S u v W
  have hmax : ∃ k ≤ G.numVerts, P k ∧ ∀ k' ≤ G.numVerts, P k' → k' ≤ k := by
    have hex : ∃ k ∈ List.range (G.numVerts + 1), P k := by
      rcases htr1 with ⟨k, hk, hPk⟩
      exact ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), hPk⟩
    -- Find max k in List.range (G.numVerts + 1)
    have hgen : ∀ (l : List Nat), (∃ x ∈ l, P x) → ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → y ≤ x := by
      intro l hl
      induction l with
      | nil => rcases hl with ⟨x, hx, _⟩; simp at hx
      | cons x xs ih =>
        by_cases hxs : ∃ y ∈ xs, P y
        · rcases ih hxs with ⟨m, hm_in, hmP, hm_max⟩
          by_cases hx : P x
          · by_cases hle : x ≤ m
            · refine ⟨m, List.mem_cons_of_mem x hm_in, hmP, fun y hy hyP => ?_⟩
              rcases List.mem_cons.mp hy with heq | hy'
              · subst heq; exact hle
              · exact hm_max y hy' hyP
            · refine ⟨x, List.mem_cons_self, hx, fun y hy hyP => ?_⟩
              rcases List.mem_cons.mp hy with heq | hy'
              · rw [heq]; exact Nat.le_refl _
              · exact Nat.le_trans (hm_max y hy' hyP) (Nat.le_of_lt (Nat.lt_of_not_le hle))
          · refine ⟨m, List.mem_cons_of_mem x hm_in, hmP, fun y hy hyP => ?_⟩
            rcases List.mem_cons.mp hy with heq | hy'
            · rw [heq] at hyP; exact absurd hyP hx
            · exact hm_max y hy' hyP
        · rcases hl with ⟨y, hy, hyP⟩
          rcases List.mem_cons.mp hy with heq | hy'
          · rw [heq] at hyP
            refine ⟨x, List.mem_cons_self, hyP, fun z hz hzP => ?_⟩
            rcases List.mem_cons.mp hz with heqz | hz'
            · rw [heqz]; exact Nat.le_refl _
            · exact absurd ⟨z, hz', hzP⟩ hxs
          · exact absurd ⟨y, hy', hyP⟩ hxs
    rcases hgen (List.range (G.numVerts + 1)) hex with ⟨k, hk, hPk, hkmax⟩
    exact ⟨k, Nat.le_of_lt_succ (List.mem_range.mp hk), hPk,
      fun k' hk' hPk' => hkmax k' (List.mem_range.mpr (Nat.lt_succ_of_le hk')) hPk'⟩
  rcases hmax with ⟨k, _, ⟨u, v, W, hWne, hWlen, hWtrail⟩, hkmax⟩
  -- Last arc of W
  have hlast : ∃ (W₀ : List (Fin G.numArcs × Bool)) (e_last : Fin G.numArcs × Bool),
      W = W₀ ++ [e_last] := by
    cases hrev : W.reverse with
    | nil =>
      have : W = [] := List.reverse_eq_nil_iff.mp hrev
      exact absurd this hWne
    | cons e_last W₀rev =>
      refine ⟨W₀rev.reverse, e_last, ?_⟩
      have := congrArg List.reverse hrev
      rw [List.reverse_reverse, List.reverse_cons] at this
      exact this
  rcases hlast with ⟨W₀, e_last, rfl⟩
  have hwalk := hWtrail.1
  have hS := hWtrail.2.1
  have hvnd := hWtrail.2.2
  have he_S : S e_last.1 = true := hS e_last (by simp)
  -- Show uDst G e_last = v
  have hdst_eq : uDst G e_last = v := by
    have hgen : ∀ (w : Fin G.numVerts) (L : List (Fin G.numArcs × Bool)),
        IsUWalk G w v (L ++ [e_last]) → uDst G e_last = v := by
      intro w L hL
      induction L generalizing w with
      | nil => exact hL.2
      | cons x xs ih => exact ih (uDst G x) hL.2
    exact hgen u W₀ hwalk
  -- Also e_last.1 is incident to v
  have he_inc : G.src e_last.1 = v ∨ G.dst e_last.1 = v := by
    unfold uDst at hdst_eq
    cases hdir : e_last.2 <;> simp [hdir] at hdst_eq
    · exact Or.inl hdst_eq
    · exact Or.inr hdst_eq
  refine ⟨v, e_last.1, he_S, hno_loop e_last.1 he_S, he_inc, ?_⟩
  intro a haS ha_inc
  by_cases hne_a : a = e_last.1
  · exact hne_a
  let e_new : Fin G.numArcs × Bool := (a, decide (G.src a = v))
  have he_new_src : uSrc G e_new = v := by
    unfold uSrc
    by_cases hs : G.src a = v
    · simp [e_new, hs]
    · have hd : G.dst a = v := ha_inc.resolve_left hs
      simp [e_new, hs, hd]
  let w_new := uDst G e_new
  by_cases hw_in : w_new ∈ uWalkVertices G u (W₀ ++ [e_last])
  · -- Cycle!
    rcases split_uWalk_at_vertex G u v w_new (W₀ ++ [e_last]) hwalk hw_in with
      ⟨W₂, hW2_walk, hW2_sub, hW2_nd_imp⟩
    have ha_not_in_W : a ∉ (W₀ ++ [e_last]).map Prod.fst := by
      intro ha_mem
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at ha_mem
      rcases ha_mem with ha_W0 | rfl
      · -- a ∈ W₀.map Prod.fst => v ∈ uWalkVertices G u W₀
        have hv_in_W0 : ∀ (x : Fin G.numVerts) (L : List (Fin G.numArcs × Bool)),
            IsUWalk G x v (L ++ [e_last]) → a ∈ L.map Prod.fst →
            v ∈ (uWalkVertices G x (L ++ [e_last])).dropLast := by
          clear hW2_walk hW2_sub hvnd hS
          intro x L hL haL
          induction L generalizing x with
          | nil => simp at haL
          | cons f fs ihf =>
            rcases hL with ⟨hfsrc, hfrest⟩
            have hne_vert : uWalkVertices G (uDst G f) (fs ++ [e_last]) ≠ [] := by
              cases fs <;> simp [uWalkVertices]
            simp only [List.cons_append, uWalkVertices, List.dropLast_cons_of_ne_nil hne_vert,
              List.mem_cons]
            simp only [List.map_cons, List.mem_cons] at haL
            rcases haL with rfl | ha_fs
            · rcases ha_inc with hs | hd
              · cases hf2 : f.2 <;> simp only [uSrc, hf2, Bool.false_eq_true, ↓reduceIte] at hfsrc
                · right
                  have : uDst G f = v := by simp [uDst, hf2, hs]
                  rw [this]
                  cases fs with
                  | nil =>
                    change v ∈ ([v, uDst G e_last] : List (Fin G.numVerts)).dropLast
                    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
                    exact List.mem_cons_self
                  | cons g gs =>
                    change v ∈ (v :: uWalkVertices G (uDst G g) (gs ++ [e_last])).dropLast
                    have hne_g : uWalkVertices G (uDst G g) (gs ++ [e_last]) ≠ [] := by
                      cases gs <;> simp [uWalkVertices]
                    rw [List.dropLast_cons_of_ne_nil hne_g]
                    exact List.mem_cons_self
                · left; rw [← hfsrc, hs]
              · cases hf2 : f.2 <;> simp only [uSrc, hf2, Bool.false_eq_true, ↓reduceIte] at hfsrc
                · left; rw [← hfsrc, hd]
                · right
                  have : uDst G f = v := by simp [uDst, hf2, hd]
                  rw [this]
                  cases fs with
                  | nil =>
                    change v ∈ ([v, uDst G e_last] : List (Fin G.numVerts)).dropLast
                    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
                    exact List.mem_cons_self
                  | cons g gs =>
                    change v ∈ (v :: uWalkVertices G (uDst G g) (gs ++ [e_last])).dropLast
                    have hne_g : uWalkVertices G (uDst G g) (gs ++ [e_last]) ≠ [] := by
                      cases gs <;> simp [uWalkVertices]
                    rw [List.dropLast_cons_of_ne_nil hne_g]
                    exact List.mem_cons_self
            · exact Or.inr (ihf (uDst G f) hfrest ha_fs)
        have hv_drop := hv_in_W0 u W₀ hwalk ha_W0
        have hlast_v : ∀ (x : Fin G.numVerts) (L : List (Fin G.numArcs × Bool)),
            IsUWalk G x v L → uWalkVertices G x L = (uWalkVertices G x L).dropLast ++ [v] := by
          clear hv_drop hvnd ha_W0 hW2_walk hW2_sub hS
          intro x L hL
          induction L generalizing x with
          | nil => simp only [IsUWalk] at hL; subst hL; simp [uWalkVertices]
          | cons f fs ihf =>
            have hne_vert : uWalkVertices G (uDst G f) fs ≠ [] := by
              cases fs <;> simp [uWalkVertices]
            simp only [uWalkVertices, List.dropLast_cons_of_ne_nil hne_vert, List.cons_append]
            congr 1
            exact ihf (uDst G f) hL.2
        rw [hlast_v u (W₀ ++ [e_last]) hwalk] at hvnd
        exact not_mem_of_nodup_append_singleton hvnd hv_drop
      · exact absurd rfl hne_a
    have hW_nd := isUTrail_arcs_nodup hWtrail
    have hW2_nd : (W₂.map Prod.fst).Nodup := hW2_nd_imp hW_nd
    apply False.elim
    apply hfor
    refine ⟨W₂ ++ [e_new], by simp, ?_, ?_, w_new, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he2 | henew
      · exact hS e (hW2_sub e he2)
      · simp only [List.mem_singleton] at henew; subst henew; exact haS
    · rw [List.map_append, List.map_cons, List.map_nil]
      have ha_not_W2 : a ∉ W₂.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨e, he2, rfl⟩
        exact ha_not_in_W (List.mem_map_of_mem (f := Prod.fst) (hW2_sub e he2))
      exact nodup_append_singleton hW2_nd ha_not_W2
    · exact isUWalk_append G w_new v w_new W₂ [e_new] hW2_walk ⟨he_new_src, rfl⟩
  · -- Extend trail!
    have hwalk_ext : IsUWalk G u w_new ((W₀ ++ [e_last]) ++ [e_new]) :=
      isUWalk_append G u v w_new (W₀ ++ [e_last]) [e_new] hwalk ⟨he_new_src, rfl⟩
    have hvnd_ext : (uWalkVertices G u ((W₀ ++ [e_last]) ++ [e_new])).Nodup := by
      rw [uWalkVertices_append G u v (W₀ ++ [e_last]) [e_new] hwalk]
      have hlast_v : ∀ (x : Fin G.numVerts) (L : List (Fin G.numArcs × Bool)),
          IsUWalk G x v L → (uWalkVertices G x L).dropLast ++ [v] = uWalkVertices G x L := by
        clear hvnd hw_in hwalk_ext
        intro x L hL
        induction L generalizing x with
        | nil => simp only [IsUWalk] at hL; subst hL; simp [uWalkVertices]
        | cons f fs ihf =>
          have hne_vert : uWalkVertices G (uDst G f) fs ≠ [] := by
            cases fs <;> simp [uWalkVertices]
          simp only [uWalkVertices, List.dropLast_cons_of_ne_nil hne_vert, List.cons_append]
          congr 1; exact ihf (uDst G f) hL.2
      simp only [uWalkVertices]
      change ((uWalkVertices G u (W₀ ++ [e_last])).dropLast ++ ([v] ++ [w_new])).Nodup
      rw [← List.append_assoc, hlast_v u (W₀ ++ [e_last]) hwalk]
      exact nodup_append_singleton hvnd hw_in
    have htr_ext : IsUTrail G S u w_new ((W₀ ++ [e_last]) ++ [e_new]) :=
      ⟨hwalk_ext, fun e he => by
        rcases List.mem_append.mp he with heW | henew
        · exact hS e heW
        · simp only [List.mem_singleton] at henew; subst henew; exact haS, hvnd_ext⟩
    have hlen_le : ((W₀ ++ [e_last]) ++ [e_new]).length ≤ G.numVerts := by
      have h1 := nodup_length_le_fin _ hvnd_ext
      rw [uWalkVertices_length] at h1
      omega
    have hmax_le := hkmax _ hlen_le ⟨u, w_new, (W₀ ++ [e_last]) ++ [e_new], by simp, rfl, htr_ext⟩
    simp only [List.length_append, List.length_singleton] at hmax_le hWlen
    omega

/-- Helper: sum of `g` on `a ≠ a₁` is an integer if every `a ≠ a₁` has integer `g a`. -/
private theorem sumFin_int {n : Nat} (f : Fin n → Rat)
    (hf : ∀ i, ∃ z : Int, f i = (z : Rat)) : ∃ z : Int, sumFin f = (z : Rat) := by
  induction n with
  | zero => exact ⟨0, sumFin_zero_dim f⟩
  | succ n ih =>
    rw [sumFin_succ]
    rcases hf 0 with ⟨z0, hz0⟩
    rcases ih (fun i => f i.succ) (fun i => hf i.succ) with ⟨zs, hzs⟩
    refine ⟨z0 + zs, ?_⟩
    rw [hz0, hzs, Rat.intCast_add]

/-- Uniqueness on a forest: any circulation supported on a forest `S` is identically zero. -/
theorem forest_circ_zero (G : Digraph) :
    ∀ (k : Nat) (S : Fin G.numArcs → Bool) (g : Fin G.numArcs → Rat),
      countTrue S ≤ k →
      IsForest G S →
      (∀ a, S a = false → g a = 0) →
      (∀ v, outFlow G g v - inFlow G g v = 0) →
      ∀ a, g a = 0 := by
  intro k
  induction k with
  | zero =>
    intro S g hk _ hsupp _ a
    by_cases ha : S a = true
    · have hpos : 0 < countTrue S := by
        unfold countTrue
        have hgen : ∀ l : List (Fin G.numArcs), a ∈ l → 0 < l.countP S := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons x xs ihx =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hl with rfl | hx
            · simp [ha]
            · by_cases hx' : S x = true
              · simp only [hx', ↓reduceIte]; exact Nat.lt_of_lt_of_le (ihx hx) (Nat.le_add_right _ _)
              · have hxf : S x = false := Bool.eq_false_iff.mpr hx'
                simp only [hxf, Bool.false_eq_true, ↓reduceIte]; exact ihx hx
        exact hgen (List.finRange G.numArcs) (List.mem_finRange a)
      omega
    · exact hsupp a (Bool.eq_false_iff.mpr ha)
  | succ k ih =>
    intro S g hk hfor hsupp hcons a
    classical
    by_cases hne : ∃ a₀, S a₀ = true
    · rcases exists_deg1_vertex G S hfor hne with ⟨v, a₁, ha₁, hne_sd, hinc, huniq⟩
      have hout_eq : outFlow G g v = if G.src a₁ = v then g a₁ else 0 := by
        unfold outFlow
        have hfn : (fun b => if G.src b = v then g b else 0) =
            (fun b => if b = a₁ then (if G.src a₁ = v then g a₁ else 0) else 0) := by
          funext b
          by_cases hb : b = a₁
          · subst hb; simp
          · simp only [hb, ↓reduceIte]
            by_cases hbs : G.src b = v
            · simp only [hbs, ↓reduceIte]
              by_cases hSb : S b = true
              · exact absurd (huniq b hSb (Or.inl hbs)) hb
              · exact hsupp b (Bool.eq_false_iff.mpr hSb)
            · simp [hbs]
        rw [hfn, sumFin_ite_eq a₁]
      have hin_eq : inFlow G g v = if G.dst a₁ = v then g a₁ else 0 := by
        unfold inFlow
        have hfn : (fun b => if G.dst b = v then g b else 0) =
            (fun b => if b = a₁ then (if G.dst a₁ = v then g a₁ else 0) else 0) := by
          funext b
          by_cases hb : b = a₁
          · subst hb; simp
          · simp only [hb, ↓reduceIte]
            by_cases hbd : G.dst b = v
            · simp only [hbd, ↓reduceIte]
              by_cases hSb : S b = true
              · exact absurd (huniq b hSb (Or.inr hbd)) hb
              · exact hsupp b (Bool.eq_false_iff.mpr hSb)
            · simp [hbd]
        rw [hfn, sumFin_ite_eq a₁]
      have hga1 : g a₁ = 0 := by
        have hcv := hcons v
        rw [hout_eq, hin_eq] at hcv
        rcases hinc with hs | hd
        · have hnd : G.dst a₁ ≠ v := fun heq => hne_sd (hs.trans heq.symm)
          simp only [hs, hnd, ↓reduceIte, rat_sub_zero] at hcv
          exact hcv
        · have hns : G.src a₁ ≠ v := fun heq => hne_sd (heq.trans hd.symm)
          simp only [hns, hd, ↓reduceIte] at hcv
          rw [Rat.sub_eq_add_neg, Rat.zero_add] at hcv
          have := congrArg (- ·) hcv
          rw [Rat.neg_neg, Rat.neg_zero] at this
          exact this
      let S' : Fin G.numArcs → Bool := fun b => S b && decide (b ≠ a₁)
      have hsub : ∀ b, S' b = true → S b = true := fun b hb => (Bool.and_eq_true _ _ |>.mp hb).1
      have hlt : countTrue S' < countTrue S := by
        apply countTrue_lt_of_subset hsub
        refine ⟨a₁, ha₁, ?_⟩
        simp [S']
      have hk' : countTrue S' ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hk)
      have hsupp' : ∀ b, S' b = false → g b = 0 := by
        intro b hb
        by_cases hba : b = a₁
        · subst hba; exact hga1
        · have hSb : S b = false := by
            by_cases ht : S b = true
            · have : S' b = true := by simp [S', ht, hba]
              rw [this] at hb; exact absurd hb (by decide)
            · exact Bool.eq_false_iff.mpr ht
          exact hsupp b hSb
      exact ih S' g hk' (isForest_subset hsub hfor) hsupp' hcons a
    · have hSaf : S a = false := Bool.eq_false_iff.mpr (fun ha => hne ⟨a, ha⟩)
      exact hsupp a hSaf

/-- Forest Integrality: if `g` is supported on a forest `S` modulo integers
and has integer net supplies at all vertices, then `g` is integer-valued everywhere. -/
theorem forest_int_flow (G : Digraph) (S : Fin G.numArcs → Bool) (hfor : IsForest G S)
    (g : Fin G.numArcs → Rat)
    (hsupp : ∀ a, S a = false → ∃ z : Int, g a = (z : Rat))
    (hcons : ∀ v, ∃ z : Int, outFlow G g v - inFlow G g v = (z : Rat)) :
    ∀ a, ∃ z : Int, g a = (z : Rat) := by
  classical
  let S₀ : Fin G.numArcs → Bool := fun a => S a && decide (¬ ∃ z : Int, g a = (z : Rat))
  have hsub0 : ∀ a, S₀ a = true → S a = true := fun a ha => (Bool.and_eq_true _ _ |>.mp ha).1
  have hfor0 : IsForest G S₀ := isForest_subset hsub0 hfor
  by_cases hne : ∃ a₀, S₀ a₀ = true
  · exfalso
    rcases exists_deg1_vertex G S₀ hfor0 hne with ⟨v, a₁, ha₁, hne_sd, hinc, huniq⟩
    have hS0supp : ∀ b, S₀ b = false → ∃ z : Int, g b = (z : Rat) := by
      intro b hb
      by_cases hSb : S b = true
      · simp only [S₀, hSb, Bool.true_and, decide_eq_false_iff_not] at hb
        exact Classical.byContradiction hb
      · exact hsupp b (Bool.eq_false_iff.mpr hSb)
    have hout_split : outFlow G g v =
        (if G.src a₁ = v then g a₁ else 0) +
        sumFin (fun b => if b = a₁ then 0 else if G.src b = v then g b else 0) := by
      unfold outFlow
      have hfn : (fun b => if G.src b = v then g b else 0) =
          fun b => (if b = a₁ then (if G.src a₁ = v then g a₁ else 0) else 0) +
                   (if b = a₁ then 0 else if G.src b = v then g b else 0) := by
        funext b; by_cases hb : b = a₁ <;> simp [hb, Rat.add_zero, Rat.zero_add]
      rw [hfn, sumFin_add, sumFin_ite_eq a₁]
    have hin_split : inFlow G g v =
        (if G.dst a₁ = v then g a₁ else 0) +
        sumFin (fun b => if b = a₁ then 0 else if G.dst b = v then g b else 0) := by
      unfold inFlow
      have hfn : (fun b => if G.dst b = v then g b else 0) =
          fun b => (if b = a₁ then (if G.dst a₁ = v then g a₁ else 0) else 0) +
                   (if b = a₁ then 0 else if G.dst b = v then g b else 0) := by
        funext b; by_cases hb : b = a₁ <;> simp [hb, Rat.add_zero, Rat.zero_add]
      rw [hfn, sumFin_add, sumFin_ite_eq a₁]
    have hsum_out_int : ∃ z : Int,
        sumFin (fun b => if b = a₁ then 0 else if G.src b = v then g b else 0) = (z : Rat) := by
      apply sumFin_int
      intro b
      by_cases hb : b = a₁
      · exact ⟨0, by simp [hb]⟩
      · by_cases hbs : G.src b = v
        · have hTb : S₀ b = false := Bool.eq_false_iff.mpr (fun ht => hb (huniq b ht (Or.inl hbs)))
          rcases hS0supp b hTb with ⟨z, hz⟩
          exact ⟨z, by simp [hb, hbs, hz]⟩
        · exact ⟨0, by simp [hb, hbs]⟩
    have hsum_in_int : ∃ z : Int,
        sumFin (fun b => if b = a₁ then 0 else if G.dst b = v then g b else 0) = (z : Rat) := by
      apply sumFin_int
      intro b
      by_cases hb : b = a₁
      · exact ⟨0, by simp [hb]⟩
      · by_cases hbd : G.dst b = v
        · have hTb : S₀ b = false := Bool.eq_false_iff.mpr (fun ht => hb (huniq b ht (Or.inr hbd)))
          rcases hS0supp b hTb with ⟨z, hz⟩
          exact ⟨z, by simp [hb, hbd, hz]⟩
        · exact ⟨0, by simp [hb, hbd]⟩
    rcases hcons v with ⟨zv, hzv⟩
    rcases hsum_out_int with ⟨zo, hzo⟩
    rcases hsum_in_int with ⟨zi, hzi⟩
    rw [hout_split, hin_split, hzo, hzi] at hzv
    have hga1_int : ∃ z : Int, g a₁ = (z : Rat) := by
      rcases hinc with hs | hd
      · have hnd : G.dst a₁ ≠ v := fun heq => hne_sd (hs.trans heq.symm)
        simp only [hs, hnd, ↓reduceIte, Rat.zero_add] at hzv
        refine ⟨zv - zo + zi, ?_⟩
        rw [Rat.intCast_add, Rat.intCast_sub, ← hzv]
        rw [Rat.sub_eq_add_neg (g a₁ + (zo : Rat)), Rat.sub_eq_add_neg ((g a₁ + (zo : Rat)) + -(zi : Rat)),
            Rat.add_assoc (g a₁ + (zo : Rat) + -(zi : Rat)), Rat.add_comm (-(zo : Rat)) (zi : Rat)]
        rw [Rat.add_assoc (g a₁ + (zo : Rat)) (-(zi : Rat)) ((zi : Rat) + -(zo : Rat)),
            ← Rat.add_assoc (-(zi : Rat)), Rat.neg_add_cancel, Rat.zero_add,
            Rat.add_assoc (g a₁), Rat.add_neg_cancel, Rat.add_zero]
      · have hns : G.src a₁ ≠ v := fun heq => hne_sd (heq.trans hd.symm)
        simp only [hns, hd, ↓reduceIte, Rat.zero_add] at hzv
        refine ⟨zo - zi - zv, ?_⟩
        rw [Rat.intCast_sub, Rat.intCast_sub, ← hzv]
        rw [Rat.sub_eq_add_neg ((zo : Rat) - (zi : Rat)),
            Rat.sub_eq_add_neg (zo : Rat) (zi : Rat),
            Rat.sub_eq_add_neg (zo : Rat) (g a₁ + (zi : Rat)),
            Rat.neg_add, Rat.neg_neg,
            Rat.add_assoc (zo : Rat) (-(zi : Rat)),
            Rat.add_comm (-(zi : Rat)) (-(zo : Rat) + (g a₁ + (zi : Rat))),
            ← Rat.add_assoc (zo : Rat) (-(zo : Rat) + (g a₁ + (zi : Rat))) (-(zi : Rat)),
            ← Rat.add_assoc (zo : Rat) (-(zo : Rat)) (g a₁ + (zi : Rat)),
            Rat.add_neg_cancel, Rat.zero_add,
            Rat.add_assoc (g a₁) (zi : Rat) (-(zi : Rat)),
            Rat.add_neg_cancel, Rat.add_zero]
    simp only [S₀, Bool.and_eq_true, decide_eq_true_eq] at ha₁
    exact ha₁.2 hga1_int
  · intro a
    by_cases hSa : S a = true
    · have hS0a : S₀ a = false := Bool.eq_false_iff.mpr (fun h => hne ⟨a, h⟩)
      simp only [S₀, hSa, Bool.true_and, decide_eq_false_iff_not] at hS0a
      exact Classical.byContradiction hS0a
    · exact hsupp a (Bool.eq_false_iff.mpr hSa)

/-! ### Cycle-Canceling on `F(f)` and Optimal Extreme Point `f*` -/

/-- Cycle-canceling on `F(f)`: from any `f ∈ Feasible`, there exists `f'` in `Feasible`
with `totalCost G c f' ≤ totalCost G c f` and `IsForest G (freeArc G L f')`. -/
theorem exists_forest_flow_le (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (D : Rat)
    (L : Fin G.numArcs → Bool) (c : Fin G.numArcs → Rat) (hc : ∀ a, 0 ≤ c a) :
    ∀ (k : Nat) (f : Fin G.numArcs → Rat),
      countTrue (freeArc G L f) ≤ k →
      Feasible G s t₁ t₂ D L f →
      ∃ f', Feasible G s t₁ t₂ D L f' ∧ totalCost G c f' ≤ totalCost G c f ∧
        IsForest G (freeArc G L f') := by
  intro k
  induction k with
  | zero =>
    intro f hk hfeas
    refine ⟨f, hfeas, Rat.le_refl, ?_⟩
    rintro ⟨C, hCne, hCS, _, _⟩
    cases C with
    | nil => exact hCne rfl
    | cons e _ =>
      have ha : freeArc G L f e.1 = true := hCS e List.mem_cons_self
      have hpos : 0 < countTrue (freeArc G L f) := by
        unfold countTrue
        have hgen : ∀ l : List (Fin G.numArcs), e.1 ∈ l → 0 < l.countP (freeArc G L f) := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons x xs ihx =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hl with rfl | hx
            · simp [ha]
            · by_cases hx' : freeArc G L f x = true
              · simp only [hx', ↓reduceIte]; exact Nat.lt_of_lt_of_le (ihx hx) (Nat.le_add_right _ _)
              · have hxf : freeArc G L f x = false := Bool.eq_false_iff.mpr hx'
                simp only [hxf, Bool.false_eq_true, ↓reduceIte]; exact ihx hx
        exact hgen (List.finRange G.numArcs) (List.mem_finRange e.1)
      omega
  | succ k ih =>
    intro f hk hfeas
    classical
    by_cases hfor : IsForest G (freeArc G L f)
    · exact ⟨f, hfeas, Rat.le_refl, hfor⟩
    · have hCex : ∃ C, IsUSimpleCycle G (freeArc G L f) C :=
        Classical.byContradiction (fun h => hfor h)
      rcases hCex with ⟨C, hCne, hCS, hCnd, u, hCwalk⟩
      let v : Fin G.numArcs → Rat := uCycleVec C
      have hv_cons := uCycleVec_conservation G C hCnd hCwalk
      have hv_supp : ∀ a, freeArc G L f a = false → v a = 0 := by
        intro a ha
        unfold v uCycleVec
        have h1 : (a, true) ∉ C := fun h => by
          have := hCS (a, true) h; rw [ha] at this; exact absurd this (by decide)
        have h2 : (a, false) ∉ C := fun h => by
          have := hCS (a, false) h; rw [ha] at this; exact absurd this (by decide)
        simp [h1, h2]
      have hv_vals : ∀ a, v a = 0 ∨ v a = 1 ∨ v a = -1 := by
        intro a; unfold v uCycleVec
        by_cases h1 : (a, true) ∈ C <;> by_cases h2 : (a, false) ∈ C <;> simp [h1, h2]
      -- Choose d = v or d = -v such that totalCost G c d ≤ 0 and ∃ a₀, d a₀ = -1
      have hd_ex : ∃ d : Fin G.numArcs → Rat,
          (∀ a, freeArc G L f a = false → d a = 0) ∧
          (∀ a, d a = 0 ∨ d a = 1 ∨ d a = -1) ∧
          (∃ a₀, d a₀ = -1) ∧
          (∀ w, outFlow G d w - inFlow G d w = 0) ∧
          totalCost G c d ≤ 0 := by
        by_cases hcost_le : totalCost G c v ≤ 0
        · by_cases hbwd : ∃ e ∈ C, e.2 = false
          · rcases hbwd with ⟨⟨a₀, d₀⟩, he₀, hd₀⟩
            simp only at hd₀; subst hd₀
            have hnotT : (a₀, true) ∉ C := fun h => by
              clear hcost_le hv_cons hv_supp hv_vals hCwalk hCS hCne
              revert h he₀
              induction C with
              | nil => intro h _; simp at h
              | cons x xs ihx =>
                intro h he₀
                simp only [List.map_cons, List.nodup_cons] at hCnd
                rcases List.mem_cons.mp h with hxt | hx <;> rcases List.mem_cons.mp he₀ with hxf | hx'
                · rw [← hxt] at hxf; cases hxf
                · rw [← hxt] at hCnd; exact hCnd.1 (List.mem_map.mpr ⟨(a₀, true), hx', rfl⟩)
                · rw [← hxf] at hCnd; exact hCnd.1 (List.mem_map.mpr ⟨(a₀, false), hx, rfl⟩)
                · exact ihx hCnd.2 hx hx'
            exact ⟨v, hv_supp, hv_vals, ⟨a₀, by simp [v, uCycleVec, hnotT, he₀]⟩, hv_cons, hcost_le⟩
          · -- All arcs in C have e.2 = true, so v ≥ 0, hence totalCost G c v ≥ 0, so take -v
            have hv_nonneg : ∀ a, 0 ≤ v a := by
              intro a; unfold v uCycleVec
              by_cases h1 : (a, true) ∈ C
              · simp [h1]; exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
              · have h2 : (a, false) ∉ C := fun h => hbwd ⟨(a, false), h, rfl⟩
                simp [h1, h2]
            have hcost_neg : totalCost G c (fun a => -v a) ≤ 0 := by
              unfold totalCost
              have hfn : (fun a => c a * -v a) = fun a => -(c a * v a) := by
                funext a; exact Rat.mul_neg (c a) (v a)
              rw [hfn, sumFin_neg]
              have h0 : 0 ≤ totalCost G c v := sumFin_nonneg (fun a => Rat.mul_nonneg (hc a) (hv_nonneg a))
              rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_neg]
              exact h0
            cases C with
            | nil => exact absurd rfl hCne
            | cons e es =>
              have he2 : e.2 = true := by
                cases h2 : e.2
                · exact absurd ⟨e, List.mem_cons_self, h2⟩ hbwd
                · rfl
              have he_eq : e = (e.1, true) := Prod.ext rfl he2
              have he_mem : (e.1, true) ∈ e :: es := by rw [← he_eq]; exact List.mem_cons_self
              refine ⟨fun a => -v a, fun a ha => by dsimp only; rw [hv_supp a ha, Rat.neg_zero],
                fun a => by
                  dsimp only
                  rcases hv_vals a with h | h | h
                  · left; rw [h, Rat.neg_zero]
                  · right; right; rw [h]
                  · right; left; rw [h, Rat.neg_neg],
                ⟨e.1, ?_⟩, fun w => ?_, hcost_neg⟩
              · unfold v uCycleVec; simp [he_mem]
              · unfold outFlow inFlow
                have ho : (fun a => if G.src a = w then -v a else 0) =
                    fun a => -(if G.src a = w then v a else 0) := by
                  funext a; by_cases hs : G.src a = w <;> simp [hs, Rat.neg_zero]
                have hi : (fun a => if G.dst a = w then -v a else 0) =
                    fun a => -(if G.dst a = w then v a else 0) := by
                  funext a; by_cases hd : G.dst a = w <;> simp [hd, Rat.neg_zero]
                rw [ho, hi, sumFin_neg, sumFin_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm,
                    ← Rat.sub_eq_add_neg]
                rw [show sumFin (fun a => if G.dst a = w then v a else 0) -
                    sumFin (fun a => if G.src a = w then v a else 0) = -(outFlow G v w - inFlow G v w) from by
                  unfold outFlow inFlow; rw [Rat.neg_sub]]
                rw [hv_cons w, Rat.neg_zero]
        · have hcost_pos : 0 < totalCost G c v := Rat.not_le.mp hcost_le
          have hfwd : ∃ a₀, v a₀ = 1 := by
            apply Classical.byContradiction
            intro hnofwd
            have hv_le0 : ∀ a, v a ≤ 0 := by
              intro a
              rcases hv_vals a with h | h | h
              · rw [h]; exact Rat.le_refl
              · exact absurd ⟨a, h⟩ hnofwd
              · rw [h]; exact (by decide : (-1 : Rat) ≤ 0)
            have hcost_le0 : totalCost G c v ≤ 0 := by
              rw [← sumFin_const_zero (n := G.numArcs)]
              apply sumFin_le_sumFin; intro a
              have hmul := Rat.mul_le_mul_of_nonneg_left (hv_le0 a) (hc a)
              rwa [Rat.mul_zero] at hmul
            exact absurd (rat_lt_of_lt_of_le hcost_pos hcost_le0) (Rat.lt_irrefl)
          rcases hfwd with ⟨a₀, ha₀⟩
          refine ⟨fun a => -v a, fun a ha => by dsimp only; rw [hv_supp a ha, Rat.neg_zero],
            fun a => by
              dsimp only
              rcases hv_vals a with h | h | h
              · left; rw [h, Rat.neg_zero]
              · right; right; rw [h]
              · right; left; rw [h, Rat.neg_neg],
            ⟨a₀, by dsimp only; rw [ha₀]⟩, fun w => ?_, ?_⟩
          · unfold outFlow inFlow
            have ho : (fun a => if G.src a = w then -v a else 0) =
                fun a => -(if G.src a = w then v a else 0) := by
              funext a; by_cases hs : G.src a = w <;> simp [hs, Rat.neg_zero]
            have hi : (fun a => if G.dst a = w then -v a else 0) =
                fun a => -(if G.dst a = w then v a else 0) := by
              funext a; by_cases hd : G.dst a = w <;> simp [hd, Rat.neg_zero]
            rw [ho, hi, sumFin_neg, sumFin_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm,
                ← Rat.sub_eq_add_neg]
            rw [show sumFin (fun a => if G.dst a = w then v a else 0) -
                sumFin (fun a => if G.src a = w then v a else 0) = -(outFlow G v w - inFlow G v w) from by
              unfold outFlow inFlow; rw [Rat.neg_sub]]
            rw [hv_cons w, Rat.neg_zero]
          · unfold totalCost
            have hfn : (fun a => c a * -v a) = fun a => -(c a * v a) := by
              funext a; exact Rat.mul_neg (c a) (v a)
            rw [hfn, sumFin_neg, Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_neg]
            exact Rat.le_of_lt hcost_pos
      rcases hd_ex with ⟨d, hd_supp, hd_vals, ⟨a₀, ha₀⟩, hd_cons, hd_cost⟩
      let blockBound : Fin G.numArcs → Rat := fun a => if d a = -1 then f a else 1 - f a
      let B : List (Fin G.numArcs) :=
        (List.finRange G.numArcs).filter (fun a => decide (d a = -1) || (decide (d a = 1) && L a))
      have hBne : B ≠ [] := by
        have ha₀_mem : a₀ ∈ B := by
          simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
            decide_eq_true_eq]
          exact Or.inl ha₀
        intro heq; rw [heq] at ha₀_mem; exact List.not_mem_nil ha₀_mem
      have hBpos : ∀ a ∈ B, 0 < blockBound a := by
        intro a ha
        simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at ha
        have hda_ne : d a ≠ 0 := by
          rcases ha with h | ⟨h, _⟩
          · rw [h]; decide
          · rw [h]; decide
        have hfa_free : freeArc G L f a = true := by
          by_cases ht : freeArc G L f a = true
          · exact ht
          · exact absurd (hd_supp a (Bool.eq_false_iff.mpr ht)) hda_ne
        rw [freeArc_iff] at hfa_free
        rcases ha with h | ⟨h, hL⟩
        · simp only [blockBound, h, ↓reduceIte]; exact hfa_free.1
        · have hne : d a ≠ -1 := by rw [h]; decide
          simp only [blockBound, hne, ↓reduceIte]
          have hlt := hfa_free.2 hL
          have hsub : 0 ≤ 1 - f a := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hlt)
          have hne0 : 1 - f a ≠ 0 := fun h0 => by
            have heq : 1 = f a := by
              have := congrArg (· + f a) h0
              rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
              exact this
            exact (Rat.ne_of_lt hlt) heq.symm
          exact Rat.lt_of_le_of_ne hsub (Ne.symm hne0)
      let lam := minOnList blockBound B hBne
      have hlam_pos : 0 < lam := minOnList_pos B hBne hBpos
      let f' : Fin G.numArcs → Rat := fun a => f a + lam * d a
      have hf'_feas : Feasible G s t₁ t₂ D L f' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a
          rcases hd_vals a with h0 | h1 | hm1
          · simp only [f', h0, Rat.mul_zero, Rat.add_zero]; exact hfeas.1 a
          · simp only [f', h1, Rat.mul_one]
            have hadd := (@Rat.add_le_add_right _ _ lam).mpr (hfeas.1 a)
            rw [Rat.zero_add] at hadd
            exact Rat.le_trans (Rat.le_of_lt hlam_pos) hadd
          · have ha_mem : a ∈ B := by
              simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
                decide_eq_true_eq]
              exact Or.inl hm1
            have hle := minOnList_le (f := blockBound) B hBne ha_mem
            simp only [blockBound, hm1, ↓reduceIte] at hle
            simp only [f', hm1, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
            exact (Rat.le_iff_sub_nonneg _ _).mp hle
        · intro a hLa
          rcases hd_vals a with h0 | h1 | hm1
          · simp only [f', h0, Rat.mul_zero, Rat.add_zero]; exact hfeas.2.1 a hLa
          · have ha_mem : a ∈ B := by
              simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq]
              exact Or.inr ⟨h1, hLa⟩
            have hle := minOnList_le (f := blockBound) B hBne ha_mem
            have hne : d a ≠ -1 := by rw [h1]; decide
            simp only [blockBound, hne, ↓reduceIte] at hle
            simp only [f', h1, Rat.mul_one]
            have hadd := (@Rat.add_le_add_left _ _ (f a)).mpr hle
            have hR : f a + (1 - f a) = 1 := by
              rw [Rat.sub_eq_add_neg, Rat.add_comm (1 : Rat), ← Rat.add_assoc,
                  Rat.add_neg_cancel, Rat.zero_add]
            rw [hR] at hadd
            exact hadd
          · simp only [f', hm1, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
            have hle : f a - lam ≤ f a := by
              rw [Rat.le_iff_sub_nonneg]
              have hdiff : f a - (f a - lam) = lam := by
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
                    ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
              rw [hdiff]; exact Rat.le_of_lt hlam_pos
            exact Rat.le_trans hle (hfeas.2.1 a hLa)
        · intro a; exact hfeas.2.2.1 a |> fun _ => by
            -- wait: hfeas.2.2.1 is ∀ a, 0 ≤ f a, we need ∀ a, 0 ≤ f' a
            rcases hd_vals a with h0 | h1 | hm1
            · simp only [f', h0, Rat.mul_zero, Rat.add_zero]; exact hfeas.1 a
            · simp only [f', h1, Rat.mul_one]
              have hadd := (@Rat.add_le_add_right _ _ lam).mpr (hfeas.1 a)
              rw [Rat.zero_add] at hadd
              exact Rat.le_trans (Rat.le_of_lt hlam_pos) hadd
            · have ha_mem : a ∈ B := by
                simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
                  decide_eq_true_eq]
                exact Or.inl hm1
              have hle := minOnList_le (f := blockBound) B hBne ha_mem
              simp only [blockBound, hm1, ↓reduceIte] at hle
              simp only [f', hm1, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
              exact (Rat.le_iff_sub_nonneg _ _).mp hle
        · intro w
          have hout : outFlow G f' w = outFlow G f w + lam * outFlow G d w := by
            unfold outFlow; rw [← sumFin_mul_left, ← sumFin_add]; congr 1; funext a
            by_cases hs : G.src a = w <;> simp [f', hs, Rat.add_zero, Rat.mul_zero]
          have hin : inFlow G f' w = inFlow G f w + lam * inFlow G d w := by
            unfold inFlow; rw [← sumFin_mul_left, ← sumFin_add]; congr 1; funext a
            by_cases hd : G.dst a = w <;> simp [f', hd, Rat.add_zero, Rat.mul_zero]
          rw [hout, hin]
          have hrearr : (outFlow G f w + lam * outFlow G d w) - (inFlow G f w + lam * inFlow G d w) =
              (outFlow G f w - inFlow G f w) + lam * (outFlow G d w - inFlow G d w) := by
            rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg,
                Rat.sub_eq_add_neg (outFlow G d w), Rat.mul_add, Rat.mul_neg,
                Rat.add_assoc, Rat.add_assoc]
            congr 1; rw [← Rat.add_assoc, Rat.add_comm (lam * outFlow G d w), Rat.add_assoc]
          rw [hrearr, hd_cons w, Rat.mul_zero, Rat.add_zero]
          exact hfeas.2.2.2 w
      have hf'_cost : totalCost G c f' ≤ totalCost G c f := by
        unfold totalCost
        have hfn : (fun a => c a * f' a) = fun a => c a * f a + lam * (c a * d a) := by
          funext a; simp only [f']
          rw [Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm (c a) lam, Rat.mul_assoc]
        rw [hfn, sumFin_add, sumFin_mul_left]
        have hmul : lam * totalCost G c d ≤ 0 := by
          have := Rat.mul_le_mul_of_nonneg_left hd_cost (Rat.le_of_lt hlam_pos)
          rwa [Rat.mul_zero] at this
        have hadd := (@Rat.add_le_add_left _ _ (totalCost G c f)).mpr hmul
        rwa [Rat.add_zero] at hadd
      have hf'_lt : countTrue (freeArc G L f') < countTrue (freeArc G L f) := by
        apply countTrue_lt_of_subset
        · intro a ha
          by_cases hfa : freeArc G L f a = true
          · exact hfa
          · have hda0 : d a = 0 := hd_supp a (Bool.eq_false_iff.mpr hfa)
            have hf'a : f' a = f a := by simp [f', hda0, Rat.mul_zero, Rat.add_zero]
            unfold freeArc at ha hfa ⊢
            rw [hf'a] at ha
            exact absurd ha hfa
        · rcases minOnList_attained (f := blockBound) B hBne with ⟨a_hit, ha_hit_mem, ha_hit_eq⟩
          have ha_hit_B := ha_hit_mem
          simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at ha_hit_B
          have hda_ne : d a_hit ≠ 0 := by
            rcases ha_hit_B with h | ⟨h, _⟩ <;> rw [h] <;> decide
          have ha_free : freeArc G L f a_hit = true := by
            by_cases ht : freeArc G L f a_hit = true
            · exact ht
            · exact absurd (hd_supp a_hit (Bool.eq_false_iff.mpr ht)) hda_ne
          refine ⟨a_hit, ha_free, ?_⟩
          rcases ha_hit_B with h | ⟨h, hL⟩
          · have hlam_eq : lam = f a_hit := by
              dsimp only [lam]; rw [← ha_hit_eq]; simp [blockBound, h]
            have hf'0 : f' a_hit = 0 := by
              simp [f', h, hlam_eq, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg, Rat.sub_self]
            simp [freeArc, hf'0, Rat.lt_irrefl]
          · have hne : d a_hit ≠ -1 := by rw [h]; decide
            have hlam_eq : lam = 1 - f a_hit := by
              dsimp only [lam]; rw [← ha_hit_eq]; simp [blockBound, hne]
            have hf'1 : f' a_hit = 1 := by
              simp only [f', h, Rat.mul_one, hlam_eq]
              rw [Rat.sub_eq_add_neg, Rat.add_comm (1 : Rat), ← Rat.add_assoc,
                  Rat.add_neg_cancel, Rat.zero_add]
            simp [freeArc, hf'1, hL, Rat.lt_irrefl]
      have hk' : countTrue (freeArc G L f') ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hf'_lt hk)
      rcases ih f' hk' hf'_feas with ⟨f'', hf''_feas, hf''_cost, hf''_for⟩
      exact ⟨f'', hf''_feas, Rat.le_trans hf''_cost hf'_cost, hf''_for⟩

/-! ### Finite Enumeration of Forest Flows and Global Optimality -/

/-- All functions `Fin n → Fin 3`. -/
def allFin3Fns : (n : Nat) → List (Fin n → Fin 3)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    (allFin3Fns n).flatMap (fun f =>
      ([0, 1, 2] : List (Fin 3)).map (fun val i => Fin.cases val f i))

theorem mem_allFin3Fns : ∀ (n : Nat) (f : Fin n → Fin 3), f ∈ allFin3Fns n := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [allFin3Fns, List.mem_singleton]
    funext i; exact i.elim0
  | succ n ih =>
    intro f
    simp only [allFin3Fns, List.mem_flatMap, List.mem_map]
    refine ⟨fun j => f j.succ, ih (fun j => f j.succ), f 0, ?_, ?_⟩
    · match h0 : f 0 with
      | ⟨0, _⟩ => exact List.mem_cons_self
      | ⟨1, _⟩ => exact List.mem_cons_of_mem _ List.mem_cons_self
      | ⟨2, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Classify each arc of a feasible flow `f` into `{0, 1, 2}`:
`0` if `f a = 0`, `1` if `L a = true ∧ f a = 1`, `2` if `freeArc G L f a = true`. -/
noncomputable def classify (G : Digraph) (L : Fin G.numArcs → Bool)
    (f : Fin G.numArcs → Rat) (a : Fin G.numArcs) : Fin 3 := by
  classical
  exact if f a = 0 then 0 else if L a = true ∧ f a = 1 then 1 else 2

private theorem classify_eq_two_iff (G : Digraph) (L : Fin G.numArcs → Bool)
    (f : Fin G.numArcs → Rat) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, L a = true → f a ≤ 1)
    (a : Fin G.numArcs) :
    classify G L f a = 2 ↔ freeArc G L f a = true := by
  classical
  unfold classify
  rw [freeArc_iff]
  by_cases h0 : f a = 0
  · constructor
    · intro h; simp only [h0, ↓reduceIte] at h; cases h
    · rintro ⟨hpos, _⟩; exact absurd h0 (Rat.ne_of_gt hpos)
  · have hpos : 0 < f a := Rat.lt_of_le_of_ne (hf0 a) (Ne.symm h0)
    by_cases hL : L a = true
    · by_cases h1 : f a = 1
      · constructor
        · intro h; simp only [hL, h1, ↓reduceIte, and_self] at h; cases h
        · rintro ⟨_, hlt⟩; exact absurd h1 (Rat.ne_of_lt (hlt hL))
      · have hlt : f a < 1 := Rat.lt_of_le_of_ne (hf1 a hL) h1
        have hne1 : ¬(L a = true ∧ f a = 1) := fun h => h1 h.2
        constructor
        · intro _; exact ⟨hpos, fun _ => hlt⟩
        · intro _; simp only [h0, hne1, ↓reduceIte]
    · have hneL : ¬(L a = true ∧ f a = 1) := fun h => hL h.1
      constructor
      · intro _; exact ⟨hpos, fun h => absurd h hL⟩
      · intro _; simp only [h0, hneL, ↓reduceIte]

/-- Two feasible forest flows with the same `classify` are identical. -/
theorem forest_flow_unique_of_classify (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (D : Rat) (L : Fin G.numArcs → Bool) (f g : Fin G.numArcs → Rat)
    (hf : Feasible G s t₁ t₂ D L f) (hg : Feasible G s t₁ t₂ D L g)
    (hfor : IsForest G (freeArc G L f))
    (hcls : classify G L f = classify G L g) :
    ∀ a, f a = g a := by
  classical
  have hfree_eq : ∀ a, freeArc G L f a = freeArc G L g a := by
    intro a
    have h1 := classify_eq_two_iff G L f hf.1 hf.2.1 a
    have h2 := classify_eq_two_iff G L g hg.1 hg.2.1 a
    have hca : classify G L f a = classify G L g a := congrFun hcls a
    cases hf_b : freeArc G L f a <;> cases hg_b : freeArc G L g a
    · rfl
    · have hc2 : classify G L g a = 2 := h2.mpr hg_b
      rw [← hca] at hc2
      exact absurd (h1.mp hc2) (by simp [hf_b])
    · have hc2 : classify G L f a = 2 := h1.mpr hf_b
      rw [hca] at hc2
      exact absurd (h2.mp hc2) (by simp [hg_b])
    · rfl
  let diff : Fin G.numArcs → Rat := fun a => f a - g a
  have hsupp : ∀ a, freeArc G L f a = false → diff a = 0 := by
    intro a ha
    have ha_g : freeArc G L g a = false := by rw [← hfree_eq a]; exact ha
    have hca : classify G L f a = classify G L g a := congrFun hcls a
    unfold classify at hca
    by_cases hf0 : f a = 0
    · simp only [hf0, ↓reduceIte] at hca
      by_cases hg0 : g a = 0
      · simp [diff, hf0, hg0, Rat.sub_self]
      · by_cases hg1 : L a = true ∧ g a = 1 <;> simp [hg0, hg1] at hca
    · by_cases hf1 : L a = true ∧ f a = 1
      · have hf10 : (1 : Rat) ≠ 0 := by decide
        simp only [hf1.1, hf1.2, hf10, ↓reduceIte, and_self] at hca
        by_cases hg0 : g a = 0
        · simp [hg0] at hca
        · by_cases hg1 : L a = true ∧ g a = 1
          · simp [diff, hf1.2, hg1.2, Rat.sub_self]
          · have hg1' : ¬(True ∧ g a = 1) := fun h => hg1 ⟨hf1.1, h.2⟩
            simp only [hg0, hg1', ↓reduceIte] at hca
            exact absurd hca (by decide)
      · have hcf2 : classify G L f a = 2 := by unfold classify; simp [hf0, hf1]
        have hfa_t : freeArc G L f a = true := (classify_eq_two_iff G L f hf.1 hf.2.1 a).mp hcf2
        rw [ha] at hfa_t; exact absurd hfa_t (by decide)
  have hcons : ∀ v, outFlow G diff v - inFlow G diff v = 0 := by
    intro v
    have hout : outFlow G diff v = outFlow G f v - outFlow G g v := by
      unfold outFlow; rw [← sumFin_sub]; congr 1; funext a
      by_cases hs : G.src a = v <;> simp [diff, hs, Rat.sub_self]
    have hin : inFlow G diff v = inFlow G f v - inFlow G g v := by
      unfold inFlow; rw [← sumFin_sub]; congr 1; funext a
      by_cases hd : G.dst a = v <;> simp [diff, hd, Rat.sub_self]
    rw [hout, hin]
    have hrearr : (outFlow G f v - outFlow G g v) - (inFlow G f v - inFlow G g v) =
        (outFlow G f v - inFlow G f v) - (outFlow G g v - inFlow G g v) := by
      rw [Rat.sub_eq_add_neg (outFlow G f v - outFlow G g v),
          Rat.sub_eq_add_neg (outFlow G f v), Rat.sub_eq_add_neg (inFlow G f v),
          Rat.neg_add, Rat.neg_neg,
          Rat.sub_eq_add_neg (outFlow G f v - inFlow G f v),
          Rat.sub_eq_add_neg (outFlow G g v),
          Rat.neg_add, Rat.neg_neg,
          Rat.sub_eq_add_neg (outFlow G f v),
          Rat.add_assoc, Rat.add_assoc]
      congr 1; rw [← Rat.add_assoc, Rat.add_comm (-outFlow G g v), Rat.add_assoc]
    rw [hrearr, hf.2.2.2 v, hg.2.2.2 v, Rat.sub_self]
  have hzero := forest_circ_zero G (countTrue (freeArc G L f)) (freeArc G L f) diff
    (Nat.le_refl _) hfor hsupp hcons
  intro a
  have ha0 := hzero a
  simp only [diff] at ha0
  have := congrArg (· + g a) ha0
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
  exact this

/-- Existence of a global optimal forest-supported flow `f*` in `Feasible`. -/
theorem exists_optimal_forest_flow (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (D : Rat) (L : Fin G.numArcs → Bool) (c : Fin G.numArcs → Rat)
    (hc : ∀ a, 0 ≤ c a) (f₀ : Fin G.numArcs → Rat) (hf₀ : Feasible G s t₁ t₂ D L f₀) :
    ∃ f_star, Feasible G s t₁ t₂ D L f_star ∧
      IsForest G (freeArc G L f_star) ∧
      totalCost G c f_star ≤ totalCost G c f₀ ∧
      ∀ f', Feasible G s t₁ t₂ D L f' → totalCost G c f_star ≤ totalCost G c f' := by
  classical
  let P (q : Fin G.numArcs → Fin 3) : Prop :=
    ∃ f, Feasible G s t₁ t₂ D L f ∧ IsForest G (freeArc G L f) ∧ classify G L f = q
  let costQ (q : Fin G.numArcs → Fin 3) : Rat :=
    if h : P q then totalCost G c (Classical.choose h) else 0
  have hne : ∃ q ∈ allFin3Fns G.numArcs, P q := by
    rcases exists_forest_flow_le G s t₁ t₂ D L c hc (countTrue (freeArc G L f₀)) f₀
        (Nat.le_refl _) hf₀ with ⟨f₁, hf₁, _, hf₁_for⟩
    exact ⟨classify G L f₁, mem_allFin3Fns G.numArcs _, f₁, hf₁, hf₁_for, rfl⟩
  rcases exists_min_on_list (allFin3Fns G.numArcs) P costQ hne with
    ⟨q_star, _, hP_star, hq_min⟩
  let f_star := Classical.choose hP_star
  have hf_star_spec := Classical.choose_spec hP_star
  have hmin_all : ∀ f', Feasible G s t₁ t₂ D L f' → totalCost G c f_star ≤ totalCost G c f' := by
    intro f' hf'
    rcases exists_forest_flow_le G s t₁ t₂ D L c hc (countTrue (freeArc G L f')) f'
        (Nat.le_refl _) hf' with ⟨f'', hf'', hf''_cost, hf''_for⟩
    let q'' := classify G L f''
    have hPq'' : P q'' := ⟨f'', hf'', hf''_for, rfl⟩
    have hle_q := hq_min q'' (mem_allFin3Fns G.numArcs q'') hPq''
    simp only [costQ, hP_star, hPq'', ↓reduceDIte] at hle_q
    have huniq := forest_flow_unique_of_classify G s t₁ t₂ D L
      (Classical.choose hPq'') f'' (Classical.choose_spec hPq'').1 hf''
      (Classical.choose_spec hPq'').2.1 (Classical.choose_spec hPq'').2.2
    have hcost_eq : totalCost G c (Classical.choose hPq'') = totalCost G c f'' := by
      unfold totalCost; congr 1; funext a; rw [huniq a]
    rw [hcost_eq] at hle_q
    exact Rat.le_trans hle_q hf''_cost
  exact ⟨f_star, hf_star_spec.1, hf_star_spec.2.1, hmin_all f₀ hf₀, hmin_all⟩

/-! ### Undirected Path `Π` in `F(f*)` for Fractional `θ ∈ (0, 1)` -/

/-- Undirected reachability from `u` to `v` in `S`. -/
def UReachable (G : Digraph) (S : Fin G.numArcs → Bool) (u v : Fin G.numVerts) : Prop :=
  ∃ W, IsUWalk G u v W ∧ ∀ e ∈ W, S e.1 = true

/-- Shorten any undirected walk `W` from `u` to `v` to a trail (with `Nodup` arc indices)
using only arcs of `W`. -/
theorem uWalk_to_uTrail (G : Digraph) (S : Fin G.numArcs → Bool) (u v : Fin G.numVerts)
    (W : List (Fin G.numArcs × Bool)) (hwalk : IsUWalk G u v W) (hS : ∀ e ∈ W, S e.1 = true) :
    ∃ P, IsUTrail G S u v P := by
  induction W generalizing u with
  | nil =>
    simp only [IsUWalk] at hwalk; subst hwalk
    refine ⟨[], rfl, ?_, ?_⟩
    · intro _ h; exact nomatch h
    · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons e es ih =>
    rcases hwalk with ⟨hsrc, hrest⟩
    rcases ih (uDst G e) hrest (fun f hf => hS f (List.mem_cons_of_mem e hf)) with
      ⟨P, hPwalk, hPS, hPnd⟩
    by_cases hu : u ∈ uWalkVertices G (uDst G e) P
    · rcases split_uWalk_at_vertex G (uDst G e) v u P hPwalk hu with ⟨P', hP'walk, hP'sub, _⟩
      -- Wait: we also need (uWalkVertices G u P').Nodup!
      -- If we strengthen split_uWalk_at_vertex or just use P's Nodup?
      -- Even simpler: let's prove uWalkVertices_nodup_of_split directly!
      have hdrop : ∀ (w : Fin G.numVerts) (Q : List (Fin G.numArcs × Bool)),
          IsUWalk G w v Q → (uWalkVertices G w Q).Nodup → u ∈ uWalkVertices G w Q →
          ∃ Q', IsUWalk G u v Q' ∧ (∀ f ∈ Q', f ∈ Q) ∧ (uWalkVertices G u Q').Nodup := by
        clear hPwalk hPnd hu hS hrest hsrc ih
        intro w Q hQw hQnd huQ
        induction Q generalizing w with
        | nil =>
          simp only [uWalkVertices, List.mem_singleton] at huQ
          simp only [IsUWalk] at hQw
          subst huQ; subst hQw
          refine ⟨[], rfl, ?_, ?_⟩
          · intro _ h; exact nomatch h
          · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
        | cons f fs ihQ =>
          simp only [uWalkVertices, List.mem_cons] at huQ
          rcases huQ with rfl | hu_fs
          · exact ⟨f :: fs, hQw, fun _ h => h, hQnd⟩
          · rcases hQw with ⟨_, hfrest⟩
            have hnd_fs := (List.nodup_cons.mp hQnd).2
            rcases ihQ (uDst G f) hfrest hnd_fs hu_fs with ⟨Q', hQ'w, hQ'sub, hQ'nd⟩
            exact ⟨Q', hQ'w, fun g hg => List.mem_cons_of_mem f (hQ'sub g hg), hQ'nd⟩
      rcases hdrop (uDst G e) P hPwalk hPnd hu with ⟨Q', hQ'w, hQ'sub, hQ'nd⟩
      exact ⟨Q', hQ'w, fun f hf => hPS f (hQ'sub f hf), hQ'nd⟩
    · refine ⟨e :: P, ⟨hsrc, hPwalk⟩, ?_, List.nodup_cons.mpr ⟨hu, hPnd⟩⟩
      intro f hf
      rcases List.mem_cons.mp hf with heq | hfP
      · rw [heq]; exact hS e List.mem_cons_self
      · exact hPS f hfP

/-- When `D = k + θ` with `0 < θ < 1`, there exists an undirected simple path `Π`
in `freeArc G L f*` from `s` to `t₁`. -/
theorem exists_theta_path (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (k : Int) (θ : Rat) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (L : Fin G.numArcs → Bool) (f_star : Fin G.numArcs → Rat)
    (hf : Feasible G s t₁ t₂ ((k : Rat) + θ) L f_star) :
    ∃ piPath : List (Fin G.numArcs × Bool),
      IsUWalk G s t₁ piPath ∧ (∀ e ∈ piPath, freeArc G L f_star e.1 = true) ∧ (piPath.map Prod.fst).Nodup := by
  classical
  let S := freeArc G L f_star
  by_cases hreach : UReachable G S s t₁
  · rcases hreach with ⟨W, hW, hWS⟩
    rcases uWalk_to_uTrail G S s t₁ W hW hWS with ⟨piPath, hPiw, hPiS, hPivnd⟩
    exact ⟨piPath, hPiw, hPiS, isUTrail_arcs_nodup ⟨hPiw, hPiS, hPivnd⟩⟩
  · exfalso
    let π : Fin G.numVerts → Rat := fun v => if UReachable G S s v then 1 else 0
    have hpot := sumFin_flow_potential G f_star π
    -- RHS is an integer because every arc crossing between R and V \ R has S a = false, hence f_star a ∈ {0, 1}
    have hrhs_int : ∃ z : Int, sumFin (fun a => f_star a * (π (G.src a) - π (G.dst a))) = (z : Rat) := by
      apply sumFin_int
      intro a
      by_cases hSa : S a = true
      · -- Both endpoints have same UReachable status!
        have heq_reach : UReachable G S s (G.src a) ↔ UReachable G S s (G.dst a) := by
          constructor
          · rintro ⟨W, hW, hWS⟩
            refine ⟨W ++ [(a, true)], isUWalk_append G s (G.src a) (G.dst a) W [(a, true)] hW ⟨rfl, rfl⟩, ?_⟩
            intro e he
            rcases List.mem_append.mp he with heW | hea
            · exact hWS e heW
            · simp only [List.mem_singleton] at hea; subst hea; exact hSa
          · rintro ⟨W, hW, hWS⟩
            refine ⟨W ++ [(a, false)], isUWalk_append G s (G.dst a) (G.src a) W [(a, false)] hW ⟨rfl, rfl⟩, ?_⟩
            intro e he
            rcases List.mem_append.mp he with heW | hea
            · exact hWS e heW
            · simp only [List.mem_singleton] at hea; subst hea; exact hSa
        have hπ_eq : π (G.src a) = π (G.dst a) := by
          by_cases h : UReachable G S s (G.src a)
          · simp [π, h, heq_reach.mp h]
          · have hd : ¬UReachable G S s (G.dst a) := fun h' => h (heq_reach.mpr h')
            simp [π, h, hd]
        exact ⟨0, by rw [hπ_eq, Rat.sub_self, Rat.mul_zero]; rfl⟩
      · have hSaf : S a = false := Bool.eq_false_iff.mpr hSa
        have hfa_int : ∃ z : Int, f_star a = (z : Rat) := by
          by_cases hf0 : f_star a = 0
          · exact ⟨0, hf0⟩
          · have hpos : 0 < f_star a := Rat.lt_of_le_of_ne (hf.1 a) (Ne.symm hf0)
            by_cases hL : L a = true
            · by_cases hf1 : f_star a = 1
              · exact ⟨1, hf1⟩
              · have hlt : f_star a < 1 := Rat.lt_of_le_of_ne (hf.2.1 a hL) hf1
                have hSt : S a = true := freeArc_iff.mpr ⟨hpos, fun _ => hlt⟩
                rw [hSaf] at hSt; exact absurd hSt (by decide)
            · have hSt : S a = true := freeArc_iff.mpr ⟨hpos, fun h => absurd h hL⟩
              rw [hSaf] at hSt; exact absurd hSt (by decide)
        rcases hfa_int with ⟨za, hza⟩
        have hπ_int : ∃ z : Int, π (G.src a) - π (G.dst a) = (z : Rat) := by
          by_cases h1 : UReachable G S s (G.src a) <;> by_cases h2 : UReachable G S s (G.dst a)
          · exact ⟨0, by simp [π, h1, h2, Rat.sub_self]⟩
          · exact ⟨1, by simp [π, h1, h2, rat_sub_zero]⟩
          · exact ⟨-1, by simp [π, h1, h2, Rat.sub_eq_add_neg, Rat.zero_add]⟩
          · exact ⟨0, by simp [π, h1, h2, Rat.sub_self]⟩
        rcases hπ_int with ⟨zp, hzp⟩
        exact ⟨za * zp, by rw [hza, hzp, Rat.intCast_mul]⟩
    -- LHS is k + θ or k + θ - 1 (not an integer!)
    have hs_reach : UReachable G S s s := ⟨[], rfl, fun _ h => nomatch h⟩
    have hlhs_eq : sumFin (fun v => (outFlow G f_star v - inFlow G f_star v) * π v) =
        ((k : Rat) + θ + 1) - (if UReachable G S s t₂ then 1 else 0) := by
      have hfn : (fun v => (outFlow G f_star v - inFlow G f_star v) * π v) =
          fun v => (if v = s then ((k : Rat) + θ + 1) else 0) -
                   (if v = t₂ then π t₂ else 0) := by
        funext v
        rw [hf.2.2.2 v]
        unfold netSupply
        have hst1 : s ≠ t₁ := fun heq => hreach (heq ▸ hs_reach)
        by_cases hvs : v = s <;> by_cases hvt1 : v = t₁ <;> by_cases hvt2 : v = t₂
        · exact absurd (hvs.symm.trans hvt1) hst1
        · exact absurd (hvs.symm.trans hvt1) hst1
        · have hst2 : s = t₂ := hvs.symm.trans hvt2
          rw [hvs, ← hst2]
          simp only [π, hst1, hs_reach, ↓reduceIte, rat_sub_zero, Rat.mul_one]
        · rw [hvs]
          simp only [π, hst1, hvs ▸ hvt2, hs_reach, ↓reduceIte, rat_sub_zero, Rat.mul_one]
        · have ht12 : t₁ = t₂ := hvt1.symm.trans hvt2
          rw [hvt1, ← ht12]
          simp only [π, hreach, ↓reduceIte, Rat.mul_zero, hvt1 ▸ hvs, Rat.sub_self]
        · rw [hvt1]
          simp only [π, hreach, ↓reduceIte, Rat.mul_zero, hvt1 ▸ hvs, hvt1 ▸ hvt2, Rat.sub_self]
        · rw [hvt2]
          simp only [π, hvt2 ▸ hvs, hvt2 ▸ hvt1, ↓reduceIte, Rat.sub_eq_add_neg,
            Rat.neg_zero, Rat.zero_add, Rat.neg_mul, Rat.one_mul]
        · simp only [hvs, hvt1, hvt2, ↓reduceIte, Rat.sub_self, Rat.zero_mul]
      rw [hfn, sumFin_sub, sumFin_ite_eq s (fun _ => (k : Rat) + θ + 1),
          sumFin_ite_eq t₂ (fun _ => π t₂)]
    rw [hpot] at hlhs_eq
    rcases hrhs_int with ⟨z, hz⟩
    rw [hz] at hlhs_eq
    -- From (z : Rat) = k + θ + 1 - (0 or 1), deduce θ is an integer, contradicting 0 < θ < 1!
    have hθ_int : ∃ m : Int, θ = (m : Rat) := by
      by_cases ht2 : UReachable G S s t₂
      · simp only [ht2, ↓reduceIte] at hlhs_eq
        refine ⟨z - k, ?_⟩
        rw [Rat.intCast_sub]
        have h1 : (k : Rat) + θ + 1 - 1 = (k : Rat) + θ := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        rw [h1] at hlhs_eq
        rw [hlhs_eq, Rat.sub_eq_add_neg, Rat.add_comm (k : Rat) θ, Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero]
      · simp only [ht2, ↓reduceIte] at hlhs_eq
        rw [rat_sub_zero] at hlhs_eq
        refine ⟨z - k - 1, ?_⟩
        rw [Rat.intCast_sub, Rat.intCast_sub, hlhs_eq, Rat.intCast_one]
        rw [Rat.sub_eq_add_neg ((k : Rat) + θ + 1 - (k : Rat)),
            Rat.sub_eq_add_neg ((k : Rat) + θ + 1),
            Rat.add_assoc ((k : Rat) + θ) 1,
            Rat.add_comm ((k : Rat) + θ) (1 + -(k : Rat)),
            Rat.add_assoc 1 (-(k : Rat)) ((k : Rat) + θ),
            ← Rat.add_assoc (-(k : Rat)) (k : Rat) θ,
            Rat.neg_add_cancel, Rat.zero_add,
            Rat.add_comm 1 θ, Rat.add_assoc θ 1,
            Rat.add_neg_cancel, Rat.add_zero]
    rcases hθ_int with ⟨m, rfl⟩
    have hm0 : (0 : Int) < m := Rat.intCast_lt_intCast.mp (by simpa using hθ0)
    have hm1 : m < (1 : Int) := Rat.intCast_lt_intCast.mp (by simpa using hθ1)
    omega

end GoemansTwoTerminal

