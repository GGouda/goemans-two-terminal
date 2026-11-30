import GoemansTwoTerminal.Forest

/-!
# Residual Graph and Bellman-Ford Potentials

Proves:
- `no_neg_residual_cycle`: an optimal flow `f*` in `Feasible` has no negative-cost
  closed residual walk.
- `bellman_ford_potentials`: existence of vertex potentials `π : Fin G.numVerts → Rat`
  such that `c^π a := c a + π (G.src a) - π (G.dst a)` satisfies:
  - `0 < f* a → c^π a ≤ 0`
  - `freeArc G L f* a = true → c^π a = 0`
-/

namespace GoemansTwoTerminal

/-- Residual edge predicate for `(a, dir)`:
`dir = true` is a forward arc (valid iff `L a = false ∨ f a < 1`);
`dir = false` is a backward arc (valid iff `0 < f a`). -/
def isResEdge (L : Fin n → Bool) (f : Fin n → Rat) (e : Fin n × Bool) : Prop :=
  if e.2 then (L e.1 = false ∨ f e.1 < 1) else 0 < f e.1

/-- Cost of a residual edge: `c a` for forward, `-c a` for backward. -/
def resCost (c : Fin n → Rat) (e : Fin n × Bool) : Rat :=
  if e.2 then c e.1 else -c e.1

/-- Total residual cost of a walk `W`. -/
def resWalkCost (c : Fin n → Rat) (W : List (Fin n × Bool)) : Rat :=
  W.foldl (fun acc e => acc + resCost c e) 0

theorem resWalkCost_nil (c : Fin n → Rat) : resWalkCost c [] = 0 := rfl

theorem resWalkCost_cons (c : Fin n → Rat) (e : Fin n × Bool) (es : List (Fin n × Bool)) :
    resWalkCost c (e :: es) = resCost c e + resWalkCost c es := by
  unfold resWalkCost
  simp only [List.foldl_cons, Rat.zero_add]
  exact foldl_add_init es (resCost c) (resCost c e)

theorem resWalkCost_append (c : Fin n → Rat) (W₁ W₂ : List (Fin n × Bool)) :
    resWalkCost c (W₁ ++ W₂) = resWalkCost c W₁ + resWalkCost c W₂ := by
  induction W₁ with
  | nil => simp [resWalkCost_nil, Rat.zero_add]
  | cons e es ih =>
    rw [List.cons_append, resWalkCost_cons, resWalkCost_cons, ih, Rat.add_assoc]

/-- For a walk `W` with `Nodup` arc indices, `totalCost G c (uCycleVec W) = resWalkCost c W`. -/
theorem totalCost_uCycleVec (G : Digraph) (c : Fin G.numArcs → Rat)
    (W : List (Fin G.numArcs × Bool)) (hnd : (W.map Prod.fst).Nodup) :
    totalCost G c (uCycleVec W) = resWalkCost c W := by
  unfold totalCost
  induction W with
  | nil =>
    rw [resWalkCost_nil]
    have h0 : (fun a => c a * uCycleVec ([] : List (Fin G.numArcs × Bool)) a) = fun _ => 0 := by
      funext a; simp [uCycleVec, Rat.mul_zero]
    rw [h0, sumFin_const_zero]
  | cons e es ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hne : e.1 ∉ es.map Prod.fst := (List.nodup_cons.mp hnd).1
    rw [resWalkCost_cons, ← ih hnd']
    have hvec : uCycleVec (e :: es) =
        fun a => (if a = e.1 then (if e.2 then 1 else -1) else 0) + uCycleVec es a := by
      funext a
      unfold uCycleVec
      by_cases ha : a = e.1
      · subst ha
        have hnotT : (e.1, true) ∉ es := fun h => hne (List.mem_map.mpr ⟨_, h, rfl⟩)
        have hnotF : (e.1, false) ∉ es := fun h => hne (List.mem_map.mpr ⟨_, h, rfl⟩)
        cases h2 : e.2
        · have he : e = (e.1, false) := Prod.ext rfl h2
          rw [he]; simp [hnotT, hnotF, Rat.add_zero]
        · have he : e = (e.1, true) := Prod.ext rfl h2
          rw [he]; simp [hnotT, hnotF, Rat.add_zero]
      · have hneT : (a, true) ≠ e := fun h => ha (congrArg Prod.fst h)
        have hneF : (a, false) ≠ e := fun h => ha (congrArg Prod.fst h)
        simp [ha, hneT, hneF, Rat.zero_add]
    have hsplit : (fun a => c a * uCycleVec (e :: es) a) =
        fun a => (if a = e.1 then resCost c e else 0) + c a * uCycleVec es a := by
      funext a
      rw [hvec, Rat.mul_add]
      by_cases ha : a = e.1
      · subst ha
        cases h2 : e.2 <;> simp [resCost, h2, Rat.mul_neg, Rat.mul_one]
      · simp [ha, Rat.mul_zero, Rat.zero_add]
    rw [hsplit, sumFin_add, sumFin_ite_eq e.1 (fun _ => resCost c e)]

/-- Helper: splitting a list at a duplicate element `a` of `W.map Prod.fst`. -/
private theorem split_dup_arc {n : Nat} (W : List (Fin n × Bool))
    (hdup : ¬ (W.map Prod.fst).Nodup) :
    ∃ (W₁ W₂ W₃ : List (Fin n × Bool)) (e₁ e₂ : Fin n × Bool),
      W = W₁ ++ [e₁] ++ W₂ ++ [e₂] ++ W₃ ∧ e₁.1 = e₂.1 := by
  induction W with
  | nil => exact absurd List.nodup_nil hdup
  | cons e es ih =>
    by_cases he : e.1 ∈ es.map Prod.fst
    · rcases List.mem_map.mp he with ⟨e₂, he₂_mem, he₂_eq⟩
      rcases List.append_of_mem he₂_mem with ⟨W₂, W₃, rfl⟩
      exact ⟨[], W₂, W₃, e, e₂, by simp, he₂_eq.symm⟩
    · have hnd_es : ¬ (es.map Prod.fst).Nodup := fun h =>
        hdup (List.nodup_cons.mpr ⟨he, h⟩)
      rcases ih hnd_es with ⟨W₁, W₂, W₃, e₁, e₂, rfl, heq⟩
      exact ⟨e :: W₁, W₂, W₃, e₁, e₂, by simp [List.cons_append], heq⟩

/-- Any negative-cost closed residual walk contains a negative-cost closed residual walk
with `Nodup` arc indices. -/
theorem neg_res_cycle_to_nodup (G : Digraph) (L : Fin G.numArcs → Bool)
    (c : Fin G.numArcs → Rat) (f : Fin G.numArcs → Rat) :
    ∀ (k : Nat) (u : Fin G.numVerts) (W : List (Fin G.numArcs × Bool)),
      W.length ≤ k → W ≠ [] → IsUWalk G u u W →
      (∀ e ∈ W, isResEdge L f e) → resWalkCost c W < 0 →
      ∃ (w : Fin G.numVerts) (C : List (Fin G.numArcs × Bool)),
        C ≠ [] ∧ IsUWalk G w w C ∧ (∀ e ∈ C, isResEdge L f e) ∧
        (C.map Prod.fst).Nodup ∧ resWalkCost c C < 0 := by
  intro k
  induction k with
  | zero => intro u W hk hne; cases W <;> simp at hk hne
  | succ k ih =>
    intro u W hk hne hwalk hres hcost
    classical
    by_cases hnd : (W.map Prod.fst).Nodup
    · exact ⟨u, W, hne, hwalk, hres, hnd, hcost⟩
    · rcases split_dup_arc W hnd with ⟨W₁, W₂, W₃, e₁, e₂, rfl, harc⟩
      -- Track intermediate vertices along W₁ ++ [e₁] ++ W₂ ++ [e₂] ++ W₃
      have hsplit_walk : ∀ (x y : Fin G.numVerts) (A B : List (Fin G.numArcs × Bool)),
          IsUWalk G x y (A ++ B) → ∃ z, IsUWalk G x z A ∧ IsUWalk G z y B := by
        intro x y A B hAB
        induction A generalizing x with
        | nil => exact ⟨x, rfl, hAB⟩
        | cons a as iha =>
          rcases hAB with ⟨hasrc, harest⟩
          rcases iha (uDst G a) harest with ⟨z, hzA, hzB⟩
          exact ⟨z, ⟨hasrc, hzA⟩, hzB⟩
      rcases hsplit_walk u u (W₁ ++ [e₁]) (W₂ ++ [e₂] ++ W₃) (by simpa [List.append_assoc] using hwalk) with
        ⟨v₁, hW1e1, hrest1⟩
      rcases hsplit_walk u v₁ W₁ [e₁] hW1e1 with ⟨u₁, hW1, he1w⟩
      rcases hsplit_walk v₁ u (W₂ ++ [e₂]) W₃ (by simpa [List.append_assoc] using hrest1) with
        ⟨v₂, hW2e2, hW3⟩
      rcases hsplit_walk v₁ v₂ W₂ [e₂] hW2e2 with ⟨u₂, hW2, he2w⟩
      have he1_src : uSrc G e₁ = u₁ := he1w.1
      have he1_dst : uDst G e₁ = v₁ := he1w.2
      have he2_src : uSrc G e₂ = u₂ := he2w.1
      have he2_dst : uDst G e₂ = v₂ := he2w.2
      have hcost_split : resWalkCost c (W₁ ++ [e₁] ++ W₂ ++ [e₂] ++ W₃) =
          resWalkCost c W₁ + resCost c e₁ + resWalkCost c W₂ + resCost c e₂ + resWalkCost c W₃ := by
        simp only [resWalkCost_append, resWalkCost_cons, resWalkCost_nil, Rat.add_zero]
      rw [hcost_split] at hcost
      by_cases hdir : e₁.2 = e₂.2
      · -- Same direction: e₁ = e₂! So [e₁] ++ W₂ is closed (v₁ = v₂? Wait: u₁ = u₂ and v₁ = v₂!)
        have heq_e : e₁ = e₂ := Prod.ext harc hdir
        subst heq_e
        have hu12 : u₁ = u₂ := by rw [← he1_src, ← he2_src]
        have hv12 : v₁ = v₂ := by rw [← he1_dst, ← he2_dst]
        -- Loop 1: [e₁] ++ W₂ from u₁ to u₂ (= u₁)
        have hloop1 : IsUWalk G u₁ u₁ ([e₁] ++ W₂) := by
          refine ⟨he1_src, ?_⟩
          rw [he1_dst, hu12]; exact hW2
        -- Loop 2: W₁ ++ [e₁] ++ W₃ from u to u
        have hloop2 : IsUWalk G u u (W₁ ++ [e₁] ++ W₃) := by
          refine isUWalk_append G u v₁ u (W₁ ++ [e₁]) W₃ hW1e1 ?_
          rw [hv12]; exact hW3
        have hsum_neg : resWalkCost c ([e₁] ++ W₂) + resWalkCost c (W₁ ++ [e₁] ++ W₃) < 0 := by
          have heq : resWalkCost c ([e₁] ++ W₂) + resWalkCost c (W₁ ++ [e₁] ++ W₃) =
              resWalkCost c W₁ + resCost c e₁ + resWalkCost c W₂ + resCost c e₁ + resWalkCost c W₃ := by
            simp only [resWalkCost_append, resWalkCost_cons, resWalkCost_nil, Rat.add_zero]
            have hA : resCost c e₁ + resWalkCost c W₂ + (resWalkCost c W₁ + resCost c e₁ + resWalkCost c W₃) =
                resWalkCost c W₁ + resCost c e₁ + (resWalkCost c W₂ + resCost c e₁) + resWalkCost c W₃ := by
              rw [Rat.add_comm (resCost c e₁ + resWalkCost c W₂),
                  Rat.add_assoc (resWalkCost c W₁ + resCost c e₁) (resWalkCost c W₃),
                  Rat.add_comm (resWalkCost c W₃) (resCost c e₁ + resWalkCost c W₂),
                  Rat.add_comm (resCost c e₁) (resWalkCost c W₂),
                  ← Rat.add_assoc (resWalkCost c W₁ + resCost c e₁)]
            rw [hA, ← Rat.add_assoc (resWalkCost c W₁ + resCost c e₁) (resWalkCost c W₂) (resCost c e₁)]
          rw [heq]; exact hcost
        have hlen1 : ([e₁] ++ W₂).length ≤ k := by
          simp only [List.length_append, List.length_singleton] at hk ⊢; omega
        have hlen2 : (W₁ ++ [e₁] ++ W₃).length ≤ k := by
          simp only [List.length_append, List.length_singleton] at hk ⊢; omega
        by_cases hc1 : resWalkCost c ([e₁] ++ W₂) < 0
        · refine ih u₁ ([e₁] ++ W₂) hlen1 (by simp) hloop1 (fun e he => hres e ?_) hc1
          simp only [List.mem_append, List.mem_singleton] at he ⊢
          rcases he with rfl | he2
          · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
          · exact Or.inl (Or.inl (Or.inr he2))
        · have hc1_le : 0 ≤ resWalkCost c ([e₁] ++ W₂) := Rat.not_lt.mp hc1
          have hc2 : resWalkCost c (W₁ ++ [e₁] ++ W₃) < 0 := by
            by_cases hc2' : resWalkCost c (W₁ ++ [e₁] ++ W₃) < 0
            · exact hc2'
            · have hc2_le := Rat.not_lt.mp hc2'
              have hsum0 : 0 ≤ resWalkCost c ([e₁] ++ W₂) + resWalkCost c (W₁ ++ [e₁] ++ W₃) := by
                have := (@Rat.add_le_add_left _ _ (resWalkCost c ([e₁] ++ W₂))).mpr hc2_le
                rw [Rat.add_zero] at this; exact Rat.le_trans hc1_le this
              exact absurd (rat_lt_of_lt_of_le hsum_neg hsum0) (Rat.lt_irrefl)
          refine ih u (W₁ ++ [e₁] ++ W₃) hlen2 (by simp) hloop2 (fun e he => hres e ?_) hc2
          simp only [List.mem_append, List.mem_singleton] at he ⊢
          rcases he with (he1 | rfl) | he3
          · exact Or.inl (Or.inl (Or.inl (Or.inl he1)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
          · exact Or.inr he3
      · -- Opposite directions: resCost c e₁ + resCost c e₂ = 0!
        have he2_eq : e₂ = (e₁.1, !e₁.2) := by
          cases h1 : e₁.2 <;> cases h2 : e₂.2 <;> simp_all [Prod.ext_iff]
        have hu2v1 : u₂ = v₁ := by
          rw [← he2_src, ← he1_dst, he2_eq]
          cases h1 : e₁.2 <;> simp [uSrc, uDst, h1]
        have hv2u1 : v₂ = u₁ := by
          rw [← he2_dst, ← he1_src, he2_eq]
          cases h1 : e₁.2 <;> simp [uSrc, uDst, h1]
        have hcost12 : resCost c e₁ + resCost c e₂ = 0 := by
          rw [he2_eq]; cases h1 : e₁.2 <;> simp [resCost, h1, Rat.add_neg_cancel, Rat.neg_add_cancel]
        have hsum_neg : resWalkCost c W₂ + resWalkCost c (W₁ ++ W₃) < 0 := by
          have heq : resWalkCost c W₂ + resWalkCost c (W₁ ++ W₃) =
              resWalkCost c W₁ + resCost c e₁ + resWalkCost c W₂ + resCost c e₂ + resWalkCost c W₃ := by
            rw [resWalkCost_append]
            have h1 : resWalkCost c W₁ + resCost c e₁ + resWalkCost c W₂ + resCost c e₂ + resWalkCost c W₃ =
                (resWalkCost c W₂ + (resWalkCost c W₁ + resWalkCost c W₃)) + (resCost c e₁ + resCost c e₂) := by
              rw [Rat.add_assoc (resWalkCost c W₁) (resCost c e₁) (resWalkCost c W₂),
                  Rat.add_comm (resCost c e₁) (resWalkCost c W₂),
                  ← Rat.add_assoc (resWalkCost c W₁) (resWalkCost c W₂),
                  Rat.add_comm (resWalkCost c W₁) (resWalkCost c W₂),
                  Rat.add_assoc (resWalkCost c W₂ + resWalkCost c W₁) (resCost c e₁) (resCost c e₂),
                  Rat.add_assoc (resWalkCost c W₂ + resWalkCost c W₁) (resCost c e₁ + resCost c e₂) (resWalkCost c W₃),
                  Rat.add_comm (resCost c e₁ + resCost c e₂) (resWalkCost c W₃),
                  ← Rat.add_assoc (resWalkCost c W₂ + resWalkCost c W₁) (resWalkCost c W₃),
                  Rat.add_assoc (resWalkCost c W₂) (resWalkCost c W₁) (resWalkCost c W₃)]
            rw [h1, hcost12, Rat.add_zero]
          rw [heq]; exact hcost
        have hloop2 : IsUWalk G v₁ v₁ W₂ := by rw [hu2v1] at hW2; exact hW2
        have hloop13 : IsUWalk G u u (W₁ ++ W₃) := by
          refine isUWalk_append G u u₁ u W₁ W₃ hW1 ?_
          rw [← hv2u1]; exact hW3
        have hlen2 : W₂.length ≤ k := by
          simp only [List.length_append, List.length_singleton] at hk; omega
        have hlen13 : (W₁ ++ W₃).length ≤ k := by
          simp only [List.length_append, List.length_singleton] at hk ⊢; omega
        by_cases hc2 : resWalkCost c W₂ < 0
        · have hW2ne : W₂ ≠ [] := fun heq => by
            rw [heq, resWalkCost_nil] at hc2; exact Rat.lt_irrefl hc2
          refine ih v₁ W₂ hlen2 hW2ne hloop2 (fun e he => hres e ?_) hc2
          simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr he))
        · have hc2_le : 0 ≤ resWalkCost c W₂ := Rat.not_lt.mp hc2
          have hc13 : resWalkCost c (W₁ ++ W₃) < 0 := by
            by_cases hc13' : resWalkCost c (W₁ ++ W₃) < 0
            · exact hc13'
            · have hc13_le := Rat.not_lt.mp hc13'
              have hsum0 : 0 ≤ resWalkCost c W₂ + resWalkCost c (W₁ ++ W₃) := by
                have := (@Rat.add_le_add_left _ _ (resWalkCost c W₂)).mpr hc13_le
                rw [Rat.add_zero] at this; exact Rat.le_trans hc2_le this
              exact absurd (rat_lt_of_lt_of_le hsum_neg hsum0) (Rat.lt_irrefl)
          have hW13ne : W₁ ++ W₃ ≠ [] := fun heq => by
            rw [heq, resWalkCost_nil] at hc13; exact Rat.lt_irrefl hc13
          refine ih u (W₁ ++ W₃) hlen13 hW13ne hloop13 (fun e he => hres e ?_) hc13
          simp only [List.mem_append] at he ⊢
          rcases he with he1 | he3
          · exact Or.inl (Or.inl (Or.inl (Or.inl he1)))
          · exact Or.inr he3

/-- Optimality of `f*` in `Feasible` implies no negative-cost closed residual walk. -/
theorem no_neg_residual_cycle (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (D : Rat) (L : Fin G.numArcs → Bool) (c : Fin G.numArcs → Rat)
    (hc : ∀ a, 0 ≤ c a) (f_star : Fin G.numArcs → Rat)
    (hf : Feasible G s t₁ t₂ D L f_star)
    (hopt : ∀ f', Feasible G s t₁ t₂ D L f' → totalCost G c f_star ≤ totalCost G c f')
    (u : Fin G.numVerts) (W : List (Fin G.numArcs × Bool))
    (hwalk : IsUWalk G u u W) (hres : ∀ e ∈ W, isResEdge L f_star e) :
    0 ≤ resWalkCost c W := by
  apply Rat.not_lt.mp
  intro hneg
  have hWne : W ≠ [] := fun heq => by
    rw [heq, resWalkCost_nil] at hneg; exact Rat.lt_irrefl hneg
  rcases neg_res_cycle_to_nodup G L c f_star W.length u W (Nat.le_refl _) hWne hwalk hres hneg with
    ⟨w, C, hCne, hCwalk, hCres, hCnd, hCneg⟩
  let d := uCycleVec C
  have hd_cons := uCycleVec_conservation G C hCnd hCwalk
  have hd_cost : totalCost G c d < 0 := by
    rw [totalCost_uCycleVec G c C hCnd]; exact hCneg
  have hd_vals : ∀ a, d a = 0 ∨ d a = 1 ∨ d a = -1 := by
    intro a; unfold d uCycleVec
    by_cases h1 : (a, true) ∈ C <;> by_cases h2 : (a, false) ∈ C <;> simp [h1, h2]
  have ha0_ex : ∃ a₀, d a₀ = -1 := by
    apply Classical.byContradiction
    intro hnobwd
    have hd_nonneg : ∀ a, 0 ≤ d a := by
      intro a
      rcases hd_vals a with h | h | h
      · rw [h]; exact Rat.le_refl
      · rw [h]; exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
      · exact absurd ⟨a, h⟩ hnobwd
    have h0 : 0 ≤ totalCost G c d := sumFin_nonneg (fun a => Rat.mul_nonneg (hc a) (hd_nonneg a))
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hd_cost h0)
  rcases ha0_ex with ⟨a₀, ha₀⟩
  let blockBound : Fin G.numArcs → Rat := fun a => if d a = -1 then f_star a else 1 - f_star a
  let B : List (Fin G.numArcs) :=
    (List.finRange G.numArcs).filter (fun a => decide (d a = -1) || (decide (d a = 1) && L a))
  have hBne : B ≠ [] := by
    have hm : a₀ ∈ B := by
      simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl ha₀
    intro heq; rw [heq] at hm; exact List.not_mem_nil hm
  have hBpos : ∀ a ∈ B, 0 < blockBound a := by
    intro a ha
    simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases ha with h | ⟨h, hL⟩
    · have hmem : (a, false) ∈ C := by
        unfold d uCycleVec at h
        by_cases h1 : (a, true) ∈ C <;> by_cases h2 : (a, false) ∈ C
        · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
        · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
        · exact h2
        · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (by decide)
      have hres_a := hCres (a, false) hmem
      simp only [isResEdge, Bool.false_eq_true, ↓reduceIte] at hres_a
      simp only [blockBound, h, ↓reduceIte]; exact hres_a
    · have hmem : (a, true) ∈ C := by
        unfold d uCycleVec at h
        by_cases h1 : (a, true) ∈ C
        · exact h1
        · by_cases h2 : (a, false) ∈ C
          · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (by decide)
          · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (by decide)
      have hres_a := hCres (a, true) hmem
      simp only [isResEdge, ↓reduceIte] at hres_a
      have hlt : f_star a < 1 := by
        rcases hres_a with hLf | hlt
        · rw [hL] at hLf; exact absurd hLf (by decide)
        · exact hlt
      have hne : d a ≠ -1 := by rw [h]; decide
      simp only [blockBound, hne, ↓reduceIte]
      have hsub : 0 ≤ 1 - f_star a := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt hlt)
      have hne0 : 1 - f_star a ≠ 0 := fun h0 => by
        have heq : 1 = f_star a := by
          have := congrArg (· + f_star a) h0
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
          exact this
        exact (Rat.ne_of_lt hlt) heq.symm
      exact Rat.lt_of_le_of_ne hsub (Ne.symm hne0)
  let lam := minOnList blockBound B hBne
  have hlam_pos : 0 < lam := minOnList_pos B hBne hBpos
  let f' : Fin G.numArcs → Rat := fun a => f_star a + lam * d a
  have hf'_feas : Feasible G s t₁ t₂ D L f' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      rcases hd_vals a with h0 | h1 | hm1
      · simp only [f', h0, Rat.mul_zero, Rat.add_zero]; exact hf.1 a
      · simp only [f', h1, Rat.mul_one]
        have hadd := (@Rat.add_le_add_right _ _ lam).mpr (hf.1 a)
        rw [Rat.zero_add] at hadd; exact Rat.le_trans (Rat.le_of_lt hlam_pos) hadd
      · have hm : a ∈ B := by
          simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl hm1
        have hle := minOnList_le (f := blockBound) B hBne hm
        simp only [blockBound, hm1, ↓reduceIte] at hle
        simp only [f', hm1, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
        exact (Rat.le_iff_sub_nonneg _ _).mp hle
    · intro a hLa
      rcases hd_vals a with h0 | h1 | hm1
      · simp only [f', h0, Rat.mul_zero, Rat.add_zero]; exact hf.2.1 a hLa
      · have hm : a ∈ B := by
          simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨h1, hLa⟩
        have hle := minOnList_le (f := blockBound) B hBne hm
        have hne : d a ≠ -1 := by rw [h1]; decide
        simp only [blockBound, hne, ↓reduceIte] at hle
        simp only [f', h1, Rat.mul_one]
        have hadd := (@Rat.add_le_add_left _ _ (f_star a)).mpr hle
        have hR : f_star a + (1 - f_star a) = 1 := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm (1 : Rat), ← Rat.add_assoc,
              Rat.add_neg_cancel, Rat.zero_add]
        rwa [hR] at hadd
      · simp only [f', hm1, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
        have hle : f_star a - lam ≤ f_star a := by
          rw [Rat.le_iff_sub_nonneg]
          have hdiff : f_star a - (f_star a - lam) = lam := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
                ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hdiff]; exact Rat.le_of_lt hlam_pos
        exact Rat.le_trans hle (hf.2.1 a hLa)
    · intro a
      rcases hd_vals a with h0 | h1 | hm1
      · simp only [f', h0, Rat.mul_zero, Rat.add_zero]; exact hf.1 a
      · simp only [f', h1, Rat.mul_one]
        have hadd := (@Rat.add_le_add_right _ _ lam).mpr (hf.1 a)
        rw [Rat.zero_add] at hadd; exact Rat.le_trans (Rat.le_of_lt hlam_pos) hadd
      · have hm : a ∈ B := by
          simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl hm1
        have hle := minOnList_le (f := blockBound) B hBne hm
        simp only [blockBound, hm1, ↓reduceIte] at hle
        simp only [f', hm1, Rat.mul_neg, Rat.mul_one, ← Rat.sub_eq_add_neg]
        exact (Rat.le_iff_sub_nonneg _ _).mp hle
    · intro v
      have hout : outFlow G f' v = outFlow G f_star v + lam * outFlow G d v := by
        unfold outFlow; rw [← sumFin_mul_left, ← sumFin_add]; congr 1; funext a
        by_cases hs : G.src a = v <;> simp [f', hs, Rat.add_zero, Rat.mul_zero]
      have hin : inFlow G f' v = inFlow G f_star v + lam * inFlow G d v := by
        unfold inFlow; rw [← sumFin_mul_left, ← sumFin_add]; congr 1; funext a
        by_cases hd : G.dst a = v <;> simp [f', hd, Rat.add_zero, Rat.mul_zero]
      rw [hout, hin]
      have hrearr : (outFlow G f_star v + lam * outFlow G d v) -
          (inFlow G f_star v + lam * inFlow G d v) =
          (outFlow G f_star v - inFlow G f_star v) + lam * (outFlow G d v - inFlow G d v) := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg (outFlow G d v), Rat.mul_add, Rat.mul_neg,
            Rat.add_assoc, Rat.add_assoc]
        congr 1; rw [← Rat.add_assoc, Rat.add_comm (lam * outFlow G d v), Rat.add_assoc]
      rw [hrearr, hd_cons v, Rat.mul_zero, Rat.add_zero]
      exact hf.2.2.2 v
  have hf'_cost : totalCost G c f' < totalCost G c f_star := by
    unfold totalCost
    have hfn : (fun a => c a * f' a) = fun a => c a * f_star a + lam * (c a * d a) := by
      funext a; simp only [f']; rw [Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm (c a) lam, Rat.mul_assoc]
    rw [hfn, sumFin_add, sumFin_mul_left]
    have hmul : lam * totalCost G c d < 0 := by
      have hle := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hd_cost) (Rat.le_of_lt hlam_pos)
      rw [Rat.mul_zero] at hle
      have hne0 : lam * totalCost G c d ≠ 0 := by
        intro h0
        have := Rat.mul_eq_zero.mp h0
        rcases this with hlam0 | hd0
        · exact Rat.ne_of_gt hlam_pos hlam0
        · exact Rat.ne_of_lt hd_cost hd0
      exact Rat.lt_of_le_of_ne hle hne0
    have hlt := (@Rat.add_lt_add_left _ _ (totalCost G c f_star)).mpr hmul
    rwa [Rat.add_zero] at hlt
  exact Rat.lt_irrefl (rat_lt_of_lt_of_le hf'_cost (hopt f' hf'_feas))

/-! ### Bellman-Ford Potentials -/

/-- All candidate signed edges `Fin n × Bool`. -/
def allSignedArcs (n : Nat) : List (Fin n × Bool) :=
  (List.finRange n).flatMap (fun a => [(a, true), (a, false)])

theorem mem_allSignedArcs {n : Nat} (e : Fin n × Bool) : e ∈ allSignedArcs n := by
  unfold allSignedArcs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
  refine ⟨e.1, ?_⟩
  cases h2 : e.2
  · right; left; exact Prod.ext rfl h2
  · left; exact Prod.ext rfl h2

/-- Bellman-Ford `k`-step shortest residual distance from virtual super-source `s₀`
(with `0`-cost edges to all vertices). -/
noncomputable def bfDist (G : Digraph) (L : Fin G.numArcs → Bool)
    (c f : Fin G.numArcs → Rat) : Nat → Fin G.numVerts → Rat
  | 0, _ => 0
  | k + 1, v =>
    letI := Classical.propDecidable
    (allSignedArcs G.numArcs).foldl (fun acc e =>
      if isResEdge L f e ∧ uDst G e = v then
        min acc (bfDist G L c f k (uSrc G e) + resCost c e)
      else acc) (bfDist G L c f k v)

private theorem foldl_min_le {α : Type} (l : List α) (g : α → Rat) (P : α → Prop)
    [DecidablePred P] (init : Rat) :
    l.foldl (fun acc x => if P x then min acc (g x) else acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : P x
    · simp only [hx, ↓reduceIte]
      have h1 := ih (min init (g x))
      have h2 : min init (g x) ≤ init := by
        by_cases hle : init ≤ g x
        · simp [min, hle]
        · simp [min, hle]; exact Rat.le_of_lt (Rat.not_le.mp hle)
      exact Rat.le_trans h1 h2
    · simp only [hx, ↓reduceIte]; exact ih init

private theorem foldl_min_le_mem {α : Type} (l : List α) (g : α → Rat) (P : α → Prop)
    [DecidablePred P] (init : Rat) {x₀ : α} (hx₀ : x₀ ∈ l) (hPx₀ : P x₀) :
    l.foldl (fun acc x => if P x then min acc (g x) else acc) init ≤ g x₀ := by
  induction l generalizing init with
  | nil => simp at hx₀
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · simp only [hPx₀, ↓reduceIte]
      have h1 := foldl_min_le xs g P (min init (g x₀))
      have h2 : min init (g x₀) ≤ g x₀ := by
        by_cases hle : init ≤ g x₀
        · simp [min, hle]
        · simp [min, hle]
      exact Rat.le_trans h1 h2
    · by_cases hx : P x
      · simp only [hx, ↓reduceIte]; exact ih (min init (g x)) hmem
      · simp only [hx, ↓reduceIte]; exact ih init hmem

theorem bfDist_le_prev (G : Digraph) (L : Fin G.numArcs → Bool)
    (c f : Fin G.numArcs → Rat) (k : Nat) (v : Fin G.numVerts) :
    bfDist G L c f (k + 1) v ≤ bfDist G L c f k v := by
  rw [bfDist]
  exact @foldl_min_le _ (allSignedArcs G.numArcs)
    (fun e => bfDist G L c f k (uSrc G e) + resCost c e)
    (fun e => isResEdge L f e ∧ uDst G e = v) (fun _ => Classical.propDecidable _)
    (bfDist G L c f k v)

theorem bfDist_edge (G : Digraph) (L : Fin G.numArcs → Bool)
    (c f : Fin G.numArcs → Rat) (k : Nat) (e : Fin G.numArcs × Bool)
    (he : isResEdge L f e) :
    bfDist G L c f (k + 1) (uDst G e) ≤ bfDist G L c f k (uSrc G e) + resCost c e := by
  rw [bfDist]
  exact @foldl_min_le_mem _ (allSignedArcs G.numArcs)
    (fun e' => bfDist G L c f k (uSrc G e') + resCost c e')
    (fun e' => isResEdge L f e' ∧ uDst G e' = uDst G e) (fun _ => Classical.propDecidable _)
    (bfDist G L c f k (uDst G e)) e (mem_allSignedArcs e) ⟨he, rfl⟩

theorem bfDist_walk_le (G : Digraph) (L : Fin G.numArcs → Bool)
    (c f : Fin G.numArcs → Rat) :
    ∀ (k : Nat) (u v : Fin G.numVerts) (W : List (Fin G.numArcs × Bool)),
      W.length ≤ k → IsUWalk G u v W → (∀ e ∈ W, isResEdge L f e) →
      bfDist G L c f k v ≤ resWalkCost c W := by
  intro k
  induction k with
  | zero =>
    intro u v W hk _ _
    cases W with
    | nil => simp [bfDist, resWalkCost_nil]
    | cons _ _ => simp at hk
  | succ k ih =>
    intro u v W hk hwalk hres
    cases hrev : W.reverse with
    | nil =>
      have hW : W = [] := List.reverse_eq_nil_iff.mp hrev
      subst hW
      rw [resWalkCost_nil]
      have h0 : bfDist G L c f k v ≤ 0 := by
        have := ih v v [] (Nat.zero_le k) rfl (fun _ h => nomatch h)
        rwa [resWalkCost_nil] at this
      exact Rat.le_trans (bfDist_le_prev G L c f k v) h0
    | cons e_last W₀rev =>
      have hW : W = W₀rev.reverse ++ [e_last] := by
        have := congrArg List.reverse hrev
        rw [List.reverse_reverse, List.reverse_cons] at this
        exact this
      rw [hW] at hk hwalk hres ⊢
      have hsplit : ∃ w, IsUWalk G u w W₀rev.reverse ∧ uSrc G e_last = w ∧ uDst G e_last = v := by
        clear hk hres ih hrev hW
        generalize W₀rev.reverse = W₀ at hwalk
        induction W₀ generalizing u with
        | nil => exact ⟨u, rfl, hwalk.1, hwalk.2⟩
        | cons x xs iha =>
          rcases hwalk with ⟨hx, hrest⟩
          rcases iha (uDst G x) hrest with ⟨w, hw, h1, h2⟩
          exact ⟨w, ⟨hx, hw⟩, h1, h2⟩
      rcases hsplit with ⟨w, hW0, he_src, he_dst⟩
      have hlen0 : W₀rev.reverse.length ≤ k := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      have hih := ih u w W₀rev.reverse hlen0 hW0 (fun e he => hres e (List.mem_append_left _ he))
      have hedge := bfDist_edge G L c f k e_last (hres e_last (List.mem_append_right _ List.mem_cons_self))
      rw [he_dst, he_src] at hedge
      rw [resWalkCost_append, resWalkCost_cons, resWalkCost_nil, Rat.add_zero]
      exact Rat.le_trans hedge ((@Rat.add_le_add_right _ _ (resCost c e_last)).mpr hih)

theorem bfDist_attained (G : Digraph) (L : Fin G.numArcs → Bool)
    (c f : Fin G.numArcs → Rat) :
    ∀ (k : Nat) (v : Fin G.numVerts),
      ∃ u W, W.length ≤ k ∧ IsUWalk G u v W ∧ (∀ e ∈ W, isResEdge L f e) ∧
        bfDist G L c f k v = resWalkCost c W := by
  intro k
  induction k with
  | zero =>
    intro v
    refine ⟨v, [], Nat.le_refl 0, rfl, ?_, rfl⟩
    intro _ h; exact nomatch h
  | succ k ih =>
    intro v
    letI := Classical.propDecidable
    rw [bfDist]
    have hfold : ∀ (l : List (Fin G.numArcs × Bool)) (init : Rat),
        (∃ u₀ W₀, W₀.length ≤ k + 1 ∧ IsUWalk G u₀ v W₀ ∧ (∀ e ∈ W₀, isResEdge L f e) ∧
          init = resWalkCost c W₀) →
        ∃ u W, W.length ≤ k + 1 ∧ IsUWalk G u v W ∧ (∀ e ∈ W, isResEdge L f e) ∧
          l.foldl (fun acc e => @ite Rat (isResEdge L f e ∧ uDst G e = v) (Classical.propDecidable _)
            (min acc (bfDist G L c f k (uSrc G e) + resCost c e)) acc) init = resWalkCost c W := by
      intro l
      induction l with
      | nil =>
        intro init ⟨u₀, W₀, hlen, hwalk, hres, heq⟩
        exact ⟨u₀, W₀, hlen, hwalk, hres, heq⟩
      | cons e es ihl =>
        intro init hinit
        simp only [List.foldl_cons]
        by_cases he : isResEdge L f e ∧ uDst G e = v
        · simp only [he.1, he.2, and_self, ↓reduceIte]
          by_cases hle : init ≤ bfDist G L c f k (uSrc G e) + resCost c e
          · have hmin : min init (bfDist G L c f k (uSrc G e) + resCost c e) = init := by
              simp [min, hle]
            rw [hmin]
            exact ihl init hinit
          · have hmin : min init (bfDist G L c f k (uSrc G e) + resCost c e) =
                bfDist G L c f k (uSrc G e) + resCost c e := by
              simp [min, hle]
            rw [hmin]
            apply ihl
            rcases ih (uSrc G e) with ⟨u', W', hlen', hwalk', hres', heq'⟩
            refine ⟨u', W' ++ [e], by rw [List.length_append, List.length_singleton]; exact Nat.add_le_add_right hlen' 1,
              isUWalk_append G u' (uSrc G e) v W' [e] hwalk' ⟨rfl, he.2⟩, ?_, ?_⟩
            · intro e' he'
              rcases List.mem_append.mp he' with hW' | he_eq
              · exact hres' e' hW'
              · simp only [List.mem_singleton] at he_eq; subst he_eq; exact he.1
            · rw [resWalkCost_append, resWalkCost_cons, resWalkCost_nil, Rat.add_zero, heq']
        · simp only [he, ↓reduceIte]
          exact ihl init hinit
    exact hfold (allSignedArcs G.numArcs) (bfDist G L c f k v) (by
      rcases ih v with ⟨u₀, W₀, hlen, hwalk, hres, heq⟩
      exact ⟨u₀, W₀, Nat.le_trans hlen (Nat.le_succ k), hwalk, hres, heq⟩)

private theorem split_repeated_vertex_uWalk (G : Digraph) (u v : Fin G.numVerts)
    (W : List (Fin G.numArcs × Bool)) (hwalk : IsUWalk G u v W)
    (hdup : ¬ (uWalkVertices G u W).Nodup) :
    ∃ (w : Fin G.numVerts) (C W' : List (Fin G.numArcs × Bool)),
      C ≠ [] ∧ IsUWalk G w w C ∧ IsUWalk G u v W' ∧
      W'.length < W.length ∧
      (∀ e ∈ C, e ∈ W) ∧ (∀ e ∈ W', e ∈ W) ∧
      ∀ c, resWalkCost c W = resWalkCost c C + resWalkCost c W' := by
  induction W generalizing u with
  | nil => exact absurd (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) hdup
  | cons e es ih =>
    rcases hwalk with ⟨hsrc, hrest⟩
    simp only [uWalkVertices, List.nodup_cons] at hdup
    by_cases hu : u ∈ uWalkVertices G (uDst G e) es
    · have hsplit : ∀ (x : Fin G.numVerts) (L : List (Fin G.numArcs × Bool)),
          IsUWalk G x v L → u ∈ uWalkVertices G x L →
          ∃ A B, L = A ++ B ∧ IsUWalk G x u A ∧ IsUWalk G u v B := by
        clear ih hdup hrest hsrc hu
        intro x L hL huL
        induction L generalizing x with
        | nil =>
          simp only [uWalkVertices, List.mem_singleton] at huL
          simp only [IsUWalk] at hL
          subst huL; subst hL
          exact ⟨[], [], rfl, rfl, rfl⟩
        | cons f fs ihf =>
          simp only [uWalkVertices, List.mem_cons] at huL
          rcases huL with rfl | hufs
          · exact ⟨[], f :: fs, rfl, rfl, hL⟩
          · rcases hL with ⟨hfsrc, hfrest⟩
            rcases ihf (uDst G f) hfrest hufs with ⟨A, B, rfl, hA, hB⟩
            exact ⟨f :: A, B, rfl, ⟨hfsrc, hA⟩, hB⟩
      rcases hsplit (uDst G e) es hrest hu with ⟨A, B, rfl, hA, hB⟩
      refine ⟨u, e :: A, B, by simp, ⟨hsrc, hA⟩, hB, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append]; omega
      · intro f hf; rcases List.mem_cons.mp hf with rfl | hfA
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (List.mem_append_left B hfA)
      · intro f hf; exact List.mem_cons_of_mem e (List.mem_append_right A hf)
      · intro c; simp only [resWalkCost_cons, resWalkCost_append, Rat.add_assoc]
    · have hdup_es : ¬ (uWalkVertices G (uDst G e) es).Nodup := fun h => hdup ⟨hu, h⟩
      rcases ih (uDst G e) hrest hdup_es with ⟨w, C, W', hCne, hCw, hW'w, hlen, hCW, hW'W, hcost⟩
      refine ⟨w, C, e :: W', hCne, hCw, ⟨hsrc, hW'w⟩, by simp; exact hlen,
        fun f hf => List.mem_cons_of_mem e (hCW f hf),
        fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hfW'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem e (hW'W f hfW'),
        fun c => ?_⟩
      rw [resWalkCost_cons, hcost c, resWalkCost_cons,
          ← Rat.add_assoc, Rat.add_comm (resCost c e) (resWalkCost c C), Rat.add_assoc]

/-- Main Bellman-Ford potential theorem for an optimal flow `f*` in `Feasible`. -/
theorem bellman_ford_potentials (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (D : Rat) (L : Fin G.numArcs → Bool) (c : Fin G.numArcs → Rat)
    (hc : ∀ a, 0 ≤ c a) (f_star : Fin G.numArcs → Rat)
    (hf : Feasible G s t₁ t₂ D L f_star)
    (hopt : ∀ f', Feasible G s t₁ t₂ D L f' → totalCost G c f_star ≤ totalCost G c f') :
    ∃ π : Fin G.numVerts → Rat,
      (∀ a, 0 < f_star a → c a + π (G.src a) - π (G.dst a) ≤ 0) ∧
      (∀ a, freeArc G L f_star a = true → c a + π (G.src a) - π (G.dst a) = 0) := by
  have hVpos : 0 < G.numVerts := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  let π : Fin G.numVerts → Rat := fun v => bfDist G L c f_star (G.numVerts - 1) v
  have hstab : ∀ v, bfDist G L c f_star G.numVerts v = bfDist G L c f_star (G.numVerts - 1) v := by
    intro v
    have hle1 : bfDist G L c f_star G.numVerts v ≤ bfDist G L c f_star (G.numVerts - 1) v := by
      have hsucc : G.numVerts = (G.numVerts - 1) + 1 := by omega
      rw [hsucc]
      exact bfDist_le_prev G L c f_star (G.numVerts - 1) v
    apply Rat.le_antisymm hle1
    apply Classical.byContradiction
    intro hnot
    have hlt : bfDist G L c f_star G.numVerts v < bfDist G L c f_star (G.numVerts - 1) v :=
      Rat.not_le.mp hnot
    rcases bfDist_attained G L c f_star G.numVerts v with ⟨u, W, hlen, hwalk, hres, heq⟩
    have hWlen : W.length = G.numVerts := by
      by_cases hle : W.length ≤ G.numVerts - 1
      · have h1 := bfDist_walk_le G L c f_star (G.numVerts - 1) u v W hle hwalk hres
        rw [← heq] at h1
        exact absurd (rat_lt_of_lt_of_le hlt h1) (Rat.lt_irrefl)
      · omega
    have hdup : ¬ (uWalkVertices G u W).Nodup := by
      intro hnd
      have h1 := nodup_length_le_fin _ hnd
      rw [uWalkVertices_length, hWlen] at h1
      omega
    rcases split_repeated_vertex_uWalk G u v W hwalk hdup with
      ⟨w, C, W', _, hCw, hW'w, hW'lt, hCW, hW'W, hcost⟩
    have hCnonneg : 0 ≤ resWalkCost c C :=
      no_neg_residual_cycle G s t₁ t₂ D L c hc f_star hf hopt w C hCw
        (fun e he => hres e (hCW e he))
    have hW'cost : resWalkCost c W' ≤ resWalkCost c W := by
      rw [hcost c]
      have := (@Rat.add_le_add_right _ _ (resWalkCost c W')).mpr hCnonneg
      rwa [Rat.zero_add] at this
    have hW'le : bfDist G L c f_star (G.numVerts - 1) v ≤ resWalkCost c W' :=
      bfDist_walk_le G L c f_star (G.numVerts - 1) u v W' (by omega) hW'w
        (fun e he => hres e (hW'W e he))
    rw [← heq] at hW'cost
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hlt (Rat.le_trans hW'le hW'cost))
  have hedge_le : ∀ e : Fin G.numArcs × Bool, isResEdge L f_star e →
      π (uDst G e) ≤ π (uSrc G e) + resCost c e := by
    intro e he
    have hsucc : G.numVerts = (G.numVerts - 1) + 1 := by omega
    dsimp only [π]
    rw [← hstab (uDst G e), hsucc]
    exact bfDist_edge G L c f_star (G.numVerts - 1) e he
  have hfwd : ∀ a, (L a = false ∨ f_star a < 1) → 0 ≤ c a + π (G.src a) - π (G.dst a) := by
    intro a ha
    have h1 := hedge_le (a, true) ha
    simp only [uDst, uSrc, resCost, ↓reduceIte] at h1
    rw [Rat.add_comm (π (G.src a)) (c a)] at h1
    exact (Rat.le_iff_sub_nonneg _ _).mp h1
  have hbwd : ∀ a, 0 < f_star a → c a + π (G.src a) - π (G.dst a) ≤ 0 := by
    intro a ha
    have h1 := hedge_le (a, false) ha
    simp only [uDst, uSrc, resCost, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := (@Rat.add_le_add_right _ _ (c a)).mpr h1
    rw [Rat.add_assoc (π (G.dst a)), Rat.neg_add_cancel, Rat.add_zero,
        Rat.add_comm (π (G.src a)) (c a)] at h2
    rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add,
        Rat.sub_eq_add_neg (c a + π (G.src a)), Rat.neg_add, Rat.neg_neg,
        Rat.add_comm (-(c a + π (G.src a))) (π (G.dst a)), ← Rat.sub_eq_add_neg]
    exact (Rat.le_iff_sub_nonneg _ _).mp h2
  refine ⟨π, hbwd, fun a ha => ?_⟩
  rw [freeArc_iff] at ha
  have hL : L a = false ∨ f_star a < 1 := by
    cases hLa : L a
    · exact Or.inl rfl
    · exact Or.inr (ha.2 hLa)
  exact Rat.le_antisymm (hbwd a ha.1) (hfwd a hL)

end GoemansTwoTerminal
