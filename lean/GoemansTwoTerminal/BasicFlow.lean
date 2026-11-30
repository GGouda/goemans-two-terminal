import GoemansTwoTerminal.RatUtils

/-!
# Basic Flow Normalization, Symmetry, and Degenerate Terminal Cases

Provides:
- WLOG symmetry `d₂ ≤ d₁` (`two_terminal_symm`)
- Normalized flow `f₀ a = x a / d₂` and demand ratio `D = d₁ / d₂ ≥ 1`
- Congestion bound equivalence `CongestionBound ↔ (∀ a ∈ P₁ ∩ P₂, 1 ≤ f₀ a)`
- Simple-path extraction from any nonnegative flow (`exists_simple_path_of_flow`)
- Degenerate cases `s = t₁` and `s = t₂`
-/

namespace GoemansTwoTerminal

/-- Swapping `(t₁, d₁)` and `(t₂, d₂)` preserves `netSupply`. -/
theorem netSupply_swap (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (d₁ d₂ : Rat)
    (v : Fin G.numVerts) :
    netSupply G s t₁ t₂ d₁ d₂ v = netSupply G s t₂ t₁ d₂ d₁ v := by
  unfold netSupply
  rw [Rat.add_comm d₁ d₂, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.add_assoc, Rat.add_comm (-if v = t₁ then d₁ else 0), ← Rat.add_assoc]

/-- Swapping `(P₁, d₁)` and `(P₂, d₂)` preserves `unsplittableFlow`. -/
theorem unsplittableFlow_swap (G : Digraph) (d₁ d₂ : Rat)
    (P₁ P₂ : List (Fin G.numArcs)) (a : Fin G.numArcs) :
    unsplittableFlow G d₁ d₂ P₁ P₂ a = unsplittableFlow G d₂ d₁ P₂ P₁ a := by
  unfold unsplittableFlow
  exact Rat.add_comm _ _

/-- Swapping `(t₁, d₁, P₁)` and `(t₂, d₂, P₂)` preserves `IsValidUnsplittableSolution`. -/
theorem isValidUnsplittableSolution_swap (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (d₁ d₂ : Rat) (c x : Fin G.numArcs → Rat) (P₁ P₂ : List (Fin G.numArcs)) :
    IsValidUnsplittableSolution G s t₂ t₁ d₂ d₁ c x P₂ P₁ →
    IsValidUnsplittableSolution G s t₁ t₂ d₁ d₂ c x P₁ P₂ := by
  rintro ⟨hp2, hp1, hcong, hcost⟩
  refine ⟨hp1, hp2, ?_, ?_⟩
  · intro a
    rw [unsplittableFlow_swap]
    have hmax : max d₂ d₁ = max d₁ d₂ := by
      by_cases h : d₁ ≤ d₂
      · simp [max, h]
        intro h'
        exact Rat.le_antisymm h h'
      · have h' : d₂ ≤ d₁ := Rat.le_of_lt (Rat.not_le.mp h)
        simp [max, h, h']
    rw [← hmax]
    exact hcong a
  · unfold CostBound totalCost at hcost ⊢
    have heq : (fun a => c a * unsplittableFlow G d₁ d₂ P₁ P₂ a) =
        (fun a => c a * unsplittableFlow G d₂ d₁ P₂ P₁ a) := by
      funext a; rw [unsplittableFlow_swap]
    rw [heq]
    exact hcost

/-- For simple paths `P₁, P₂` and `d₂ ≤ d₁`, `CongestionBound` for `x` is equivalent to
`a ∈ P₁ → a ∈ P₂ → 1 ≤ f₀ a` where `f₀ a = x a / d₂`. -/
theorem congestionBound_iff_of_div (G : Digraph) (x : Fin G.numArcs → Rat)
    (d₁ d₂ : Rat) (hd₂ : 0 < d₂) (hle : d₂ ≤ d₁) (hx : ∀ a, 0 ≤ x a)
    (P₁ P₂ : List (Fin G.numArcs)) :
    CongestionBound G x (unsplittableFlow G d₁ d₂ P₁ P₂) d₁ d₂ ↔
    ∀ a, a ∈ P₁ → a ∈ P₂ → 1 ≤ x a / d₂ := by
  have hmax : max d₁ d₂ = d₁ := by
    simp [max]
    intro h
    exact Rat.le_antisymm hle h
  constructor
  · intro hcong a ha1 ha2
    have ha := hcong a
    unfold unsplittableFlow at ha
    simp only [ha1, ha2, ↓reduceIte, hmax] at ha
    have hle_x : d₂ ≤ x a := by
      have h1 := (@Rat.add_le_add_left _ _ (-d₁)).mpr ha
      -- d₁ + d₂ + -d₁ ≤ x a + d₁ + -d₁
      have hL : -d₁ + (d₁ + d₂) = d₂ := by
        rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
      have hR : -d₁ + (x a + d₁) = x a := by
        rw [Rat.add_comm (x a) d₁, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
      rw [hL, hR] at h1
      exact h1
    have hinv : 0 < d₂⁻¹ := Rat.inv_pos.mpr hd₂
    have hmul := Rat.mul_le_mul_of_nonneg_right hle_x (Rat.le_of_lt hinv)
    rw [Rat.mul_inv_cancel d₂ (Rat.ne_of_gt hd₂), ← Rat.div_def] at hmul
    exact hmul
  · intro hinter a
    unfold unsplittableFlow
    rw [hmax]
    by_cases ha1 : a ∈ P₁ <;> by_cases ha2 : a ∈ P₂
    · simp only [ha1, ha2, ↓reduceIte]
      have h1 := hinter a ha1 ha2
      have hmul := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hd₂)
      rw [Rat.one_mul, Rat.div_def, Rat.mul_assoc,
          Rat.inv_mul_cancel d₂ (Rat.ne_of_gt hd₂), Rat.mul_one] at hmul
      have hadd := (@Rat.add_le_add_left _ _ d₁).mpr hmul
      rw [Rat.add_comm d₁ (x a)] at hadd
      exact hadd
    · simp only [ha1, ha2, ↓reduceIte, Rat.add_zero]
      have h := (@Rat.add_le_add_right _ _ d₁).mpr (hx a)
      rw [Rat.zero_add] at h
      exact h
    · simp only [ha1, ha2, ↓reduceIte, Rat.zero_add]
      have h1 := Rat.le_trans hle (by
        have h := (@Rat.add_le_add_right _ _ d₁).mpr (hx a)
        rw [Rat.zero_add] at h
        exact h)
      exact h1
    · simp only [ha1, ha2, ↓reduceIte, Rat.add_zero]
      have hd₁ : 0 ≤ d₁ := Rat.le_trans (Rat.le_of_lt hd₂) hle
      have h := (@Rat.add_le_add_right _ _ d₁).mpr (hx a)
      rw [Rat.zero_add] at h
      exact Rat.le_trans hd₁ h

/-- Path cost of a list of arcs `P`. -/
def pathCost (c : Fin n → Rat) (P : List (Fin n)) : Rat :=
  P.foldl (fun acc a => acc + c a) 0

theorem pathCost_nil (c : Fin n → Rat) : pathCost c [] = 0 := rfl

theorem pathCost_cons (c : Fin n → Rat) (a : Fin n) (as : List (Fin n)) :
    pathCost c (a :: as) = c a + pathCost c as := by
  unfold pathCost
  simp only [List.foldl_cons, Rat.zero_add]
  exact foldl_add_init as c (c a)

theorem pathCost_nonneg {c : Fin n → Rat} (hc : ∀ a, 0 ≤ c a) (P : List (Fin n)) :
    0 ≤ pathCost c P := by
  induction P with
  | nil => exact Rat.le_refl
  | cons a as ih =>
    rw [pathCost_cons]
    have h := (@Rat.add_le_add_left _ _ (c a)).mpr ih
    rw [Rat.add_zero] at h
    exact Rat.le_trans (hc a) h

/-- For a simple path `P`, `totalCost` of `fun a => if a ∈ P then w else 0` equals `w * pathCost c P`. -/
theorem totalCost_simplePath (G : Digraph) (c : Fin G.numArcs → Rat)
    (w : Rat) (u v : Fin G.numVerts) (P : List (Fin G.numArcs))
    (hp : IsSimplePath G u v P) :
    totalCost G c (fun a => if a ∈ P then w else 0) = w * pathCost c P := by
  -- First show P.Nodup from (walkVertices G u P).Nodup
  have hnodup : P.Nodup := by
    rcases hp with ⟨hwalk, hvnodup⟩
    induction P generalizing u with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rcases hwalk with ⟨hsrc, hrest⟩
      simp only [walkVertices, List.nodup_cons] at hvnodup
      have has_nodup := ih (G.dst a) hrest hvnodup.2
      refine List.nodup_cons.mpr ⟨?_, has_nodup⟩
      intro ha_in
      -- If a ∈ as, then G.src a (= u) is in walkVertices G (G.dst a) as
      have hmem : ∀ w, IsWalk G w v as → a ∈ as → u ∈ walkVertices G w as := by
        clear hvnodup has_nodup ih hrest ha_in
        induction as with
        | nil => intro w _ h; simp at h
        | cons b bs ihb =>
          intro w hw hmem_bbs
          rcases hw with ⟨hbsrc, hbrest⟩
          rcases List.mem_cons.mp hmem_bbs with rfl | hb_in
          · rw [← hbsrc, hsrc]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihb (G.dst b) hbrest hb_in)
      exact hvnodup.1 (hmem (G.dst a) hrest ha_in)
  clear hp
  unfold totalCost
  induction P with
  | nil =>
    rw [pathCost_nil, Rat.mul_zero]
    have h0 : (fun a => c a * if a ∈ ([] : List (Fin G.numArcs)) then w else 0) = fun _ => 0 := by
      funext a; simp [Rat.mul_zero]
    rw [h0, sumFin_const_zero]
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hnodup
    rw [pathCost_cons, Rat.mul_add, ← ih hnd.2]
    have hsplit : (fun b => c b * if b ∈ (a :: as) then w else 0) =
        (fun b => (if b = a then c a * w else 0) + (c b * if b ∈ as then w else 0)) := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp [hnd.1, Rat.add_zero, Rat.mul_zero]
      · simp [hb, Rat.zero_add]
    rw [hsplit, sumFin_add, sumFin_ite_eq a (fun _ => c a * w), Rat.mul_comm (c a) w]

/-- Any walk `W` from `u` to `v` can be shortened to a simple path `P` from `u` to `v`
using only arcs of `W`. -/
theorem walk_to_simplePath (G : Digraph) (u v : Fin G.numVerts)
    (W : List (Fin G.numArcs)) (hwalk : IsWalk G u v W) :
    ∃ P, IsSimplePath G u v P ∧ ∀ a ∈ P, a ∈ W := by
  induction W generalizing u with
  | nil =>
    simp only [IsWalk] at hwalk
    subst hwalk
    exact ⟨[], ⟨rfl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩, fun _ h => nomatch h⟩
  | cons a as ih =>
    rcases hwalk with ⟨hsrc, hrest⟩
    rcases ih (G.dst a) hrest with ⟨P, ⟨hPwalk, hPnodup⟩, hPsub⟩
    by_cases hu : u ∈ walkVertices G (G.dst a) P
    · -- Drop prefix up to u
      -- Helper: given a walk from w to v and x ∈ walkVertices G w P, extract suffix walk from x to v
      have hdrop : ∀ (w : Fin G.numVerts) (Q : List (Fin G.numArcs)),
          IsWalk G w v Q → (walkVertices G w Q).Nodup → u ∈ walkVertices G w Q →
          ∃ Q', IsSimplePath G u v Q' ∧ ∀ b ∈ Q', b ∈ Q := by
        intro w Q hQw hQnd huQ
        induction Q generalizing w with
        | nil =>
          simp only [walkVertices, List.mem_singleton] at huQ
          simp only [IsWalk] at hQw
          subst huQ; subst hQw
          exact ⟨[], ⟨rfl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩, fun _ h => nomatch h⟩
        | cons b bs ihQ =>
          simp only [walkVertices, List.mem_cons] at huQ
          rcases huQ with rfl | hu_bs
          · exact ⟨b :: bs, ⟨hQw, hQnd⟩, fun _ h => h⟩
          · rcases hQw with ⟨_, hbrest⟩
            have hnd_bs := (List.nodup_cons.mp hQnd).2
            rcases ihQ (G.dst b) hbrest hnd_bs hu_bs with ⟨Q', hQ'simple, hQ'sub⟩
            exact ⟨Q', hQ'simple, fun c hc => List.mem_cons_of_mem b (hQ'sub c hc)⟩
      rcases hdrop (G.dst a) P hPwalk hPnodup hu with ⟨P', hP'simple, hP'sub⟩
      exact ⟨P', hP'simple, fun b hb => List.mem_cons_of_mem a (hPsub b (hP'sub b hb))⟩
    · refine ⟨a :: P, ⟨⟨hsrc, hPwalk⟩, List.nodup_cons.mpr ⟨hu, hPnodup⟩⟩, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbP
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (hPsub b hbP)

theorem isWalk_append (G : Digraph) (u v w : Fin G.numVerts)
    (W₁ W₂ : List (Fin G.numArcs)) (h1 : IsWalk G u v W₁) (h2 : IsWalk G v w W₂) :
    IsWalk G u w (W₁ ++ W₂) := by
  induction W₁ generalizing u with
  | nil => simp only [IsWalk] at h1; subst h1; exact h2
  | cons a as ih =>
    rcases h1 with ⟨hsrc, hrest⟩
    exact ⟨hsrc, ih (G.dst a) hrest⟩

/-- Count of `true` entries in a `Bool` predicate on `Fin n`. -/
def countTrue {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

private theorem countP_le_of_imp {α : Type} (l : List α) (P₁ P₂ : α → Bool)
    (h : ∀ x ∈ l, P₁ x = true → P₂ x = true) :
    l.countP P₁ ≤ l.countP P₂ := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    by_cases h1 : P₁ x = true
    · have h2 : P₂ x = true := h x List.mem_cons_self h1
      simp only [h1, h2, ↓reduceIte]
      exact Nat.add_le_add_right hxs 1
    · have h1f : P₁ x = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : P₂ x = true
      · simp only [h2, ↓reduceIte]
        exact Nat.le_trans hxs (Nat.le_add_right _ _)
      · have h2f : P₂ x = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte]
        exact hxs

theorem countTrue_lt_of_subset {n : Nat} {S₁ S₂ : Fin n → Bool}
    (hsub : ∀ i, S₁ i = true → S₂ i = true)
    (hstrict : ∃ i, S₂ i = true ∧ S₁ i = false) :
    countTrue S₁ < countTrue S₂ := by
  unfold countTrue
  rcases hstrict with ⟨i₀, hi₂, hi₁⟩
  have hmem : i₀ ∈ List.finRange n := List.mem_finRange i₀
  have hgen : ∀ l : List (Fin n), i₀ ∈ l → (∀ x ∈ l, S₁ x = true → S₂ x = true) →
      l.countP S₁ < l.countP S₂ := by
    intro l hl hsub_l
    induction l with
    | nil => simp at hl
    | cons x xs ih =>
      simp only [List.countP_cons]
      by_cases hx : x = i₀
      · subst hx
        simp [hi₁, hi₂]
        have hle := countP_le_of_imp xs S₁ S₂ (fun y hy => hsub_l y (List.mem_cons_of_mem x hy))
        exact Nat.lt_succ_of_le hle
      · have hmem_xs : i₀ ∈ xs := by
          rcases List.mem_cons.mp hl with rfl | h'
          · exact absurd rfl hx
          · exact h'
        have hlt := ih hmem_xs (fun y hy => hsub_l y (List.mem_cons_of_mem x hy))
        by_cases h1 : S₁ x = true
        · have h2 : S₂ x = true := hsub_l x List.mem_cons_self h1
          simp only [h1, h2, ↓reduceIte]
          exact Nat.add_lt_add_right hlt 1
        · have h1f : S₁ x = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : S₂ x = true
          · simp only [h2, ↓reduceIte]
            exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
          · have h2f : S₂ x = false := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            exact hlt
  exact hgen (List.finRange n) hmem (fun x _ => hsub x)

/-- Reachability from `u` to `v` using arcs in `S`. -/
def Reachable (G : Digraph) (S : Fin G.numArcs → Bool) (u v : Fin G.numVerts) : Prop :=
  ∃ W, IsWalk G u v W ∧ ∀ a ∈ W, S a = true

/-- If `f ≥ 0` has positive excess at `s`, nonnegative excess at all `v ≠ t`, and `s ≠ t`,
there exists a simple path `P` from `s` to `t` with `0 < f a` on all `a ∈ P`. -/
theorem exists_simple_path_of_flow (G : Digraph) (f : Fin G.numArcs → Rat)
    (hf : ∀ a, 0 ≤ f a) (s t : Fin G.numVerts)
    (hs : 0 < outFlow G f s - inFlow G f s)
    (hother : ∀ v, v ≠ t → 0 ≤ outFlow G f v - inFlow G f v) :
    ∃ P, IsSimplePath G s t P ∧ ∀ a ∈ P, 0 < f a := by
  classical
  let S : Fin G.numArcs → Bool := fun a => decide (0 < f a)
  by_cases hreach : Reachable G S s t
  · rcases hreach with ⟨W, hW, hWS⟩
    rcases walk_to_simplePath G s t W hW with ⟨P, hP, hPsub⟩
    refine ⟨P, hP, fun a ha => ?_⟩
    exact decide_eq_true_eq.mp (hWS a (hPsub a ha))
  · exfalso
    let π : Fin G.numVerts → Rat := fun v => if Reachable G S s v then 1 else 0
    have hpot := sumFin_flow_potential G f π
    have hlhs : 0 < sumFin (fun v => (outFlow G f v - inFlow G f v) * π v) := by
      have hterm_nonneg : ∀ v, 0 ≤ (outFlow G f v - inFlow G f v) * π v := by
        intro v
        by_cases hr : Reachable G S s v
        · have hvt : v ≠ t := fun heq => hreach (heq ▸ hr)
          simp only [π, hr, ↓reduceIte, Rat.mul_one]
          exact hother v hvt
        · simp [π, hr, Rat.mul_zero]
      have hs_reach : Reachable G S s s := ⟨[], rfl, fun _ h => nomatch h⟩
      have hsplit : ∀ v, (outFlow G f v - inFlow G f v) * π v =
          (if v = s then outFlow G f s - inFlow G f s else 0) +
          (if v = s then 0 else (outFlow G f v - inFlow G f v) * π v) := by
        intro v
        by_cases hv : v = s
        · subst hv; simp [π, hs_reach, Rat.mul_one, Rat.add_zero]
        · simp [hv, Rat.zero_add]
      have hsum_eq : sumFin (fun v => (outFlow G f v - inFlow G f v) * π v) =
          (outFlow G f s - inFlow G f s) +
          sumFin (fun v => if v = s then 0 else (outFlow G f v - inFlow G f v) * π v) := by
        have hfn : (fun v => (outFlow G f v - inFlow G f v) * π v) =
            (fun v => (if v = s then outFlow G f s - inFlow G f s else 0) +
            (if v = s then 0 else (outFlow G f v - inFlow G f v) * π v)) := funext hsplit
        rw [hfn, sumFin_add, sumFin_ite_eq s (fun _ => outFlow G f s - inFlow G f s)]
      rw [hsum_eq]
      have hrest : 0 ≤ sumFin (fun v => if v = s then 0 else (outFlow G f v - inFlow G f v) * π v) := by
        apply sumFin_nonneg
        intro v
        by_cases hv : v = s
        · simp [hv]
        · simp [hv, hterm_nonneg v]
      have hadd := (@Rat.add_le_add_left _ _ (outFlow G f s - inFlow G f s)).mpr hrest
      rw [Rat.add_zero] at hadd
      exact rat_lt_of_lt_of_le hs hadd
    have hrhs : sumFin (fun a => f a * (π (G.src a) - π (G.dst a))) ≤ 0 := by
      rw [← sumFin_const_zero (n := G.numArcs)]
      apply sumFin_le_sumFin
      intro a
      by_cases ha_pos : 0 < f a
      · by_cases hsrc : Reachable G S s (G.src a)
        · have hdst : Reachable G S s (G.dst a) := by
            rcases hsrc with ⟨W, hW, hWS⟩
            refine ⟨W ++ [a], isWalk_append G s (G.src a) (G.dst a) W [a] hW ⟨rfl, rfl⟩, ?_⟩
            intro b hb
            rcases List.mem_append.mp hb with hbW | hba
            · exact hWS b hbW
            · simp only [List.mem_singleton] at hba
              subst hba
              exact decide_eq_true ha_pos
          simp [π, hsrc, hdst, Rat.sub_self, Rat.mul_zero]
        · have hdiff : π (G.src a) - π (G.dst a) ≤ 0 := by
            by_cases hdst : Reachable G S s (G.dst a)
            · simp only [π, hsrc, hdst, ↓reduceIte]
              rw [Rat.sub_eq_add_neg, Rat.zero_add]
              exact (@Rat.add_le_add_right _ _ (1 : Rat)).mp (by
                rw [Rat.neg_add_cancel, Rat.zero_add]
                exact Rat.le_of_lt (by decide : (0 : Rat) < 1))
            · simp [π, hsrc, hdst, Rat.sub_self]
          have hmul := Rat.mul_le_mul_of_nonneg_left hdiff (hf a)
          rw [Rat.mul_zero] at hmul
          exact hmul
      · have hfa0 : f a = 0 := Rat.le_antisymm (Rat.not_lt.mp ha_pos) (hf a)
        simp [hfa0, Rat.zero_mul]
    rw [hpot] at hlhs
    exact absurd (rat_lt_of_lt_of_le hlhs hrhs) (Rat.lt_irrefl)

/-- Minimum arc flow along a nonempty list of arcs. -/
def minOnList (f : Fin n → Rat) : (P : List (Fin n)) → P ≠ [] → Rat
  | [a], _ => f a
  | a :: b :: bs, _ => min (f a) (minOnList f (b :: bs) (by simp))

theorem minOnList_pos {f : Fin n → Rat} (P : List (Fin n)) (hne : P ≠ [])
    (hpos : ∀ a ∈ P, 0 < f a) : 0 < minOnList f P hne := by
  induction P with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => exact hpos a List.mem_cons_self
    | cons b bs =>
      unfold minOnList
      have ha : 0 < f a := hpos a List.mem_cons_self
      have hb : 0 < minOnList f (b :: bs) (by simp) :=
        ih (by simp) (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      by_cases hle : f a ≤ minOnList f (b :: bs) (by simp)
      · simp [min, hle, ha]
      · simp [min, hle, hb]

theorem minOnList_le {f : Fin n → Rat} (P : List (Fin n)) (hne : P ≠ [])
    {a : Fin n} (ha : a ∈ P) : minOnList f P hne ≤ f a := by
  induction P with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha
      subst ha; exact Rat.le_refl
    | cons b bs =>
      unfold minOnList
      rcases List.mem_cons.mp ha with rfl | hmem
      · by_cases hle : f a ≤ minOnList f (b :: bs) (by simp)
        · simp [min, hle]
        · simp [min, hle]; exact Rat.le_of_lt (Rat.not_le.mp hle)
      · have ih' := ih (by simp) hmem
        by_cases hle : f x ≤ minOnList f (b :: bs) (by simp)
        · simp [min, hle]; exact Rat.le_trans hle ih'
        · simp [min, hle]; exact ih'

theorem minOnList_attained {f : Fin n → Rat} (P : List (Fin n)) (hne : P ≠ []) :
    ∃ a ∈ P, f a = minOnList f P hne := by
  induction P with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, rfl⟩
    | cons b bs =>
      unfold minOnList
      by_cases hle : f x ≤ minOnList f (b :: bs) (by simp)
      · exact ⟨x, List.mem_cons_self, by simp [min, hle]⟩
      · rcases ih (by simp) with ⟨a, ha, ha_eq⟩
        exact ⟨a, List.mem_cons_of_mem x ha, by simp [min, hle, ha_eq]⟩

/-- Flow conservation of `fun a => if a ∈ P then w else 0` for a simple path `P` from `s` to `t`. -/
theorem simplePath_flow_balance (G : Digraph) (s t : Fin G.numVerts)
    (P : List (Fin G.numArcs)) (hp : IsSimplePath G s t P) (w : Rat) :
    ∀ v, outFlow G (fun a => if a ∈ P then w else 0) v -
         inFlow G (fun a => if a ∈ P then w else 0) v =
         (if v = s then w else 0) - (if v = t then w else 0) := by
  have hnodup : P.Nodup := by
    rcases hp with ⟨hwalk, hvnodup⟩
    induction P generalizing s with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rcases hwalk with ⟨hsrc, hrest⟩
      simp only [walkVertices, List.nodup_cons] at hvnodup
      refine List.nodup_cons.mpr ⟨?_, ih (G.dst a) hrest hvnodup.2⟩
      intro ha_in
      have hmem : ∀ u, IsWalk G u t as → a ∈ as → s ∈ walkVertices G u as := by
        clear hvnodup ih hrest ha_in
        induction as with
        | nil => intro _ _ h; simp at h
        | cons b bs ihb =>
          intro u hu hb_mem
          rcases hu with ⟨hbsrc, hbrest⟩
          rcases List.mem_cons.mp hb_mem with rfl | h_in
          · rw [← hbsrc, hsrc]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihb (G.dst b) hbrest h_in)
      exact hvnodup.1 (hmem (G.dst a) hrest ha_in)
  rcases hp with ⟨hwalk, hvnodup⟩
  clear hvnodup
  induction P generalizing s with
  | nil =>
    simp only [IsWalk] at hwalk
    subst hwalk
    intro v
    have h0 : (fun a => if a ∈ ([] : List (Fin G.numArcs)) then w else 0) = fun _ => 0 := by
      funext a; simp
    unfold outFlow inFlow
    simp [sumFin_const_zero, Rat.sub_self]
  | cons a as ih =>
    rcases hwalk with ⟨hsrc, hrest⟩
    have hnd := List.nodup_cons.mp hnodup
    intro v
    have hsplit : (fun b => if b ∈ (a :: as) then w else 0) =
        fun b => (if b = a then w else 0) + (if b ∈ as then w else 0) := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [hnd.1, Rat.add_zero]
      · simp [hb, Rat.zero_add]
    have hout_add : outFlow G (fun b => if b ∈ (a :: as) then w else 0) v =
        outFlow G (fun b => if b = a then w else 0) v +
        outFlow G (fun b => if b ∈ as then w else 0) v := by
      unfold outFlow; rw [← sumFin_add]; congr 1; funext b
      rw [hsplit]; by_cases hs : G.src b = v <;> simp [hs, Rat.add_zero]
    have hin_add : inFlow G (fun b => if b ∈ (a :: as) then w else 0) v =
        inFlow G (fun b => if b = a then w else 0) v +
        inFlow G (fun b => if b ∈ as then w else 0) v := by
      unfold inFlow; rw [← sumFin_add]; congr 1; funext b
      rw [hsplit]; by_cases hd : G.dst b = v <;> simp [hd, Rat.add_zero]
    rw [hout_add, hin_add]
    have hsingle_out : outFlow G (fun b => if b = a then w else 0) v =
        if G.src a = v then w else 0 := by
      unfold outFlow
      have hite : (fun b => if G.src b = v then (if b = a then w else 0) else 0) =
          fun b => if b = a then (if G.src a = v then w else 0) else 0 := by
        funext b; by_cases hb : b = a <;> simp [hb]
      rw [hite, sumFin_ite_eq a]
    have hsingle_in : inFlow G (fun b => if b = a then w else 0) v =
        if G.dst a = v then w else 0 := by
      unfold inFlow
      have hite : (fun b => if G.dst b = v then (if b = a then w else 0) else 0) =
          fun b => if b = a then (if G.dst a = v then w else 0) else 0 := by
        funext b; by_cases hb : b = a <;> simp [hb]
      rw [hite, sumFin_ite_eq a]
    have hrearr : (outFlow G (fun b => if b = a then w else 0) v +
        outFlow G (fun b => if b ∈ as then w else 0) v) -
        (inFlow G (fun b => if b = a then w else 0) v +
        inFlow G (fun b => if b ∈ as then w else 0) v) =
        (outFlow G (fun b => if b = a then w else 0) v -
        inFlow G (fun b => if b = a then w else 0) v) +
        (outFlow G (fun b => if b ∈ as then w else 0) v -
        inFlow G (fun b => if b ∈ as then w else 0) v) := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, Rat.add_assoc]
      congr 1; rw [← Rat.add_assoc, Rat.add_comm (outFlow G _ v), Rat.add_assoc]
    rw [hrearr, hsingle_out, hsingle_in, ih (G.dst a) hnd.2 hrest v, hsrc]
    have hs_eq : (if s = v then w else 0) = (if v = s then w else 0) := by
      by_cases h : v = s <;> simp [h, Ne.symm]
    have hd_eq : (if G.dst a = v then w else 0) = (if v = G.dst a then w else 0) := by
      by_cases h : v = G.dst a <;> simp [h, Ne.symm]
    rw [hs_eq, hd_eq, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]

/-- For `c ≥ 0` and any nonnegative flow `f` with `val = outFlow f s - inFlow f s > 0`
and `∀ v ≠ t, outFlow f v - inFlow f v ≥ 0`, there is a simple `s → t` path `P`
with `val * pathCost c P ≤ totalCost G c f`. -/
theorem exists_min_cost_path_of_flow (G : Digraph) (c : Fin G.numArcs → Rat)
    (hc : ∀ a, 0 ≤ c a) (s t : Fin G.numVerts) (hst : s ≠ t) :
    ∀ (k : Nat) (f : Fin G.numArcs → Rat),
      countTrue (fun a => decide (0 < f a)) ≤ k →
      (∀ a, 0 ≤ f a) →
      0 < outFlow G f s - inFlow G f s →
      (∀ v, v ≠ t → 0 ≤ outFlow G f v - inFlow G f v) →
      ∃ P, IsSimplePath G s t P ∧ (outFlow G f s - inFlow G f s) * pathCost c P ≤ totalCost G c f := by
  intro k
  induction k with
  | zero =>
    intro f hk hf hs hother
    rcases exists_simple_path_of_flow G f hf s t hs hother with ⟨P, hP, hPpos⟩
    have hPne : P ≠ [] := fun heq => hst (by subst heq; exact hP.1)
    cases P with
    | nil => exact absurd rfl hPne
    | cons a as =>
      have ha : 0 < f a := hPpos a List.mem_cons_self
      have h1 : 0 < countTrue (fun b => decide (0 < f b)) := by
        unfold countTrue
        have hgen : ∀ l : List (Fin G.numArcs), a ∈ l → 0 < l.countP (fun b => decide (0 < f b)) := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons x xs ihl =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hl with rfl | hx
            · simp [ha]
            · by_cases hx' : decide (0 < f x) = true
              · simp only [hx', ↓reduceIte]; exact Nat.lt_of_lt_of_le (ihl hx) (Nat.le_add_right _ _)
              · have hxf : decide (0 < f x) = false := Bool.eq_false_iff.mpr hx'
                simp only [hxf, Bool.false_eq_true, ↓reduceIte]; exact ihl hx
        exact hgen (List.finRange G.numArcs) (List.mem_finRange a)
      omega
  | succ k ih =>
    intro f hk hf hs hother
    rcases exists_simple_path_of_flow G f hf s t hs hother with ⟨P, hP, hPpos⟩
    have hPne : P ≠ [] := fun heq => hst (by subst heq; exact hP.1)
    let val := outFlow G f s - inFlow G f s
    let m := minOnList f P hPne
    have hm_pos : 0 < m := minOnList_pos P hPne hPpos
    have hbal := simplePath_flow_balance G s t P hP
    by_cases hle : val ≤ m
    · refine ⟨P, hP, ?_⟩
      let f' : Fin G.numArcs → Rat := fun a => f a - (if a ∈ P then val else 0)
      have hf' : ∀ a, 0 ≤ f' a := by
        intro a
        by_cases ha : a ∈ P
        · simp only [f', ha, ↓reduceIte]
          have hm_le := minOnList_le (f := f) P hPne ha
          exact (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_trans hle hm_le)
        · simp only [f', ha, ↓reduceIte, rat_sub_zero]
          exact hf a
      have hcost_nonneg : 0 ≤ totalCost G c f' := by
        apply sumFin_nonneg; intro a; exact Rat.mul_nonneg (hc a) (hf' a)
      have hcost_eq : totalCost G c f' = totalCost G c f - val * pathCost c P := by
        unfold totalCost
        have hfn : (fun a => c a * f' a) =
            (fun a => c a * f a - c a * (if a ∈ P then val else 0)) := by
          funext a; simp only [f']
          rw [Rat.sub_eq_add_neg (f a), Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
        rw [hfn, sumFin_sub, ← totalCost_simplePath G c val s t P hP]
        rfl
      rw [hcost_eq] at hcost_nonneg
      exact (Rat.le_iff_sub_nonneg _ _).mpr hcost_nonneg
    · have hm_lt : m < val := Rat.not_le.mp hle
      let f' : Fin G.numArcs → Rat := fun a => f a - (if a ∈ P then m else 0)
      have hf' : ∀ a, 0 ≤ f' a := by
        intro a
        by_cases ha : a ∈ P
        · simp only [f', ha, ↓reduceIte]
          exact (Rat.le_iff_sub_nonneg _ _).mp (minOnList_le P hPne ha)
        · simp only [f', ha, ↓reduceIte, rat_sub_zero]
          exact hf a
      have hcons' : ∀ v, outFlow G f' v - inFlow G f' v =
          (outFlow G f v - inFlow G f v) - ((if v = s then m else 0) - (if v = t then m else 0)) := by
        intro v
        have hout : outFlow G f' v = outFlow G f v - outFlow G (fun a => if a ∈ P then m else 0) v := by
          unfold outFlow; rw [← sumFin_sub]; congr 1; funext a
          by_cases ha : G.src a = v <;> simp [f', ha, Rat.sub_self]
        have hin : inFlow G f' v = inFlow G f v - inFlow G (fun a => if a ∈ P then m else 0) v := by
          unfold inFlow; rw [← sumFin_sub]; congr 1; funext a
          by_cases ha : G.dst a = v <;> simp [f', ha, Rat.sub_self]
        rw [hout, hin, ← hbal m v]
        rw [Rat.sub_eq_add_neg (outFlow G f v - _),
            Rat.sub_eq_add_neg (outFlow G f v),
            Rat.sub_eq_add_neg (inFlow G f v),
            Rat.neg_add, Rat.neg_neg,
            Rat.sub_eq_add_neg (outFlow G f v - inFlow G f v),
            Rat.sub_eq_add_neg (outFlow G (fun a => if a ∈ P then m else 0) v),
            Rat.neg_add, Rat.neg_neg,
            Rat.sub_eq_add_neg (outFlow G f v),
            Rat.add_assoc, Rat.add_assoc]
        congr 1
        rw [← Rat.add_assoc, Rat.add_comm (-outFlow G (fun a => if a ∈ P then m else 0) v), Rat.add_assoc]
      have hs' : 0 < outFlow G f' s - inFlow G f' s := by
        rw [hcons' s]
        simp only [↓reduceIte, hst, rat_sub_zero]
        have hsub : 0 ≤ val - m := (Rat.le_iff_sub_nonneg m val).mp (Rat.le_of_lt hm_lt)
        have hne : val - m ≠ 0 := by
          intro h0
          have heq : val = m := by
            have := congrArg (· + m) h0
            rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
            exact this
          exact (Rat.ne_of_gt hm_lt) heq
        exact Rat.lt_of_le_of_ne hsub (Ne.symm hne)
      have hother' : ∀ v, v ≠ t → 0 ≤ outFlow G f' v - inFlow G f' v := by
        intro v hvt
        by_cases hvs : v = s
        · subst hvs; exact Rat.le_of_lt hs'
        · rw [hcons' v]
          simp only [hvt, hvs, ↓reduceIte, rat_sub_zero]
          exact hother v hvt
      have hcount_lt : countTrue (fun a => decide (0 < f' a)) < countTrue (fun a => decide (0 < f a)) := by
        apply countTrue_lt_of_subset
        · intro a ha
          simp only [decide_eq_true_eq] at ha ⊢
          by_cases hap : a ∈ P
          · simp only [f', hap, ↓reduceIte] at ha
            have hle_a : f a - m ≤ f a := by
              rw [Rat.le_iff_sub_nonneg]
              have hdiff : f a - (f a - m) = m := by
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
                    ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
              rw [hdiff]
              exact Rat.le_of_lt hm_pos
            exact rat_lt_of_lt_of_le ha hle_a
          · simp only [f', hap, ↓reduceIte, rat_sub_zero] at ha; exact ha
        · rcases minOnList_attained (f := f) P hPne with ⟨a₀, ha₀, ha₀_eq⟩
          refine ⟨a₀, decide_eq_true (hPpos a₀ ha₀), ?_⟩
          simp only [decide_eq_false_iff_not, f', ha₀, ↓reduceIte]
          rw [ha₀_eq, Rat.sub_self]
          exact Rat.lt_irrefl
      have hk' : countTrue (fun a => decide (0 < f' a)) ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hcount_lt hk)
      rcases ih f' hk' hf' hs' hother' with ⟨P', hP', hP'cost⟩
      have hcost_eq' : totalCost G c f' = totalCost G c f - m * pathCost c P := by
        unfold totalCost
        have hfn : (fun a => c a * f' a) =
            (fun a => c a * f a - c a * (if a ∈ P then m else 0)) := by
          funext a; simp only [f']
          rw [Rat.sub_eq_add_neg (f a), Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
        rw [hfn, sumFin_sub, ← totalCost_simplePath G c m s t P hP]
        rfl
      have hval' : outFlow G f' s - inFlow G f' s = val - m := by
        rw [hcons' s]; simp [hst, val, rat_sub_zero]
      rw [hval', hcost_eq'] at hP'cost
      by_cases hpc : pathCost c P ≤ pathCost c P'
      · refine ⟨P, hP, ?_⟩
        have h1 : (val - m) * pathCost c P ≤ (val - m) * pathCost c P' :=
          Rat.mul_le_mul_of_nonneg_left hpc (Rat.le_of_lt (by rw [← hval']; exact hs'))
        have h2 := Rat.le_trans h1 hP'cost
        have h3 := (@Rat.add_le_add_right _ _ (m * pathCost c P)).mpr h2
        have hL : (val - m) * pathCost c P + m * pathCost c P = val * pathCost c P := by
          rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        have hR : totalCost G c f - m * pathCost c P + m * pathCost c P = totalCost G c f := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rw [hL, hR] at h3
        exact h3
      · refine ⟨P', hP', ?_⟩
        have hpc' : pathCost c P' ≤ pathCost c P := Rat.le_of_lt (Rat.not_le.mp hpc)
        have h1 : m * pathCost c P' ≤ m * pathCost c P :=
          Rat.mul_le_mul_of_nonneg_left hpc' (Rat.le_of_lt hm_pos)
        have h2 := (@Rat.add_le_add_left _ _ ((val - m) * pathCost c P')).mpr h1
        have h3 := (@Rat.add_le_add_right _ _ (m * pathCost c P)).mpr hP'cost
        have hL : (val - m) * pathCost c P' + m * pathCost c P' = val * pathCost c P' := by
          rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        have hR : totalCost G c f - m * pathCost c P + m * pathCost c P = totalCost G c f := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rw [hL] at h2
        rw [hR] at h3
        exact Rat.le_trans h2 h3

/-- Degenerate case `s = t₁`: take `P₁ = []` and extract `P₂` from `x`. -/
theorem degenerate_s_eq_t1 (G : Digraph) (s t₂ : Fin G.numVerts) (d₁ d₂ : Rat)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (c x : Fin G.numArcs → Rat)
    (hc : ∀ a, 0 ≤ c a) (hx : IsFractionalFlow G s s t₂ d₁ d₂ x) :
    ∃ P₁ P₂, IsValidUnsplittableSolution G s s t₂ d₁ d₂ c x P₁ P₂ := by
  have hP1 : IsSimplePath G s s [] := ⟨rfl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  by_cases hst2 : s = t₂
  · subst hst2
    have hP2 : IsSimplePath G s s [] := hP1
    refine ⟨[], [], hP1, hP2, ?_, ?_⟩
    · intro a
      unfold unsplittableFlow
      simp only [List.not_mem_nil, ↓reduceIte, Rat.add_zero]
      have hmax_nonneg : 0 ≤ max d₁ d₂ := by
        by_cases h : d₁ ≤ d₂
        · simp [max, h]; exact Rat.le_of_lt hd₂
        · simp [max, h]; exact Rat.le_of_lt hd₁
      have hadd := (@Rat.add_le_add_right _ _ (max d₁ d₂)).mpr (hx.1 a)
      rw [Rat.zero_add] at hadd
      exact Rat.le_trans hmax_nonneg hadd
    · unfold CostBound totalCost
      have h0 : (fun a => c a * unsplittableFlow G d₁ d₂ [] [] a) = fun _ => 0 := by
        funext a; simp [unsplittableFlow, Rat.add_zero, Rat.mul_zero]
      rw [h0, sumFin_const_zero]
      apply sumFin_nonneg; intro a; exact Rat.mul_nonneg (hc a) (hx.1 a)
  · have hs_ex : outFlow G x s - inFlow G x s = d₂ := by
      rw [hx.2 s]
      unfold netSupply
      simp only [↓reduceIte, hst2, rat_sub_zero]
      rw [Rat.add_comm d₁ d₂, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    have hother : ∀ v, v ≠ t₂ → 0 ≤ outFlow G x v - inFlow G x v := by
      intro v hvt
      rw [hx.2 v]
      unfold netSupply
      by_cases hvs : v = s
      · subst hvs; simp only [↓reduceIte, hst2, rat_sub_zero]
        rw [Rat.add_comm d₁ d₂, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        exact Rat.le_of_lt hd₂
      · simp [hvs, hvt, Rat.sub_self]
    have hs_pos : 0 < outFlow G x s - inFlow G x s := by rw [hs_ex]; exact hd₂
    rcases exists_min_cost_path_of_flow G c hc s t₂ hst2
        (countTrue (fun a => decide (0 < x a))) x (Nat.le_refl _) hx.1 hs_pos hother with
      ⟨P₂, hP2, hP2cost⟩
    rw [hs_ex] at hP2cost
    refine ⟨[], P₂, hP1, hP2, ?_, ?_⟩
    · intro a
      unfold unsplittableFlow
      simp only [List.not_mem_nil, ↓reduceIte, Rat.zero_add]
      by_cases ha : a ∈ P₂
      · simp only [ha, ↓reduceIte]
        have hd2_le : d₂ ≤ max d₁ d₂ := by
          by_cases h : d₁ ≤ d₂
          · simp [max, h]
          · simp [max, h]; exact Rat.le_of_lt (Rat.not_le.mp h)
        have hadd := (@Rat.add_le_add_right _ _ (max d₁ d₂)).mpr (hx.1 a)
        rw [Rat.zero_add] at hadd
        exact Rat.le_trans hd2_le hadd
      · simp only [ha, ↓reduceIte]
        have hmax_nonneg : 0 ≤ max d₁ d₂ := by
          by_cases h : d₁ ≤ d₂
          · simp [max, h]; exact Rat.le_of_lt hd₂
          · simp [max, h]; exact Rat.le_of_lt hd₁
        have hadd := (@Rat.add_le_add_right _ _ (max d₁ d₂)).mpr (hx.1 a)
        rw [Rat.zero_add] at hadd
        exact Rat.le_trans hmax_nonneg hadd
    · unfold CostBound
      have htc : totalCost G c (unsplittableFlow G d₁ d₂ [] P₂) = d₂ * pathCost c P₂ := by
        unfold totalCost
        have hfn : (fun a => c a * unsplittableFlow G d₁ d₂ [] P₂ a) =
            (fun a => c a * if a ∈ P₂ then d₂ else 0) := by
          funext a; unfold unsplittableFlow; simp [Rat.zero_add]
        rw [hfn]
        exact totalCost_simplePath G c d₂ s t₂ P₂ hP2
      rw [htc]
      exact hP2cost

/-- Degenerate case `s = t₂`: by symmetry from `degenerate_s_eq_t1`. -/
theorem degenerate_s_eq_t2 (G : Digraph) (s t₁ : Fin G.numVerts) (d₁ d₂ : Rat)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (c x : Fin G.numArcs → Rat)
    (hc : ∀ a, 0 ≤ c a) (hx : IsFractionalFlow G s t₁ s d₁ d₂ x) :
    ∃ P₁ P₂, IsValidUnsplittableSolution G s t₁ s d₁ d₂ c x P₁ P₂ := by
  have hx' : IsFractionalFlow G s s t₁ d₂ d₁ x := by
    refine ⟨hx.1, fun v => ?_⟩
    rw [hx.2 v, netSupply_swap]
  rcases degenerate_s_eq_t1 G s t₁ d₂ d₁ hd₂ hd₁ c x hc hx' with ⟨P₂, P₁, hsol⟩
  exact ⟨P₁, P₂, isValidUnsplittableSolution_swap G s t₁ s d₁ d₂ c x P₁ P₂ hsol⟩

end GoemansTwoTerminal
