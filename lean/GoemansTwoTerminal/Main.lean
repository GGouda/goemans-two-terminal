import GoemansTwoTerminal.BellmanFord

/-!
# Main Proof of Goemans' Two-Terminal Cost-Preserving Unsplittable Flow Conjecture

Implements:
- `extract_paths_nat_flow`: decomposing a `Nat`-valued `(j₁, j₂)`-flow into
  `j₁` simple `s → t₁` paths, `j₂` simple `s → t₂` paths, and a nonnegative circulation.
- `two_terminal_goemans_conjecture : TwoTerminalConjecture`.
-/

namespace GoemansTwoTerminal

/-- Reachability from `s` to at least one of `{t₁ (if 0 < j₁), t₂ (if 0 < j₂)}`
in `{a : 0 < m a}` whenever `m ≥ 0` has `outFlow - inFlow = netSupply s t₁ t₂ j₁ j₂`. -/
private theorem exists_target_path_nat_flow (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (hs1 : s ≠ t₁) (hs2 : s ≠ t₂) (j₁ j₂ : Nat) (hj : 0 < j₁ + j₂)
    (m : Fin G.numArcs → Rat) (hm : ∀ a, 0 ≤ m a)
    (hcons : ∀ v, outFlow G m v - inFlow G m v = netSupply G s t₁ t₂ (j₁ : Rat) (j₂ : Rat) v) :
    (0 < j₁ ∧ ∃ P, IsSimplePath G s t₁ P ∧ ∀ a ∈ P, 0 < m a) ∨
    (0 < j₂ ∧ ∃ P, IsSimplePath G s t₂ P ∧ ∀ a ∈ P, 0 < m a) := by
  classical
  let S : Fin G.numArcs → Bool := fun a => decide (0 < m a)
  by_cases h1 : 0 < j₁ ∧ Reachable G S s t₁
  · rcases h1 with ⟨hj1, W, hW, hWS⟩
    rcases walk_to_simplePath G s t₁ W hW with ⟨P, hP, hPsub⟩
    exact Or.inl ⟨hj1, P, hP, fun a ha => decide_eq_true_eq.mp (hWS a (hPsub a ha))⟩
  · by_cases h2 : 0 < j₂ ∧ Reachable G S s t₂
    · rcases h2 with ⟨hj2, W, hW, hWS⟩
      rcases walk_to_simplePath G s t₂ W hW with ⟨P, hP, hPsub⟩
      exact Or.inr ⟨hj2, P, hP, fun a ha => decide_eq_true_eq.mp (hWS a (hPsub a ha))⟩
    · exfalso
      let π : Fin G.numVerts → Rat := fun v => if Reachable G S s v then 1 else 0
      have hpot := sumFin_flow_potential G m π
      have hs_reach : Reachable G S s s := ⟨[], rfl, fun _ h => nomatch h⟩
      have hlhs : 0 < sumFin (fun v => (outFlow G m v - inFlow G m v) * π v) := by
        have hterm_nonneg : ∀ v, 0 ≤ (outFlow G m v - inFlow G m v) * π v := by
          intro v
          by_cases hr : Reachable G S s v
          · simp only [π, hr, ↓reduceIte, Rat.mul_one]
            rw [hcons v]; unfold netSupply
            have hvt1 : v = t₁ → (j₁ : Rat) = 0 := by
              intro heq; subst heq
              cases j₁ with
              | zero => rfl
              | succ n => exact absurd ⟨Nat.zero_lt_succ n, hr⟩ h1
            have hvt2 : v = t₂ → (j₂ : Rat) = 0 := by
              intro heq; subst heq
              cases j₂ with
              | zero => rfl
              | succ n => exact absurd ⟨Nat.zero_lt_succ n, hr⟩ h2
            by_cases hvs : v = s <;> by_cases hv1 : v = t₁ <;> by_cases hv2 : v = t₂
            · exact absurd (hvs.symm.trans hv1) hs1
            · exact absurd (hvs.symm.trans hv1) hs1
            · exact absurd (hvs.symm.trans hv2) hs2
            · rw [hvs] at hv1 hv2
              simp only [hvs, hv1, hv2, ↓reduceIte, rat_sub_zero, ← Rat.natCast_add]
              exact Rat.natCast_nonneg
            · have hj10 := hvt1 hv1
              have hj20 := hvt2 hv2
              rw [hv1] at hvs hv2
              have hts : t₂ ≠ s := fun h => hvs (hv2.trans h)
              simp only [hv1, hv2, hts, ↓reduceIte, hj10, hj20, Rat.sub_self]
              exact Rat.le_refl
            · have hj10 := hvt1 hv1
              rw [hv1] at hvs hv2
              simp only [hv1, hvs, hv2, ↓reduceIte, hj10, Rat.sub_self]
              exact Rat.le_refl
            · have hj20 := hvt2 hv2
              rw [hv2] at hvs hv1
              simp only [hv2, hvs, hv1, ↓reduceIte, hj20, Rat.sub_self]
              exact Rat.le_refl
            · simp only [hvs, hv1, hv2, ↓reduceIte, Rat.sub_self]
              exact Rat.le_refl
          · simp [π, hr, Rat.mul_zero]
        have hs_val : (outFlow G m s - inFlow G m s) * π s = ((j₁ + j₂ : Nat) : Rat) := by
          simp only [π, hs_reach, ↓reduceIte, Rat.mul_one]
          rw [hcons s]; unfold netSupply
          simp only [↓reduceIte, hs1, hs2, rat_sub_zero, Rat.natCast_add]
        have hsplit : sumFin (fun v => (outFlow G m v - inFlow G m v) * π v) =
            ((j₁ + j₂ : Nat) : Rat) +
            sumFin (fun v => if v = s then 0 else (outFlow G m v - inFlow G m v) * π v) := by
          have hfn : (fun v => (outFlow G m v - inFlow G m v) * π v) =
              fun v => (if v = s then ((j₁ + j₂ : Nat) : Rat) else 0) +
                       (if v = s then 0 else (outFlow G m v - inFlow G m v) * π v) := by
            funext v
            by_cases hv : v = s
            · subst hv; simp only [↓reduceIte, Rat.add_zero, hs_val]
            · simp only [hv, ↓reduceIte, Rat.zero_add]
          rw [hfn, sumFin_add, sumFin_ite_eq s (fun _ => ((j₁ + j₂ : Nat) : Rat))]
        rw [hsplit]
        have hrest : 0 ≤ sumFin (fun v => if v = s then 0 else (outFlow G m v - inFlow G m v) * π v) := by
          apply sumFin_nonneg; intro v
          by_cases hv : v = s
          · simp [hv]
          · simp [hv, hterm_nonneg v]
        have hs_pos : (0 : Rat) < ((j₁ + j₂ : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr hj
        have hadd := (@Rat.add_le_add_left _ _ ((j₁ + j₂ : Nat) : Rat)).mpr hrest
        rw [Rat.add_zero] at hadd
        exact rat_lt_of_lt_of_le hs_pos hadd
      have hrhs : sumFin (fun a => m a * (π (G.src a) - π (G.dst a))) ≤ 0 := by
        rw [← sumFin_const_zero (n := G.numArcs)]
        apply sumFin_le_sumFin; intro a
        by_cases ha_pos : 0 < m a
        · by_cases hsrc : Reachable G S s (G.src a)
          · have hdst : Reachable G S s (G.dst a) := by
              rcases hsrc with ⟨W, hW, hWS⟩
              refine ⟨W ++ [a], isWalk_append G s (G.src a) (G.dst a) W [a] hW ⟨rfl, rfl⟩, ?_⟩
              intro b hb
              rcases List.mem_append.mp hb with hbW | hba
              · exact hWS b hbW
              · simp only [List.mem_singleton] at hba; subst hba; exact decide_eq_true ha_pos
            simp [π, hsrc, hdst, Rat.sub_self, Rat.mul_zero]
          · have hdiff : π (G.src a) - π (G.dst a) ≤ 0 := by
              by_cases hdst : Reachable G S s (G.dst a)
              · simp only [π, hsrc, hdst, ↓reduceIte]
                rw [Rat.sub_eq_add_neg, Rat.zero_add]
                exact (@Rat.add_le_add_right _ _ (1 : Rat)).mp (by
                  rw [Rat.neg_add_cancel, Rat.zero_add]
                  exact Rat.le_of_lt (by decide : (0 : Rat) < 1))
              · simp [π, hsrc, hdst, Rat.sub_self]
            have hmul := Rat.mul_le_mul_of_nonneg_left hdiff (hm a)
            rwa [Rat.mul_zero] at hmul
        · have hma0 : m a = 0 := Rat.le_antisymm (Rat.not_lt.mp ha_pos) (hm a)
          simp [hma0, Rat.zero_mul]
      rw [hpot] at hlhs
      exact absurd (rat_lt_of_lt_of_le hlhs hrhs) (Rat.lt_irrefl)

/-- Decompose a `Nat`-valued `(j₁, j₂)`-flow into `j₁` simple `s → t₁` paths,
`j₂` simple `s → t₂` paths, and a nonnegative circulation `m_rem`. -/
theorem extract_paths_nat_flow (G : Digraph) (s t₁ t₂ : Fin G.numVerts)
    (hs1 : s ≠ t₁) (hs2 : s ≠ t₂) :
    ∀ (N : Nat) (j₁ j₂ : Nat) (m : Fin G.numArcs → Rat),
      j₁ + j₂ = N →
      (∀ a, ∃ n : Nat, m a = (n : Rat)) →
      (∀ v, outFlow G m v - inFlow G m v = netSupply G s t₁ t₂ (j₁ : Rat) (j₂ : Rat) v) →
      ∃ (Qs Ps : List (List (Fin G.numArcs))) (m_rem : Fin G.numArcs → Rat),
        Qs.length = j₁ ∧ Ps.length = j₂ ∧
        (∀ Q ∈ Qs, IsSimplePath G s t₁ Q) ∧
        (∀ P ∈ Ps, IsSimplePath G s t₂ P) ∧
        (∀ a, 0 ≤ m_rem a) ∧
        (∀ v, outFlow G m_rem v - inFlow G m_rem v = 0) ∧
        ∀ a, m a = m_rem a +
          Qs.foldl (fun acc Q => acc + if a ∈ Q then 1 else 0) 0 +
          Ps.foldl (fun acc P => acc + if a ∈ P then 1 else 0) 0 := by
  intro N
  induction N with
  | zero =>
    intro j₁ j₂ m hsum hm_nat hcons
    have hj1 : j₁ = 0 := by omega
    have hj2 : j₂ = 0 := by omega
    subst hj1; subst hj2
    refine ⟨[], [], m, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ h; exact nomatch h
    · intro _ h; exact nomatch h
    · intro a; rcases hm_nat a with ⟨n, hn⟩; rw [hn]; exact Rat.natCast_nonneg
    · intro v; rw [hcons v]; unfold netSupply
      by_cases hvs : v = s
      · simp only [hvs, ↓reduceIte, hs1, hs2, rat_sub_zero]
        rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero]
      · simp only [hvs, ↓reduceIte]
        by_cases hv1 : v = t₁ <;> by_cases hv2 : v = t₂ <;> simp [hv1, hv2, Rat.sub_self]
    · intro a; simp [Rat.add_zero]
  | succ N ih =>
    intro j₁ j₂ m hsum hm_nat hcons
    have hm_nonneg : ∀ a, 0 ≤ m a := fun a => by
      rcases hm_nat a with ⟨n, hn⟩; rw [hn]; exact Rat.natCast_nonneg
    have hjpos : 0 < j₁ + j₂ := by omega
    rcases exists_target_path_nat_flow G s t₁ t₂ hs1 hs2 j₁ j₂ hjpos m hm_nonneg hcons with
      ⟨hj1, Q, hQ, hQpos⟩ | ⟨hj2, P, hP, hPpos⟩
    · let m' : Fin G.numArcs → Rat := fun a => m a - (if a ∈ Q then 1 else 0)
      have hm'_nat : ∀ a, ∃ n : Nat, m' a = (n : Rat) := by
        intro a
        rcases hm_nat a with ⟨n, hn⟩
        by_cases haQ : a ∈ Q
        · have hpos := hQpos a haQ
          rw [hn] at hpos
          have hn_pos : 0 < n := Rat.natCast_lt_natCast.mp hpos
          refine ⟨n - 1, ?_⟩
          simp only [m', haQ, ↓reduceIte, hn]
          have h1cast : ((1 : Nat) : Rat) = 1 := rfl
          have hcast : (n : Rat) = ((n - 1 : Nat) : Rat) + 1 := by
            rw [← h1cast, ← Rat.natCast_add, show n - 1 + 1 = n by omega]
          rw [hcast, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        · exact ⟨n, by simp [m', haQ, rat_sub_zero, hn]⟩
      have hcons' : ∀ v, outFlow G m' v - inFlow G m' v =
          netSupply G s t₁ t₂ ((j₁ - 1 : Nat) : Rat) (j₂ : Rat) v := by
        intro v
        have hout : outFlow G m' v = outFlow G m v - outFlow G (fun a => if a ∈ Q then 1 else 0) v := by
          unfold outFlow; rw [← sumFin_sub]; congr 1; funext a
          by_cases hs : G.src a = v <;> simp [m', hs, Rat.sub_self]
        have hin : inFlow G m' v = inFlow G m v - inFlow G (fun a => if a ∈ Q then 1 else 0) v := by
          unfold inFlow; rw [← sumFin_sub]; congr 1; funext a
          by_cases hd : G.dst a = v <;> simp [m', hd, Rat.sub_self]
        rw [hout, hin]
        have hrearr : (outFlow G m v - outFlow G (fun a => if a ∈ Q then 1 else 0) v) -
            (inFlow G m v - inFlow G (fun a => if a ∈ Q then 1 else 0) v) =
            (outFlow G m v - inFlow G m v) -
            (outFlow G (fun a => if a ∈ Q then 1 else 0) v - inFlow G (fun a => if a ∈ Q then 1 else 0) v) := by
          rw [Rat.sub_eq_add_neg (outFlow G m v - _), Rat.sub_eq_add_neg (outFlow G m v),
              Rat.sub_eq_add_neg (inFlow G m v), Rat.neg_add, Rat.neg_neg,
              Rat.sub_eq_add_neg (outFlow G m v - inFlow G m v),
              Rat.sub_eq_add_neg (outFlow G (fun a => if a ∈ Q then 1 else 0) v),
              Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg (outFlow G m v),
              Rat.add_assoc, Rat.add_assoc]
          congr 1; rw [← Rat.add_assoc, Rat.add_comm (-outFlow G (fun a => if a ∈ Q then 1 else 0) v), Rat.add_assoc]
        rw [hrearr, hcons v, simplePath_flow_balance G s t₁ Q hQ 1 v]
        unfold netSupply
        have hj1_eq : (j₁ : Rat) = ((j₁ - 1 : Nat) : Rat) + 1 := by
          have h1cast : ((1 : Nat) : Rat) = 1 := rfl
          rw [← h1cast, ← Rat.natCast_add, show j₁ - 1 + 1 = j₁ by omega]
        rw [hj1_eq]
        by_cases hvs : v = s <;> by_cases hv1 : v = t₁
        · exact absurd (hvs.symm.trans hv1) hs1
        · rw [hvs] at hv1
          simp only [hvs, hv1, ↓reduceIte, rat_sub_zero]
          rw [Rat.sub_eq_add_neg (((j₁ - 1 : Nat) : Rat) + 1 + (j₂ : Rat)),
              Rat.sub_eq_add_neg ((((j₁ - 1 : Nat) : Rat) + 1 + (j₂ : Rat) + -if s = t₂ then (j₂ : Rat) else 0)),
              Rat.add_comm ((j₁ - 1 : Nat) : Rat) 1,
              Rat.add_assoc 1 ((j₁ - 1 : Nat) : Rat) (j₂ : Rat),
              Rat.add_comm 1 (((j₁ - 1 : Nat) : Rat) + (j₂ : Rat)),
              Rat.add_assoc (((j₁ - 1 : Nat) : Rat) + (j₂ : Rat)) 1 (-if s = t₂ then (j₂ : Rat) else 0),
              Rat.add_comm 1 (-if s = t₂ then (j₂ : Rat) else 0),
              ← Rat.add_assoc (((j₁ - 1 : Nat) : Rat) + (j₂ : Rat)) (-if s = t₂ then (j₂ : Rat) else 0) 1,
              Rat.add_assoc ((((j₁ - 1 : Nat) : Rat) + (j₂ : Rat)) + -if s = t₂ then (j₂ : Rat) else 0) 1 (-1),
              Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
        · rw [hv1] at hvs
          simp only [hvs, hv1, ↓reduceIte]
          rw [Rat.sub_eq_add_neg (0 - (((j₁ - 1 : Nat) : Rat) + 1)),
              Rat.sub_eq_add_neg (0 : Rat), Rat.zero_add,
              Rat.neg_add,
              Rat.sub_eq_add_neg (-((j₁ - 1 : Nat) : Rat) + -1 + -if t₁ = t₂ then (j₂ : Rat) else 0),
              Rat.sub_eq_add_neg (0 : Rat) 1, Rat.zero_add, Rat.neg_neg,
              Rat.add_assoc (-((j₁ - 1 : Nat) : Rat) + -1) (-if t₁ = t₂ then (j₂ : Rat) else 0) 1,
              Rat.add_comm (-if t₁ = t₂ then (j₂ : Rat) else 0) 1,
              ← Rat.add_assoc (-((j₁ - 1 : Nat) : Rat) + -1) 1 (-if t₁ = t₂ then (j₂ : Rat) else 0),
              Rat.add_assoc (-((j₁ - 1 : Nat) : Rat)) (-1) 1,
              Rat.neg_add_cancel, Rat.add_zero,
              ← Rat.sub_eq_add_neg, Rat.sub_eq_add_neg (0 : Rat) ((j₁ - 1 : Nat) : Rat), Rat.zero_add]
        · simp [hvs, hv1, Rat.sub_self, rat_sub_zero]
      rcases ih (j₁ - 1) j₂ m' (by omega) hm'_nat hcons' with
        ⟨Qs, Ps, m_rem, hQslen, hPslen, hQs, hPs, hmrem0, hmrem_cons, hdecomp⟩
      refine ⟨Q :: Qs, Ps, m_rem, by simp [hQslen]; omega, hPslen, ?_, hPs, hmrem0, hmrem_cons, ?_⟩
      · intro R hR; rcases List.mem_cons.mp hR with rfl | hR'; exact hQ; exact hQs R hR'
      · intro a
        have ha := hdecomp a
        simp only [m'] at ha
        have hfold : (Q :: Qs).foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 =
            (if a ∈ Q then 1 else 0) + Qs.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0 := by
          simp only [List.foldl_cons, Rat.zero_add]
          exact foldl_add_init Qs (fun R => if a ∈ R then (1 : Rat) else 0) _
        rw [hfold]
        have := congrArg (· + if a ∈ Q then (1 : Rat) else 0) ha
        rw [Rat.sub_eq_add_neg (m a), Rat.add_assoc (m a), Rat.neg_add_cancel, Rat.add_zero] at this
        rw [this,
            Rat.add_assoc (m_rem a + Qs.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0)
              (Ps.foldl (fun acc P => acc + if a ∈ P then 1 else 0) 0) (if a ∈ Q then 1 else 0),
            Rat.add_comm (Ps.foldl (fun acc P => acc + if a ∈ P then 1 else 0) 0) (if a ∈ Q then 1 else 0),
            ← Rat.add_assoc (m_rem a + Qs.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0)
              (if a ∈ Q then 1 else 0) (Ps.foldl (fun acc P => acc + if a ∈ P then 1 else 0) 0),
            Rat.add_assoc (m_rem a) (Qs.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0)
              (if a ∈ Q then 1 else 0),
            Rat.add_comm (Qs.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0)
              (if a ∈ Q then 1 else 0)]
    · -- Peel P from j₂
      let m' : Fin G.numArcs → Rat := fun a => m a - (if a ∈ P then 1 else 0)
      have hm'_nat : ∀ a, ∃ n : Nat, m' a = (n : Rat) := by
        intro a
        rcases hm_nat a with ⟨n, hn⟩
        by_cases haP : a ∈ P
        · have hpos := hPpos a haP
          rw [hn] at hpos
          have hn_pos : 0 < n := Rat.natCast_lt_natCast.mp hpos
          refine ⟨n - 1, ?_⟩
          simp only [m', haP, ↓reduceIte, hn]
          have h1cast : ((1 : Nat) : Rat) = 1 := rfl
          have hcast : (n : Rat) = ((n - 1 : Nat) : Rat) + 1 := by
            rw [← h1cast, ← Rat.natCast_add, show n - 1 + 1 = n by omega]
          rw [hcast, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        · exact ⟨n, by simp [m', haP, rat_sub_zero, hn]⟩
      have hcons' : ∀ v, outFlow G m' v - inFlow G m' v =
          netSupply G s t₁ t₂ (j₁ : Rat) ((j₂ - 1 : Nat) : Rat) v := by
        intro v
        have hout : outFlow G m' v = outFlow G m v - outFlow G (fun a => if a ∈ P then 1 else 0) v := by
          unfold outFlow; rw [← sumFin_sub]; congr 1; funext a
          by_cases hs : G.src a = v <;> simp [m', hs, Rat.sub_self]
        have hin : inFlow G m' v = inFlow G m v - inFlow G (fun a => if a ∈ P then 1 else 0) v := by
          unfold inFlow; rw [← sumFin_sub]; congr 1; funext a
          by_cases hd : G.dst a = v <;> simp [m', hd, Rat.sub_self]
        rw [hout, hin]
        have hrearr : (outFlow G m v - outFlow G (fun a => if a ∈ P then 1 else 0) v) -
            (inFlow G m v - inFlow G (fun a => if a ∈ P then 1 else 0) v) =
            (outFlow G m v - inFlow G m v) -
            (outFlow G (fun a => if a ∈ P then 1 else 0) v - inFlow G (fun a => if a ∈ P then 1 else 0) v) := by
          rw [Rat.sub_eq_add_neg (outFlow G m v - _), Rat.sub_eq_add_neg (outFlow G m v),
              Rat.sub_eq_add_neg (inFlow G m v), Rat.neg_add, Rat.neg_neg,
              Rat.sub_eq_add_neg (outFlow G m v - inFlow G m v),
              Rat.sub_eq_add_neg (outFlow G (fun a => if a ∈ P then 1 else 0) v),
              Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg (outFlow G m v),
              Rat.add_assoc, Rat.add_assoc]
          congr 1; rw [← Rat.add_assoc, Rat.add_comm (-outFlow G (fun a => if a ∈ P then 1 else 0) v), Rat.add_assoc]
        rw [hrearr, hcons v, simplePath_flow_balance G s t₂ P hP 1 v]
        unfold netSupply
        have hj2_eq : (j₂ : Rat) = ((j₂ - 1 : Nat) : Rat) + 1 := by
          have h1cast : ((1 : Nat) : Rat) = 1 := rfl
          rw [← h1cast, ← Rat.natCast_add, show j₂ - 1 + 1 = j₂ by omega]
        rw [hj2_eq]
        by_cases hvs : v = s <;> by_cases hv2 : v = t₂
        · exact absurd (hvs.symm.trans hv2) hs2
        · rw [hvs] at hv2
          simp only [hvs, hv2, ↓reduceIte, rat_sub_zero]
          rw [← Rat.add_assoc (j₁ : Rat) ((j₂ - 1 : Nat) : Rat) 1,
              Rat.sub_eq_add_neg ((j₁ : Rat) + ((j₂ - 1 : Nat) : Rat) + 1),
              Rat.sub_eq_add_neg (((j₁ : Rat) + ((j₂ - 1 : Nat) : Rat) + 1) + -if s = t₁ then (j₁ : Rat) else 0),
              Rat.add_assoc ((j₁ : Rat) + ((j₂ - 1 : Nat) : Rat)) 1 (-if s = t₁ then (j₁ : Rat) else 0),
              Rat.add_comm 1 (-if s = t₁ then (j₁ : Rat) else 0),
              ← Rat.add_assoc ((j₁ : Rat) + ((j₂ - 1 : Nat) : Rat)) (-if s = t₁ then (j₁ : Rat) else 0) 1,
              Rat.add_assoc (((j₁ : Rat) + ((j₂ - 1 : Nat) : Rat)) + -if s = t₁ then (j₁ : Rat) else 0) 1 (-1),
              Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
        · rw [hv2] at hvs
          simp only [hvs, hv2, ↓reduceIte]
          rw [Rat.sub_eq_add_neg (0 : Rat) 1, Rat.zero_add,
              Rat.sub_eq_add_neg _ (-1), Rat.neg_neg,
              Rat.sub_eq_add_neg _ (((j₂ - 1 : Nat) : Rat) + 1), Rat.neg_add,
              Rat.add_assoc _ (-((j₂ - 1 : Nat) : Rat) + -1) 1,
              Rat.add_assoc (-((j₂ - 1 : Nat) : Rat)) (-1) 1,
              Rat.neg_add_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
        · simp [hvs, hv2, Rat.sub_self, rat_sub_zero]
      rcases ih j₁ (j₂ - 1) m' (by omega) hm'_nat hcons' with
        ⟨Qs, Ps, m_rem, hQslen, hPslen, hQs, hPs, hmrem0, hmrem_cons, hdecomp⟩
      refine ⟨Qs, P :: Ps, m_rem, hQslen, by simp [hPslen]; omega, hQs, ?_, hmrem0, hmrem_cons, ?_⟩
      · intro R hR; rcases List.mem_cons.mp hR with rfl | hR'; exact hP; exact hPs R hR'
      · intro a
        have ha := hdecomp a
        simp only [m'] at ha
        have hfold : (P :: Ps).foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 =
            (if a ∈ P then 1 else 0) + Ps.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 := by
          simp only [List.foldl_cons, Rat.zero_add]
          exact foldl_add_init Ps (fun R => if a ∈ R then (1 : Rat) else 0) _
        rw [hfold]
        have := congrArg (· + if a ∈ P then (1 : Rat) else 0) ha
        rw [Rat.sub_eq_add_neg (m a), Rat.add_assoc (m a), Rat.neg_add_cancel, Rat.add_zero] at this
        rw [this,
            Rat.add_assoc (m_rem a + Qs.foldl (fun acc Q => acc + if a ∈ Q then 1 else 0) 0)
              (Ps.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0) (if a ∈ P then 1 else 0),
            Rat.add_comm (Ps.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0) (if a ∈ P then 1 else 0)]

private theorem uCycleVec_le_one {n : Nat} (W : List (Fin n × Bool)) (a : Fin n) :
    uCycleVec W a ≤ 1 := by
  unfold uCycleVec
  by_cases h1 : (a, true) ∈ W <;> by_cases h2 : (a, false) ∈ W
  · simp only [h1, ↓reduceIte]; exact Rat.le_refl
  · simp only [h1, ↓reduceIte]; exact Rat.le_refl
  · simp only [h1, h2, ↓reduceIte]; exact Rat.intCast_le_intCast.mpr (by decide : (-1 : Int) ≤ 1)
  · simp only [h1, h2, ↓reduceIte]; exact Rat.intCast_le_intCast.mpr (by decide : (0 : Int) ≤ 1)

private theorem neg_uCycleVec_le_one {n : Nat} (W : List (Fin n × Bool)) (a : Fin n) :
    -uCycleVec W a ≤ 1 := by
  unfold uCycleVec
  by_cases h1 : (a, true) ∈ W <;> by_cases h2 : (a, false) ∈ W
  · simp only [h1, ↓reduceIte]; exact Rat.intCast_le_intCast.mpr (by decide : (-1 : Int) ≤ 1)
  · simp only [h1, ↓reduceIte]; exact Rat.intCast_le_intCast.mpr (by decide : (-1 : Int) ≤ 1)
  · simp only [h1, h2, ↓reduceIte, Rat.neg_neg]; exact Rat.le_refl
  · simp only [h1, h2, ↓reduceIte, Rat.neg_zero]; exact Rat.intCast_le_intCast.mpr (by decide : (0 : Int) ≤ 1)

private theorem exists_rounded_int_flow
    (G : Digraph) (s t₁ t₂ : Fin G.numVerts) (hs1 : s ≠ t₁) (hs2 : s ≠ t₂)
    (D : Rat) (kInt : Int) (k : Nat) (hk_cast : (k : Rat) = (kInt : Rat))
    (θ : Rat) (hD_eq : D = (k : Rat) + θ) (hθ_nonneg : 0 ≤ θ) (hθ_lt1 : θ < 1)
    (L : Fin G.numArcs → Bool) (f_star : Fin G.numArcs → Rat)
    (hf_star : Feasible G s t₁ t₂ D L f_star) (hf_for : IsForest G (freeArc G L f_star))
    (cπ : Fin G.numArcs → Rat) (hcπ_free : ∀ a, freeArc G L f_star a = true → cπ a = 0) :
    ∃ y : Fin G.numArcs → Rat,
      (∀ a, ∃ n : Nat, y a = (n : Rat)) ∧
      (∀ a, L a = true → y a ≤ 1) ∧
      (∀ a, 0 < y a → 0 < f_star a) ∧
      (∀ v, outFlow G y v - inFlow G y v = netSupply G s t₁ t₂ (k : Rat) 1 v) ∧
      totalCost G cπ y = totalCost G cπ f_star := by
  by_cases hθ0 : θ = 0
  · have hDk : D = (k : Rat) := by rw [hD_eq, hθ0, Rat.add_zero]
    have hf_int : ∀ a, ∃ z : Int, f_star a = (z : Rat) := by
      apply forest_int_flow G (freeArc G L f_star) hf_for f_star
      · intro a ha
        by_cases hf0 : f_star a = 0
        · exact ⟨0, hf0⟩
        · have hpos : 0 < f_star a := Rat.lt_of_le_of_ne (hf_star.1 a) (Ne.symm hf0)
          by_cases hL : L a = true
          · by_cases hf1 : f_star a = 1
            · exact ⟨1, hf1⟩
            · have hlt : f_star a < 1 := Rat.lt_of_le_of_ne (hf_star.2.1 a hL) hf1
              have hSt : freeArc G L f_star a = true := freeArc_iff.mpr ⟨hpos, fun _ => hlt⟩
              rw [ha] at hSt; exact absurd hSt (by decide)
          · have hSt : freeArc G L f_star a = true := freeArc_iff.mpr ⟨hpos, fun h => absurd h hL⟩
            rw [ha] at hSt; exact absurd hSt (by decide)
      · intro v
        rw [hf_star.2.2.2 v, hDk]
        unfold netSupply
        refine ⟨(if v = s then (kInt + 1) else 0) - (if v = t₁ then kInt else 0) - (if v = t₂ then 1 else 0), ?_⟩
        rw [Rat.intCast_sub, Rat.intCast_sub]
        congr 1; congr 1
        · by_cases hvs : v = s
          · simp [hvs, Rat.intCast_add, hk_cast]
          · simp [hvs]
        · by_cases hv1 : v = t₁
          · simp [hv1, hk_cast]
          · simp [hv1]
        · by_cases hv2 : v = t₂ <;> simp [hv2]
    refine ⟨f_star, fun a => ?_, hf_star.2.1, fun a h => h, fun v => ?_, rfl⟩
    · rcases hf_int a with ⟨z, hz⟩
      have hz0 : (0 : Int) ≤ z := Rat.intCast_le_intCast.mp (by rw [← hz]; exact hf_star.1 a)
      refine ⟨z.toNat, ?_⟩
      have : (z.toNat : Int) = z := Int.toNat_of_nonneg hz0
      rw [hz, ← Rat.intCast_natCast z.toNat, this]
    · rw [hf_star.2.2.2 v, hDk]
  · have hθ_pos : 0 < θ := Rat.lt_of_le_of_ne hθ_nonneg (Ne.symm hθ0)
    have hf_star_kθ : Feasible G s t₁ t₂ ((kInt : Rat) + θ) L f_star := by
      rw [← hk_cast, ← hD_eq]; exact hf_star
    rcases exists_theta_path G s t₁ t₂ kInt θ hθ_pos hθ_lt1 L f_star hf_star_kθ with
      ⟨piPath, hPiw, hPiS, hPind⟩
    let y : Fin G.numArcs → Rat := fun a => f_star a - θ * uCycleVec piPath a
    have hy_cons : ∀ v, outFlow G y v - inFlow G y v = netSupply G s t₁ t₂ (k : Rat) 1 v := by
      intro v
      have hout : outFlow G y v = outFlow G f_star v - θ * outFlow G (uCycleVec piPath) v := by
        unfold outFlow; rw [← sumFin_mul_left, ← sumFin_sub]; congr 1; funext a
        by_cases hs : G.src a = v <;> simp [y, hs, Rat.sub_self, Rat.mul_zero]
      have hin : inFlow G y v = inFlow G f_star v - θ * inFlow G (uCycleVec piPath) v := by
        unfold inFlow; rw [← sumFin_mul_left, ← sumFin_sub]; congr 1; funext a
        by_cases hd : G.dst a = v <;> simp [y, hd, Rat.sub_self, Rat.mul_zero]
      rw [hout, hin]
      have hrearr : (outFlow G f_star v - θ * outFlow G (uCycleVec piPath) v) -
          (inFlow G f_star v - θ * inFlow G (uCycleVec piPath) v) =
          (outFlow G f_star v - inFlow G f_star v) -
          θ * (outFlow G (uCycleVec piPath) v - inFlow G (uCycleVec piPath) v) := by
        rw [Rat.sub_eq_add_neg (outFlow G f_star v - _), Rat.sub_eq_add_neg (outFlow G f_star v),
            Rat.sub_eq_add_neg (inFlow G f_star v), Rat.neg_add, Rat.neg_neg,
            Rat.sub_eq_add_neg (outFlow G f_star v - inFlow G f_star v),
            Rat.sub_eq_add_neg (outFlow G (uCycleVec piPath) v), Rat.mul_add, Rat.mul_neg,
            Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg (outFlow G f_star v),
            Rat.add_assoc, Rat.add_assoc]
        congr 1; rw [← Rat.add_assoc, Rat.add_comm (-(θ * outFlow G (uCycleVec piPath) v)), Rat.add_assoc]
      rw [hrearr, hf_star.2.2.2 v, uCycleVec_walk_balance G s t₁ piPath hPind hPiw v, hD_eq]
      unfold netSupply
      by_cases hvs : v = s <;> by_cases hv1 : v = t₁ <;> by_cases hv2 : v = t₂
      · exact absurd (hvs.symm.trans hv1) hs1
      · exact absurd (hvs.symm.trans hv1) hs1
      · exact absurd (hvs.symm.trans hv2) hs2
      · rw [hvs] at hv1 hv2
        simp only [hvs, hv1, hv2, ↓reduceIte, rat_sub_zero, Rat.mul_one]
        rw [Rat.add_assoc (k : Rat) θ 1, Rat.add_comm θ 1, ← Rat.add_assoc (k : Rat) 1 θ,
            Rat.sub_eq_add_neg ((k : Rat) + 1 + θ), Rat.add_assoc ((k : Rat) + 1) θ (-θ),
            Rat.add_neg_cancel, Rat.add_zero]
      · rw [hv1] at hvs hv2
        have hts : t₂ ≠ s := fun h => hvs (hv2.trans h)
        simp only [hv1, hv2, hts, ↓reduceIte]
        rw [Rat.sub_eq_add_neg (0 - ((k : Rat) + θ)), Rat.sub_eq_add_neg (0 : Rat), Rat.zero_add,
            Rat.neg_add, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg (0 : Rat) 1, Rat.zero_add, Rat.mul_neg, Rat.mul_one, Rat.neg_neg,
            Rat.add_assoc (-(k : Rat) + -θ) (-1) θ, Rat.add_comm (-1) θ,
            ← Rat.add_assoc (-(k : Rat) + -θ) θ (-1),
            Rat.add_assoc (-(k : Rat)) (-θ) θ, Rat.neg_add_cancel, Rat.add_zero,
            ← Rat.sub_eq_add_neg, Rat.sub_eq_add_neg (0 : Rat) (k : Rat), Rat.zero_add]
      · rw [hv1] at hvs hv2
        simp only [hv1, hvs, hv2, ↓reduceIte, rat_sub_zero]
        rw [Rat.sub_eq_add_neg (0 : Rat) (k : Rat), Rat.zero_add,
            Rat.sub_eq_add_neg (0 : Rat), Rat.zero_add, Rat.neg_add,
            Rat.sub_eq_add_neg (0 : Rat) 1, Rat.zero_add, Rat.mul_neg, Rat.mul_one,
            Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_assoc (-(k : Rat)) (-θ) θ,
            Rat.neg_add_cancel, Rat.add_zero]
      · rw [hv2] at hvs hv1
        simp only [hv2, hvs, hv1, ↓reduceIte, Rat.sub_self, Rat.mul_zero, rat_sub_zero]
      · simp only [hvs, hv1, hv2, ↓reduceIte, Rat.sub_self, Rat.mul_zero]
    have hy_int : ∀ a, ∃ z : Int, y a = (z : Rat) := by
      apply forest_int_flow G (freeArc G L f_star) hf_for y
      · intro a ha
        have hnotT : (a, true) ∉ piPath := fun h => by
          have := hPiS (a, true) h; rw [ha] at this; exact absurd this (by decide)
        have hnotF : (a, false) ∉ piPath := fun h => by
          have := hPiS (a, false) h; rw [ha] at this; exact absurd this (by decide)
        have hy_eq : y a = f_star a := by
          simp [y, uCycleVec, hnotT, hnotF, Rat.mul_zero, rat_sub_zero]
        rw [hy_eq]
        by_cases hf0 : f_star a = 0
        · exact ⟨0, hf0⟩
        · have hpos : 0 < f_star a := Rat.lt_of_le_of_ne (hf_star.1 a) (Ne.symm hf0)
          by_cases hL : L a = true
          · by_cases hf1 : f_star a = 1
            · exact ⟨1, hf1⟩
            · have hlt : f_star a < 1 := Rat.lt_of_le_of_ne (hf_star.2.1 a hL) hf1
              have hSt : freeArc G L f_star a = true := freeArc_iff.mpr ⟨hpos, fun _ => hlt⟩
              rw [ha] at hSt; exact absurd hSt (by decide)
          · have hSt : freeArc G L f_star a = true := freeArc_iff.mpr ⟨hpos, fun h => absurd h hL⟩
            rw [ha] at hSt; exact absurd hSt (by decide)
      · intro v
        rw [hy_cons v]
        unfold netSupply
        refine ⟨(if v = s then (kInt + 1) else 0) - (if v = t₁ then kInt else 0) - (if v = t₂ then 1 else 0), ?_⟩
        rw [Rat.intCast_sub, Rat.intCast_sub]
        congr 1; congr 1
        · by_cases hvs : v = s <;> simp [hvs, Rat.intCast_add, hk_cast]
        · by_cases hv1 : v = t₁ <;> simp [hv1, hk_cast]
        · by_cases hv2 : v = t₂ <;> simp [hv2]
    have hy_nonneg : ∀ a, 0 ≤ y a := by
      intro a
      rcases hy_int a with ⟨z, hz⟩
      have hgt : (-1 : Int) < z := by
        apply Rat.intCast_lt_intCast.mp
        rw [← hz]
        have hu_le : uCycleVec piPath a ≤ 1 := uCycleVec_le_one piPath a
        have hmul : θ * uCycleVec piPath a ≤ θ := by
          have := Rat.mul_le_mul_of_nonneg_left hu_le (Rat.le_of_lt hθ_pos)
          rwa [Rat.mul_one] at this
        have hlt1 : θ * uCycleVec piPath a < 1 := rat_lt_of_le_of_lt hmul hθ_lt1
        have hsub : -1 < f_star a - θ * uCycleVec piPath a := by
          have h1 : (-1 : Rat) < -(θ * uCycleVec piPath a) := by
            have ha := (@Rat.add_lt_add_left _ _ (-1 : Rat)).mpr hlt1
            rw [Rat.neg_add_cancel] at ha
            have hb := (@Rat.add_lt_add_right _ _ (-(θ * uCycleVec piPath a))).mpr ha
            rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] at hb
            exact hb
          have h2 := (@Rat.add_le_add_right _ _ (-(θ * uCycleVec piPath a))).mpr (hf_star.1 a)
          rw [Rat.zero_add, ← Rat.sub_eq_add_neg] at h2
          exact rat_lt_of_lt_of_le h1 h2
        exact hsub
      have hz0 : (0 : Int) ≤ z := Int.add_one_le_of_lt hgt
      rw [hz]; exact Rat.intCast_le_intCast.mpr hz0
    have hy_L : ∀ a, L a = true → y a ≤ 1 := by
      intro a hLa
      by_cases hpi : (a, true) ∈ piPath ∨ (a, false) ∈ piPath
      · have ha_free : freeArc G L f_star a = true := by
          rcases hpi with h | h <;> exact hPiS _ h
        have hfa_lt : f_star a < 1 := (freeArc_iff.mp ha_free).2 hLa
        rcases hy_int a with ⟨z, hz⟩
        have hz_lt2 : z < (2 : Int) := by
          apply Rat.intCast_lt_intCast.mp
          rw [← hz]
          have hneg_u : -uCycleVec piPath a ≤ 1 := neg_uCycleVec_le_one piPath a
          have hmul : θ * (-uCycleVec piPath a) ≤ θ := by
            have := Rat.mul_le_mul_of_nonneg_left hneg_u (Rat.le_of_lt hθ_pos)
            rwa [Rat.mul_one] at this
          have hlt1 : -(θ * uCycleVec piPath a) < 1 := by
            rw [← Rat.mul_neg]; exact rat_lt_of_le_of_lt hmul hθ_lt1
          have hadd := (@Rat.add_lt_add_left _ _ (f_star a)).mpr hlt1
          have hadd2 := (@Rat.add_lt_add_right _ _ (1 : Rat)).mpr hfa_lt
          have h11 : (1 : Rat) + 1 = ((2 : Int) : Rat) := by
            rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl
          rw [← Rat.sub_eq_add_neg] at hadd
          have hlt2 : f_star a - θ * uCycleVec piPath a < ((2 : Int) : Rat) := by
            have h1 := rat_lt_of_lt_of_le hadd (Rat.le_of_lt hadd2)
            rwa [h11] at h1
          exact hlt2
        have hz1 : z ≤ (1 : Int) := Int.le_of_lt_add_one hz_lt2
        rw [hz, ← Rat.intCast_one]; exact Rat.intCast_le_intCast.mpr hz1
      · have h1 : (a, true) ∉ piPath := fun h => hpi (Or.inl h)
        have h2 : (a, false) ∉ piPath := fun h => hpi (Or.inr h)
        have hy_eq : y a = f_star a := by
          simp [y, uCycleVec, h1, h2, Rat.mul_zero, rat_sub_zero]
        rw [hy_eq]; exact hf_star.2.1 a hLa
    have hy_supp : ∀ a, 0 < y a → 0 < f_star a := by
      intro a ha
      by_cases hpi : (a, true) ∈ piPath ∨ (a, false) ∈ piPath
      · have ha_free : freeArc G L f_star a = true := by
          rcases hpi with h | h <;> exact hPiS _ h
        exact (freeArc_iff.mp ha_free).1
      · have h1 : (a, true) ∉ piPath := fun h => hpi (Or.inl h)
        have h2 : (a, false) ∉ piPath := fun h => hpi (Or.inr h)
        have hy_eq : y a = f_star a := by
          simp [y, uCycleVec, h1, h2, Rat.mul_zero, rat_sub_zero]
        rwa [hy_eq] at ha
    have hy_cost : totalCost G cπ y = totalCost G cπ f_star := by
      unfold totalCost
      have hfn : (fun a => cπ a * y a) = fun a => cπ a * f_star a := by
        funext a
        by_cases hpi : (a, true) ∈ piPath ∨ (a, false) ∈ piPath
        · have ha_free : freeArc G L f_star a = true := by
            rcases hpi with h | h <;> exact hPiS _ h
          have hc0 : cπ a = 0 := hcπ_free a ha_free
          simp [hc0, Rat.zero_mul]
        · have h1 : (a, true) ∉ piPath := fun h => hpi (Or.inl h)
          have h2 : (a, false) ∉ piPath := fun h => hpi (Or.inr h)
          have hy_eq : y a = f_star a := by
            simp [y, uCycleVec, h1, h2, Rat.mul_zero, rat_sub_zero]
          rw [hy_eq]
      rw [hfn]
    refine ⟨y, fun a => ?_, hy_L, hy_supp, hy_cons, hy_cost⟩
    rcases hy_int a with ⟨z, hz⟩
    have hz0 : (0 : Int) ≤ z := Rat.intCast_le_intCast.mp (by rw [← hz]; exact hy_nonneg a)
    refine ⟨z.toNat, ?_⟩
    have : (z.toNat : Int) = z := Int.toNat_of_nonneg hz0
    rw [hz, ← Rat.intCast_natCast z.toNat, this]

/-- **Goemans' Two-Terminal Cost-Preserving Unsplittable Flow Conjecture (`k = 2`, `c ≥ 0`)**:
For every finite directed graph `G`, source `s`, terminals `t₁, t₂`, rational demands `d₁, d₂ > 0`,
nonnegative arc costs `c ≥ 0`, and fractional flow `x`, there exist simple paths `P₁` (`s → t₁`)
and `P₂` (`s → t₂`) whose unsplittable flow `y = d₁ χ(P₁) + d₂ χ(P₂)` satisfies both
the congestion bound `y_a ≤ x_a + max d₁ d₂` and the cost bound `∑ c_a y_a ≤ ∑ c_a x_a`. -/
theorem two_terminal_goemans_conjecture : TwoTerminalConjecture := by
  intro G s t₁ t₂ d₁ d₂ c x hd₁ hd₂ hc hx
  -- WLOG d₂ ≤ d₁
  suffices hmain : ∀ (t₁' t₂' : Fin G.numVerts) (d₁' d₂' : Rat),
      0 < d₁' → 0 < d₂' → d₂' ≤ d₁' →
      IsFractionalFlow G s t₁' t₂' d₁' d₂' x →
      ∃ P₁ P₂, IsValidUnsplittableSolution G s t₁' t₂' d₁' d₂' c x P₁ P₂ by
    by_cases hle : d₂ ≤ d₁
    · exact hmain t₁ t₂ d₁ d₂ hd₁ hd₂ hle hx
    · have hle' : d₁ ≤ d₂ := Rat.le_of_lt (Rat.not_le.mp hle)
      have hx' : IsFractionalFlow G s t₂ t₁ d₂ d₁ x := ⟨hx.1, fun v => by rw [hx.2 v, netSupply_swap]⟩
      rcases hmain t₂ t₁ d₂ d₁ hd₂ hd₁ hle' hx' with ⟨P₂, P₁, hsol⟩
      exact ⟨P₁, P₂, isValidUnsplittableSolution_swap G s t₁ t₂ d₁ d₂ c x P₁ P₂ hsol⟩
  clear t₁ t₂ d₁ d₂ hd₁ hd₂ hx
  intro t₁ t₂ d₁ d₂ hd₁ hd₂ hdle hx
  -- Handle degenerate terminal cases s = t₁ and s = t₂
  by_cases hs1 : s = t₁
  · subst hs1; exact degenerate_s_eq_t1 G s t₂ d₁ d₂ hd₁ hd₂ c x hc hx
  by_cases hs2 : s = t₂
  · subst hs2; exact degenerate_s_eq_t2 G s t₁ d₁ d₂ hd₁ hd₂ c x hc hx
  -- Normalize by d₂ > 0
  have hd2_ne : d₂ ≠ 0 := Rat.ne_of_gt hd₂
  have hinv_pos : 0 < d₂⁻¹ := Rat.inv_pos.mpr hd₂
  let D : Rat := d₁ / d₂
  let f₀ : Fin G.numArcs → Rat := fun a => x a / d₂
  let L : Fin G.numArcs → Bool := fun a => decide (f₀ a < 1)
  have hD_ge1 : 1 ≤ D := by
    have hmul := Rat.mul_le_mul_of_nonneg_right hdle (Rat.le_of_lt hinv_pos)
    rwa [Rat.mul_inv_cancel d₂ hd2_ne, ← Rat.div_def] at hmul
  have hf₀_feas : Feasible G s t₁ t₂ D L f₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a; exact Rat.mul_nonneg (hx.1 a) (Rat.le_of_lt hinv_pos)
    · intro a hL
      simp only [L, decide_eq_true_eq] at hL
      exact Rat.le_of_lt hL
    · intro a; exact Rat.mul_nonneg (hx.1 a) (Rat.le_of_lt hinv_pos)
    · intro v
      have hout : outFlow G f₀ v = outFlow G x v * d₂⁻¹ := by
        unfold outFlow; rw [← sumFin_mul_right]; congr 1; funext a
        by_cases hs : G.src a = v <;> simp [f₀, Rat.div_def, hs, Rat.zero_mul]
      have hin : inFlow G f₀ v = inFlow G x v * d₂⁻¹ := by
        unfold inFlow; rw [← sumFin_mul_right]; congr 1; funext a
        by_cases hd : G.dst a = v <;> simp [f₀, Rat.div_def, hd, Rat.zero_mul]
      rw [hout, hin, Rat.sub_eq_add_neg (outFlow G x v * d₂⁻¹), ← Rat.neg_mul,
          ← Rat.add_mul, ← Rat.sub_eq_add_neg, hx.2 v]
      unfold netSupply
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.add_mul,
          Rat.neg_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
      congr 1; congr 1
      · by_cases hvs : v = s
        · simp [hvs, D, Rat.div_def, Rat.add_mul, Rat.mul_inv_cancel d₂ hd2_ne]
        · simp [hvs, Rat.zero_mul]
      · by_cases hv1 : v = t₁
        · simp [hv1, D, Rat.div_def]
        · simp [hv1, Rat.zero_mul]
      · by_cases hv2 : v = t₂
        · simp [hv2, Rat.mul_inv_cancel d₂ hd2_ne]
        · simp [hv2, Rat.zero_mul]
  -- Optimal forest-supported flow f* and Bellman-Ford potentials π
  rcases exists_optimal_forest_flow G s t₁ t₂ D L c hc f₀ hf₀_feas with
    ⟨f_star, hf_star, hf_for, hf_le_f0, hopt⟩
  rcases bellman_ford_potentials G s t₁ t₂ D L c hc f_star hf_star hopt with
    ⟨π, hcπ_supp, hcπ_free⟩
  let cπ : Fin G.numArcs → Rat := fun a => c a + π (G.src a) - π (G.dst a)
  -- Floor decomposition D = k + θ with k ≥ 1, 0 ≤ θ < 1
  let kInt : Int := D.floor
  have hkInt_le : (kInt : Rat) ≤ D := Rat.floor_le D
  have hD_lt : D < ((kInt + 1 : Int) : Rat) := Rat.lt_floor_add_one D
  have hkInt_ge1 : (1 : Int) ≤ kInt := by
    have h1lt : ((1 : Int) : Rat) < ((kInt + 1 : Int) : Rat) := by
      rw [Rat.intCast_one]; exact rat_lt_of_le_of_lt hD_ge1 hD_lt
    have h1lt_int := Rat.intCast_lt_intCast.mp h1lt
    omega
  let k : Nat := kInt.toNat
  have hk_ge1 : 1 ≤ k := by omega
  have hk_cast : (k : Rat) = (kInt : Rat) := by
    have : (k : Int) = kInt := Int.toNat_of_nonneg (by omega)
    rw [← Rat.intCast_natCast k, this]
  let θ : Rat := D - (k : Rat)
  have hD_eq : D = (k : Rat) + θ := by
    simp only [θ, Rat.sub_eq_add_neg, Rat.add_comm D, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  have hθ_nonneg : 0 ≤ θ := (Rat.le_iff_sub_nonneg _ _).mp (hk_cast ▸ hkInt_le)
  have hθ_lt1 : θ < 1 := by
    have hlt : D < (k : Rat) + 1 := by
      rw [hk_cast, ← Rat.intCast_one, ← Rat.intCast_add]; exact hD_lt
    have hsub := (@Rat.add_lt_add_right _ _ (-(k : Rat))).mpr hlt
    rw [← Rat.sub_eq_add_neg, Rat.add_comm (k : Rat) 1, Rat.add_assoc 1 (k : Rat) (-(k : Rat)),
        Rat.add_neg_cancel, Rat.add_zero] at hsub
    exact hsub
  -- Construct integral (k, 1)-flow y with y ≤ 1 on L, 0 < y a → 0 < f* a, and (cπ)^T y = (cπ)^T f*
  have hy_ex := exists_rounded_int_flow G s t₁ t₂ hs1 hs2 D kInt k hk_cast θ hD_eq hθ_nonneg hθ_lt1
      L f_star hf_star hf_for cπ hcπ_free
  rcases hy_ex with ⟨y, hy_nat, hy_L, hy_supp, hy_cons, hy_cost⟩
  have hy_cons' : ∀ v, outFlow G y v - inFlow G y v = netSupply G s t₁ t₂ (k : Rat) ((1 : Nat) : Rat) v := by
    intro v; rw [hy_cons v]; rw [show ((1 : Nat) : Rat) = 1 from rfl]
  rcases extract_paths_nat_flow G s t₁ t₂ hs1 hs2 (k + 1) k 1 y rfl hy_nat hy_cons' with
    ⟨Qs, Ps, m_rem, hQslen, hPslen, hQs, hPs, hmrem0, hmrem_cons, hdecomp⟩
  have hPs_ex : ∃ P₂, Ps = [P₂] := by
    cases Ps with
    | nil => simp at hPslen
    | cons P₂ rest =>
      cases rest with
      | nil => exact ⟨P₂, rfl⟩
      | cons _ _ => simp at hPslen
  rcases hPs_ex with ⟨P₂, rfl⟩
  have hP2_simple : IsSimplePath G s t₂ P₂ := hPs P₂ List.mem_cons_self
  have hQs_ne : ∃ Q ∈ Qs, True := by
    cases Qs with
    | nil => simp at hQslen; omega
    | cons Q _ => exact ⟨Q, List.mem_cons_self, trivial⟩
  rcases exists_min_on_list Qs (fun _ => True) (pathCost cπ) hQs_ne with
    ⟨P₁, hP1_mem, _, hP1_min⟩
  have hP1_simple : IsSimplePath G s t₁ P₁ := hQs P₁ hP1_mem
  have hcong : CongestionBound G x (unsplittableFlow G d₁ d₂ P₁ P₂) d₁ d₂ := by
    rw [congestionBound_iff_of_div G x d₁ d₂ hd₂ hdle hx.1 P₁ P₂]
    intro a ha1 ha2
    apply Classical.byContradiction
    intro hlt
    have hLa : L a = true := decide_eq_true (Rat.not_le.mp hlt)
    have hy_le1 : y a ≤ 1 := hy_L a hLa
    have hy_ge2 : (2 : Rat) ≤ y a := by
      rw [hdecomp a]
      have hP2_fold : ([P₂] : List (List (Fin G.numArcs))).foldl (fun acc P => acc + if a ∈ P then (1 : Rat) else 0) 0 = 1 := by
        simp [ha2, Rat.zero_add]
      have hfold_nonneg : ∀ (a : Fin G.numArcs) (L : List (List (Fin G.numArcs))),
          0 ≤ L.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 := by
        intro a L
        induction L with
        | nil => exact Rat.le_refl
        | cons R rs ihr =>
          simp only [List.foldl_cons, Rat.zero_add]
          rw [foldl_add_init rs (fun R => if a ∈ R then (1 : Rat) else 0)]
          have hR : (0 : Rat) ≤ if a ∈ R then 1 else 0 := by
            by_cases h : a ∈ R <;> simp [h]; exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
          have hadd := (@Rat.add_le_add_left _ _ (if a ∈ R then (1 : Rat) else 0)).mpr ihr
          rw [Rat.add_zero] at hadd; exact Rat.le_trans hR hadd
      have hfold_ge1 : ∀ (a : Fin G.numArcs) (L : List (List (Fin G.numArcs))) {Q : List (Fin G.numArcs)},
          Q ∈ L → a ∈ Q → (1 : Rat) ≤ L.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 := by
        intro a L Q hQ haQ
        induction L with
        | nil => simp at hQ
        | cons R rs ihr =>
          simp only [List.foldl_cons, Rat.zero_add]
          rw [foldl_add_init rs (fun R => if a ∈ R then (1 : Rat) else 0)]
          rcases List.mem_cons.mp hQ with rfl | hmem
          · simp only [haQ, ↓reduceIte]
            have hadd := (@Rat.add_le_add_left _ _ (1 : Rat)).mpr (hfold_nonneg a rs)
            rwa [Rat.add_zero] at hadd
          · have hR0 : (0 : Rat) ≤ if a ∈ R then 1 else 0 := by
              by_cases h : a ∈ R <;> simp [h]; exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
            have hadd := (@Rat.add_le_add_right _ _ (rs.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0)).mpr hR0
            rw [Rat.zero_add] at hadd; exact Rat.le_trans (ihr hmem) hadd
      have hQs_ge1 : (1 : Rat) ≤ Qs.foldl (fun acc Q => acc + if a ∈ Q then (1 : Rat) else 0) 0 :=
        hfold_ge1 a Qs hP1_mem ha1
      rw [hP2_fold]
      have h01 := (@Rat.add_le_add_right _ _ (Qs.foldl (fun acc Q => acc + if a ∈ Q then (1 : Rat) else 0) 0)).mpr (hmrem0 a)
      rw [Rat.zero_add] at h01
      have h12 := (@Rat.add_le_add_right _ _ (1 : Rat)).mpr (Rat.le_trans hQs_ge1 h01)
      have h211 : ((2 : Int) : Rat) ≤ ((1 : Int) : Rat) + ((1 : Int) : Rat) := by
        rw [← Rat.intCast_add]; exact Rat.intCast_le_intCast.mpr (by decide : (2 : Int) ≤ 1 + 1)
      exact Rat.le_trans h211 h12
    have h21 : ((2 : Int) : Rat) ≤ ((1 : Int) : Rat) := Rat.le_trans hy_ge2 hy_le1
    exact absurd (Rat.intCast_le_intCast.mp h21) (by decide : ¬ (2 : Int) ≤ 1)
  have hQ_nonpos : ∀ Q ∈ Qs, pathCost cπ Q ≤ 0 := by
    intro Q hQmem
    have hQsim := hQs Q hQmem
    have hQ_arc_nonpos : ∀ a ∈ Q, cπ a ≤ 0 := by
      intro a haQ
      have hya_pos : 0 < y a := by
        rw [hdecomp a]
        have hfold_nonneg : ∀ (L : List (List (Fin G.numArcs))),
            0 ≤ L.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 := by
          intro L
          induction L with
          | nil => exact Rat.le_refl
          | cons R rs ihr =>
            simp only [List.foldl_cons, Rat.zero_add]
            rw [foldl_add_init rs (fun R => if a ∈ R then (1 : Rat) else 0)]
            have hR : (0 : Rat) ≤ if a ∈ R then 1 else 0 := by
              by_cases h : a ∈ R <;> simp [h]; exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
            have hadd := (@Rat.add_le_add_left _ _ (if a ∈ R then (1 : Rat) else 0)).mpr ihr
            rw [Rat.add_zero] at hadd; exact Rat.le_trans hR hadd
        have hfold_ge1 : ∀ (L : List (List (Fin G.numArcs))) {Q : List (Fin G.numArcs)},
            Q ∈ L → a ∈ Q → (1 : Rat) ≤ L.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 := by
          intro L Q hQ haQ
          induction L with
          | nil => simp at hQ
          | cons R rs ihr =>
            simp only [List.foldl_cons, Rat.zero_add]
            rw [foldl_add_init rs (fun R => if a ∈ R then (1 : Rat) else 0)]
            rcases List.mem_cons.mp hQ with rfl | hmem
            · simp only [haQ, ↓reduceIte]
              have hadd := (@Rat.add_le_add_left _ _ (1 : Rat)).mpr (hfold_nonneg rs)
              rwa [Rat.add_zero] at hadd
            · have hR0 : (0 : Rat) ≤ if a ∈ R then 1 else 0 := by
                by_cases h : a ∈ R <;> simp [h]; exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
              have hadd := (@Rat.add_le_add_right _ _ (rs.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0)).mpr hR0
              rw [Rat.zero_add] at hadd; exact Rat.le_trans (ihr hmem) hadd
        have hQs_ge1 : (1 : Rat) ≤ Qs.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0 :=
          hfold_ge1 Qs hQmem haQ
        have hP2_0 : (0 : Rat) ≤ ([P₂] : List (List (Fin G.numArcs))).foldl (fun acc P => acc + if a ∈ P then (1 : Rat) else 0) 0 := by
          by_cases h : a ∈ P₂ <;> simp [h, Rat.zero_add]; exact Rat.le_of_lt (by decide : (0 : Rat) < 1)
        have h01 := (@Rat.add_le_add_right _ _ (Qs.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0)).mpr (hmrem0 a)
        rw [Rat.zero_add] at h01
        have hge1 := Rat.le_trans hQs_ge1 h01
        have hsum := (@Rat.add_le_add_right _ _ (([P₂] : List (List (Fin G.numArcs))).foldl (fun acc P => acc + if a ∈ P then (1 : Rat) else 0) 0)).mpr hge1
        have hge1' := Rat.le_trans (by
          have := (@Rat.add_le_add_left _ _ (1 : Rat)).mpr hP2_0; rwa [Rat.add_zero] at this) hsum
        exact rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) hge1'
      exact hcπ_supp a (hy_supp a hya_pos)
    clear hQsim
    have hpath_le : ∀ P : List (Fin G.numArcs), (∀ a ∈ P, cπ a ≤ 0) → pathCost cπ P ≤ 0 := by
      intro P hP
      induction P with
      | nil => rw [pathCost_nil]; exact Rat.le_refl
      | cons a as iha =>
        rw [pathCost_cons]
        have ha0 := hP a List.mem_cons_self
        have has0 := iha (fun b hb => hP b (List.mem_cons_of_mem a hb))
        have hadd := (@Rat.add_le_add_left _ _ (cπ a)).mpr has0
        rw [Rat.add_zero] at hadd; exact Rat.le_trans hadd ha0
    exact hpath_le Q hQ_arc_nonpos
  have hP1_nonpos : pathCost cπ P₁ ≤ 0 := hQ_nonpos P₁ hP1_mem
  have hmrem_cost : 0 ≤ totalCost G cπ m_rem := by
    have hdiff := totalCost_potential_diff G c π (fun _ => 0) m_rem (fun v => by
      unfold outFlow inFlow; simp [sumFin_const_zero, Rat.sub_self]; exact (hmrem_cons v).symm)
    have h0a : totalCost G cπ (fun _ => 0) = 0 := by
      unfold totalCost; simp [Rat.mul_zero, sumFin_const_zero]
    have h0b : totalCost G c (fun _ => 0) = 0 := by
      unfold totalCost; simp [Rat.mul_zero, sumFin_const_zero]
    rw [h0a, h0b, rat_sub_zero, rat_sub_zero] at hdiff
    rw [hdiff]
    exact sumFin_nonneg (fun a => Rat.mul_nonneg (hc a) (hmrem0 a))
  have hy_decomp_cost : totalCost G cπ y =
      totalCost G cπ m_rem + Qs.foldl (fun acc Q => acc + pathCost cπ Q) 0 + pathCost cπ P₂ := by
    have hy_sum : totalCost G cπ y =
        totalCost G cπ m_rem +
        totalCost G cπ (fun a => Qs.foldl (fun acc Q => acc + if a ∈ Q then 1 else 0) 0) +
        totalCost G cπ (fun a => if a ∈ P₂ then 1 else 0) := by
      unfold totalCost
      have hfn : (fun a => cπ a * y a) = fun a =>
          cπ a * m_rem a +
          cπ a * (Qs.foldl (fun acc Q => acc + if a ∈ Q then 1 else 0) 0) +
          cπ a * (if a ∈ P₂ then 1 else 0) := by
        funext a; rw [hdecomp a]
        have hP2_f : ([P₂] : List (List (Fin G.numArcs))).foldl (fun acc P => acc + if a ∈ P then (1 : Rat) else 0) 0 =
            if a ∈ P₂ then 1 else 0 := by simp [Rat.zero_add]
        rw [hP2_f, Rat.mul_add, Rat.mul_add]
      rw [hfn, sumFin_add, sumFin_add]
    have hP2_tc : totalCost G cπ (fun a => if a ∈ P₂ then 1 else 0) = pathCost cπ P₂ := by
      rw [totalCost_simplePath G cπ 1 s t₂ P₂ hP2_simple, Rat.one_mul]
    have hQs_tc : totalCost G cπ (fun a => Qs.foldl (fun acc Q => acc + if a ∈ Q then 1 else 0) 0) =
        Qs.foldl (fun acc Q => acc + pathCost cπ Q) 0 := by
      have hfold_tc : ∀ (L : List (List (Fin G.numArcs))),
          (∀ Q ∈ L, IsSimplePath G s t₁ Q) →
          totalCost G cπ (fun a => L.foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0) =
          L.foldl (fun acc Q => acc + pathCost cπ Q) 0 := by
        intro L hL
        induction L with
        | nil => unfold totalCost; simp [Rat.mul_zero, sumFin_const_zero]
        | cons Q rest ihq =>
          have hsplit : totalCost G cπ (fun a => (if a ∈ Q then (1 : Rat) else 0) + rest.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0) =
              totalCost G cπ (fun a => if a ∈ Q then 1 else 0) +
              totalCost G cπ (fun a => rest.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0) := by
            unfold totalCost; rw [← sumFin_add]; congr 1; funext a; exact Rat.mul_add _ _ _
          have hfn_q : (fun a => (Q :: rest).foldl (fun acc R => acc + if a ∈ R then (1 : Rat) else 0) 0) =
              fun a => (if a ∈ Q then (1 : Rat) else 0) + rest.foldl (fun acc R => acc + if a ∈ R then 1 else 0) 0 := by
            funext a; simp only [List.foldl_cons, Rat.zero_add]; exact foldl_add_init rest _ _
          rw [← hfn_q] at hsplit
          have hQsim := hL Q List.mem_cons_self
          rw [hsplit, totalCost_simplePath G cπ 1 s t₁ Q hQsim, Rat.one_mul,
              ihq (fun R hR => hL R (List.mem_cons_of_mem Q hR))]
          simp only [List.foldl_cons, Rat.zero_add]
          rw [foldl_add_init rest (pathCost cπ) (pathCost cπ Q)]
      exact hfold_tc Qs hQs
    rw [hy_sum, hQs_tc, hP2_tc]
  have hQs_ge_kP1 : (k : Rat) * pathCost cπ P₁ ≤ Qs.foldl (fun acc Q => acc + pathCost cπ Q) 0 := by
    have hgen : ∀ (L : List (List (Fin G.numArcs))),
        (∀ Q ∈ L, pathCost cπ P₁ ≤ pathCost cπ Q) →
        (L.length : Rat) * pathCost cπ P₁ ≤ L.foldl (fun acc Q => acc + pathCost cπ Q) 0 := by
      intro L hL
      induction L with
      | nil => simp [Rat.zero_mul]
      | cons Q rest ihl =>
        simp only [List.length_cons, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
          Rat.add_mul, Rat.one_mul, List.foldl_cons, Rat.zero_add]
        rw [foldl_add_init rest (pathCost cπ)]
        have h1 := hL Q List.mem_cons_self
        have h2 := ihl (fun R hR => hL R (List.mem_cons_of_mem Q hR))
        have hadd1 := (@Rat.add_le_add_right _ _ ((rest.length : Rat) * pathCost cπ P₁)).mpr h1
        have hadd2 := (@Rat.add_le_add_left _ _ (pathCost cπ Q)).mpr h2
        rw [Rat.add_comm ((rest.length : Rat) * pathCost cπ P₁) (pathCost cπ P₁)]
        exact Rat.le_trans hadd1 hadd2
    rw [← hQslen]
    exact hgen Qs (fun Q hQ => hP1_min Q hQ trivial)
  have hD_le_k : D * pathCost cπ P₁ ≤ (k : Rat) * pathCost cπ P₁ := by
    rw [hD_eq, Rat.add_mul]
    have hθ_nonpos : θ * pathCost cπ P₁ ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left hP1_nonpos hθ_nonneg
      rwa [Rat.mul_zero] at this
    have hadd := (@Rat.add_le_add_left _ _ ((k : Rat) * pathCost cπ P₁)).mpr hθ_nonpos
    rwa [Rat.add_zero] at hadd
  have hunspl_cπ : totalCost G cπ (unsplittableFlow G D 1 P₁ P₂) ≤ totalCost G cπ f_star := by
    have htc_eq : totalCost G cπ (unsplittableFlow G D 1 P₁ P₂) =
        D * pathCost cπ P₁ + pathCost cπ P₂ := by
      unfold totalCost unsplittableFlow
      have hfn : (fun a => cπ a * ((if a ∈ P₁ then D else 0) + (if a ∈ P₂ then 1 else 0))) =
          fun a => (cπ a * if a ∈ P₁ then D else 0) + (cπ a * if a ∈ P₂ then 1 else 0) := by
        funext a; exact Rat.mul_add _ _ _
      rw [hfn, sumFin_add,
          show sumFin (fun a => cπ a * if a ∈ P₁ then D else 0) = totalCost G cπ (fun a => if a ∈ P₁ then D else 0) from rfl,
          show sumFin (fun a => cπ a * if a ∈ P₂ then 1 else 0) = totalCost G cπ (fun a => if a ∈ P₂ then 1 else 0) from rfl,
          totalCost_simplePath G cπ D s t₁ P₁ hP1_simple,
          totalCost_simplePath G cπ 1 s t₂ P₂ hP2_simple, Rat.one_mul]
    rw [htc_eq, ← hy_cost, hy_decomp_cost]
    have h1 := Rat.le_trans hD_le_k hQs_ge_kP1
    have h2 := (@Rat.add_le_add_right _ _ (Qs.foldl (fun acc Q => acc + pathCost cπ Q) 0)).mpr hmrem_cost
    rw [Rat.zero_add] at h2
    have h3 := Rat.le_trans h1 h2
    exact (@Rat.add_le_add_right _ _ (pathCost cπ P₂)).mpr h3
  have hunspl_cons : ∀ v, outFlow G f_star v - inFlow G f_star v =
      outFlow G (unsplittableFlow G D 1 P₁ P₂) v - inFlow G (unsplittableFlow G D 1 P₁ P₂) v := by
    intro v
    rw [hf_star.2.2.2 v]
    have hout : outFlow G (unsplittableFlow G D 1 P₁ P₂) v =
        outFlow G (fun a => if a ∈ P₁ then D else 0) v + outFlow G (fun a => if a ∈ P₂ then 1 else 0) v := by
      unfold outFlow unsplittableFlow; rw [← sumFin_add]; congr 1; funext a
      by_cases hs : G.src a = v <;> simp [hs, Rat.add_zero]
    have hin : inFlow G (unsplittableFlow G D 1 P₁ P₂) v =
        inFlow G (fun a => if a ∈ P₁ then D else 0) v + inFlow G (fun a => if a ∈ P₂ then 1 else 0) v := by
      unfold inFlow unsplittableFlow; rw [← sumFin_add]; congr 1; funext a
      by_cases hd : G.dst a = v <;> simp [hd, Rat.add_zero]
    rw [hout, hin]
    have hrearr : (outFlow G (fun a => if a ∈ P₁ then D else 0) v + outFlow G (fun a => if a ∈ P₂ then 1 else 0) v) -
        (inFlow G (fun a => if a ∈ P₁ then D else 0) v + inFlow G (fun a => if a ∈ P₂ then 1 else 0) v) =
        (outFlow G (fun a => if a ∈ P₁ then D else 0) v - inFlow G (fun a => if a ∈ P₁ then D else 0) v) +
        (outFlow G (fun a => if a ∈ P₂ then 1 else 0) v - inFlow G (fun a => if a ∈ P₂ then 1 else 0) v) := by
      rw [Rat.sub_eq_add_neg (outFlow G _ v + _), Rat.neg_add,
          Rat.sub_eq_add_neg (outFlow G _ v), Rat.sub_eq_add_neg (outFlow G _ v),
          Rat.add_assoc, Rat.add_assoc]
      congr 1; rw [← Rat.add_assoc, Rat.add_comm (outFlow G (fun a => if a ∈ P₂ then 1 else 0) v), Rat.add_assoc]
    rw [hrearr, simplePath_flow_balance G s t₁ P₁ hP1_simple D v,
        simplePath_flow_balance G s t₂ P₂ hP2_simple 1 v]
    unfold netSupply
    rw [Rat.sub_eq_add_neg (if v = s then D else 0),
        Rat.sub_eq_add_neg (if v = s then 1 else 0),
        Rat.sub_eq_add_neg ((if v = s then D + 1 else 0) - _),
        Rat.sub_eq_add_neg (if v = s then D + 1 else 0),
        Rat.add_assoc (if v = s then D else 0),
        Rat.add_comm (-(if v = t₁ then D else 0)) ((if v = s then 1 else 0) + -(if v = t₂ then 1 else 0)),
        ← Rat.add_assoc (if v = s then D else 0),
        ← Rat.add_assoc (if v = s then D else 0) (if v = s then 1 else 0),
        Rat.add_assoc ((if v = s then D else 0) + (if v = s then 1 else 0)) (-(if v = t₂ then 1 else 0)) (-(if v = t₁ then D else 0)),
        Rat.add_comm (-(if v = t₂ then 1 else 0)) (-(if v = t₁ then D else 0)),
        ← Rat.add_assoc ((if v = s then D else 0) + (if v = s then 1 else 0))]
    congr 1; congr 1
    by_cases hvs : v = s <;> simp [hvs, Rat.add_zero]
  have hshift := totalCost_potential_diff G c π f_star (unsplittableFlow G D 1 P₁ P₂) hunspl_cons
  have hunspl_c : totalCost G c (unsplittableFlow G D 1 P₁ P₂) ≤ totalCost G c f_star := by
    have hdiff_nonpos : totalCost G cπ (unsplittableFlow G D 1 P₁ P₂) - totalCost G cπ f_star ≤ 0 := by
      have := (@Rat.add_le_add_right _ _ (-totalCost G cπ f_star)).mpr hunspl_cπ
      rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
    rw [hshift] at hdiff_nonpos
    have hadd := (@Rat.add_le_add_right _ _ (totalCost G c f_star)).mpr hdiff_nonpos
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at hadd
    exact hadd
  have hcost_f0 : totalCost G c (unsplittableFlow G D 1 P₁ P₂) ≤ totalCost G c f₀ :=
    Rat.le_trans hunspl_c hf_le_f0
  have hcost_final : CostBound G c x (unsplittableFlow G d₁ d₂ P₁ P₂) := by
    unfold CostBound
    have hL : totalCost G c (unsplittableFlow G d₁ d₂ P₁ P₂) =
        d₂ * totalCost G c (unsplittableFlow G D 1 P₁ P₂) := by
      unfold totalCost unsplittableFlow
      rw [← sumFin_mul_left]; congr 1; funext a
      rw [← Rat.mul_assoc, Rat.mul_comm d₂ (c a), Rat.mul_assoc, Rat.mul_add]
      congr 1
      by_cases ha1 : a ∈ P₁ <;> by_cases ha2 : a ∈ P₂ <;>
        simp only [ha1, ha2, ↓reduceIte, Rat.zero_add, Rat.add_zero, Rat.mul_zero, Rat.mul_one]
      · dsimp only [D]
        rw [Rat.div_def, Rat.mul_add d₂, Rat.mul_one,
            Rat.mul_comm d₂ (d₁ * d₂⁻¹), Rat.mul_assoc d₁ d₂⁻¹ d₂,
            Rat.inv_mul_cancel d₂ hd2_ne, Rat.mul_one, Rat.mul_add]
      · dsimp only [D]
        rw [Rat.div_def, Rat.mul_comm d₂ (d₁ * d₂⁻¹), Rat.mul_assoc d₁ d₂⁻¹ d₂,
            Rat.inv_mul_cancel d₂ hd2_ne, Rat.mul_one]
    have hR : totalCost G c x = d₂ * totalCost G c f₀ := by
      unfold totalCost
      rw [← sumFin_mul_left]; congr 1; funext a
      rw [← Rat.mul_assoc, Rat.mul_comm d₂ (c a), Rat.mul_assoc]
      congr 1
      dsimp only [f₀]
      rw [Rat.div_def, Rat.mul_comm d₂ (x a * d₂⁻¹), Rat.mul_assoc (x a),
          Rat.inv_mul_cancel d₂ hd2_ne, Rat.mul_one]
    rw [hL, hR]
    exact Rat.mul_le_mul_of_nonneg_left hcost_f0 (Rat.le_of_lt hd₂)
  exact ⟨P₁, P₂, hP1_simple, hP2_simple, hcong, hcost_final⟩

end GoemansTwoTerminal
