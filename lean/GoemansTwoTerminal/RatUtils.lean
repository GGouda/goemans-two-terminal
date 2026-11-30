import GoemansTwoTerminal.Defs

/-!
# Rational Sum and Flow Conservation Utilities

Provides linearity, monotonicity, double-sum commutation, and potential-shift
lemmas for `sumFin`, `outFlow`, `inFlow`, and `totalCost`, plus finite-list
minimum existence.
-/

namespace GoemansTwoTerminal

theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp (fun hca => (Rat.not_le.mpr h1) (Rat.le_trans h2 hca))

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp (fun hca => (Rat.not_le.mpr h2) (Rat.le_trans hca h1))

/-- Generalization of `foldl (+) init` over any list of rationals. -/
theorem foldl_add_init {α : Type} (l : List α) (f : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + f x), ih (f x), Rat.add_assoc]

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    sumFin f = f 0 + sumFin (fun i : Fin n => f i.succ) := by
  unfold sumFin
  rw [List.finRange_succ, List.foldl_cons, Rat.zero_add]
  rw [foldl_add_init]
  congr 1
  -- Show foldl over (map Fin.succ (finRange n)) equals foldl over (finRange n)
  have h : ∀ (l : List (Fin n)) (g : Fin (n + 1) → Rat) (acc : Rat),
      (l.map Fin.succ).foldl (fun a i => a + g i) acc =
      l.foldl (fun a i => a + g i.succ) acc := by
    intro l g acc
    induction l generalizing acc with
    | nil => rfl
    | cons x xs ih => simp [List.map_cons, List.foldl_cons, ih]
  exact h (List.finRange n) f 0

theorem sumFin_zero_dim (f : Fin 0 → Rat) : sumFin f = 0 := by
  unfold sumFin
  simp [List.finRange_zero]

theorem sumFin_const_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => exact sumFin_zero_dim _
  | succ n ih => rw [sumFin_succ, ih, Rat.zero_add]

theorem sumFin_add {n : Nat} (f g : Fin n → Rat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin_zero_dim, Rat.add_zero]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ f, sumFin_succ g, ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, Rat.add_comm (g 0), Rat.add_assoc]

theorem sumFin_neg {n : Nat} (f : Fin n → Rat) :
    sumFin (fun i => - f i) = - sumFin f := by
  induction n with
  | zero => simp [sumFin_zero_dim]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ f, ih (fun i => f i.succ), Rat.neg_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → Rat) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  have h : (fun i => f i - g i) = (fun i => f i + - g i) := by
    funext i; exact Rat.sub_eq_add_neg (f i) (g i)
  rw [h, sumFin_add, sumFin_neg, ← Rat.sub_eq_add_neg]

theorem sumFin_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin_zero_dim, Rat.mul_zero]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ f, ih (fun i => f i.succ), Rat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin_zero_dim, Rat.zero_mul]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ f, ih (fun i => f i.succ), Rat.add_mul]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Rat} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction n with
  | zero => rw [sumFin_zero_dim]; exact Rat.le_refl
  | succ n ih =>
    rw [sumFin_succ]
    have h0 : 0 ≤ f 0 := hf 0
    have h1 : 0 ≤ sumFin (fun i : Fin n => f i.succ) := ih (fun i => hf i.succ)
    have h2 := (@Rat.add_le_add_left _ _ (f 0)).mpr h1
    rw [Rat.add_zero] at h2
    exact Rat.le_trans h0 h2

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  rw [Rat.le_iff_sub_nonneg, ← sumFin_sub]
  apply sumFin_nonneg
  intro i
  exact (Rat.le_iff_sub_nonneg _ _).mp (h i)

theorem sumFin_ite_eq {n : Nat} (j : Fin n) (f : Fin n → Rat) :
    sumFin (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [sumFin_succ]
    cases j using Fin.cases with
    | zero =>
      simp only [↓reduceIte]
      have h0 : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) =
                (fun _ : Fin n => (0 : Rat)) := by
        funext i
        simp [Fin.succ_ne_zero]
      rw [h0, sumFin_const_zero, Rat.add_zero]
    | succ j' =>
      have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte, Rat.zero_add]
      have h1 : (fun i : Fin n => if i.succ = j'.succ then f i.succ else 0) =
                (fun i : Fin n => if i = j' then f i.succ else 0) := by
        funext i
        by_cases hij : i = j'
        · subst hij; simp
        · have : i.succ ≠ j'.succ := fun heq => hij (Fin.succ_inj.mp heq)
          simp [hij, this]
      rw [h1]
      exact ih j' (fun i => f i.succ)

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Rat) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction n with
  | zero =>
    rw [sumFin_zero_dim]
    symm
    have h : (fun j : Fin m => sumFin (fun i : Fin 0 => f i j)) = fun _ => 0 := by
      funext j; exact sumFin_zero_dim _
    rw [h, sumFin_const_zero]
  | succ n ih =>
    rw [sumFin_succ]
    rw [ih (fun i j => f i.succ j)]
    rw [← sumFin_add]
    congr 1
    funext j
    rw [sumFin_succ (fun i => f i j)]

/-- Potential-shift identity for `outFlow - inFlow`:
`∑_v (outFlow x v - inFlow x v) * π v = ∑_a x a * (π (src a) - π (dst a))`. -/
theorem sumFin_flow_potential (G : Digraph) (x : Fin G.numArcs → Rat)
    (π : Fin G.numVerts → Rat) :
    sumFin (fun v => (outFlow G x v - inFlow G x v) * π v) =
    sumFin (fun a => x a * (π (G.src a) - π (G.dst a))) := by
  have h1 : (fun v => (outFlow G x v - inFlow G x v) * π v) =
      (fun v => outFlow G x v * π v - inFlow G x v * π v) := by
    funext v
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
  rw [h1, sumFin_sub]
  have hout : sumFin (fun v => outFlow G x v * π v) = sumFin (fun a => x a * π (G.src a)) := by
    unfold outFlow
    have h2 : (fun v => sumFin (fun a => if G.src a = v then x a else 0) * π v) =
        (fun v => sumFin (fun a => (if G.src a = v then x a else 0) * π v)) := by
      funext v; exact (sumFin_mul_right _ _).symm
    rw [h2, sumFin_comm]
    congr 1; funext a
    have h3 : (fun v => (if G.src a = v then x a else 0) * π v) =
        (fun v => if v = G.src a then x a * π v else 0) := by
      funext v
      by_cases hv : v = G.src a
      · subst hv; simp
      · have hv' : G.src a ≠ v := Ne.symm hv
        simp [hv, hv', Rat.zero_mul]
    rw [h3, sumFin_ite_eq (G.src a) (fun v => x a * π v)]
  have hin : sumFin (fun v => inFlow G x v * π v) = sumFin (fun a => x a * π (G.dst a)) := by
    unfold inFlow
    have h2 : (fun v => sumFin (fun a => if G.dst a = v then x a else 0) * π v) =
        (fun v => sumFin (fun a => (if G.dst a = v then x a else 0) * π v)) := by
      funext v; exact (sumFin_mul_right _ _).symm
    rw [h2, sumFin_comm]
    congr 1; funext a
    have h3 : (fun v => (if G.dst a = v then x a else 0) * π v) =
        (fun v => if v = G.dst a then x a * π v else 0) := by
      funext v
      by_cases hv : v = G.dst a
      · subst hv; simp
      · have hv' : G.dst a ≠ v := Ne.symm hv
        simp [hv, hv', Rat.zero_mul]
    rw [h3, sumFin_ite_eq (G.dst a) (fun v => x a * π v)]
  rw [hout, hin, ← sumFin_sub]
  congr 1; funext a
  rw [Rat.sub_eq_add_neg (x a * _), Rat.sub_eq_add_neg (π _), Rat.mul_add, Rat.mul_neg]

/-- If two flows `x, y` have identical `outFlow - inFlow` at every vertex,
then shifting costs by `π` changes `totalCost` by the exact same amount for `x` and `y`. -/
theorem totalCost_potential_diff (G : Digraph) (c : Fin G.numArcs → Rat)
    (π : Fin G.numVerts → Rat) (x y : Fin G.numArcs → Rat)
    (hcons : ∀ v, outFlow G x v - inFlow G x v = outFlow G y v - inFlow G y v) :
    totalCost G (fun a => c a + π (G.src a) - π (G.dst a)) y -
      totalCost G (fun a => c a + π (G.src a) - π (G.dst a)) x =
    totalCost G c y - totalCost G c x := by
  unfold totalCost
  have hshift (z : Fin G.numArcs → Rat) :
      sumFin (fun a => (c a + π (G.src a) - π (G.dst a)) * z a) =
      sumFin (fun a => c a * z a) + sumFin (fun a => z a * (π (G.src a) - π (G.dst a))) := by
    have h : (fun a => (c a + π (G.src a) - π (G.dst a)) * z a) =
        (fun a => c a * z a + z a * (π (G.src a) - π (G.dst a))) := by
      funext a
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_mul,
          Rat.mul_comm (π (G.src a) + -π (G.dst a)) (z a), ← Rat.sub_eq_add_neg]
    rw [h, sumFin_add]
  rw [hshift y, hshift x]
  rw [← sumFin_flow_potential G y π, ← sumFin_flow_potential G x π]
  have heq : sumFin (fun v => (outFlow G y v - inFlow G y v) * π v) =
      sumFin (fun v => (outFlow G x v - inFlow G x v) * π v) := by
    congr 1; funext v; rw [hcons v]
  rw [heq]
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
  have hcancel : sumFin (fun v => (outFlow G x v - inFlow G x v) * π v) +
      (-sumFin (fun a => c a * x a) + -sumFin (fun v => (outFlow G x v - inFlow G x v) * π v)) =
      -sumFin (fun a => c a * x a) := by
    rw [Rat.add_comm (-sumFin (fun a => c a * x a)), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  rw [hcancel, ← Rat.sub_eq_add_neg]

/-- Any finite nonempty subset of a list admits an element minimizing `cost : α → Rat`. -/
theorem exists_min_on_list {α : Type} (l : List α) (P : α → Prop) (cost : α → Rat)
    (hne : ∃ x ∈ l, P x) :
    ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → cost x ≤ cost y := by
  induction l with
  | nil =>
    rcases hne with ⟨x, hx, _⟩
    simp at hx
  | cons a as ih =>
    classical
    by_cases has : ∃ x ∈ as, P x
    · rcases ih has with ⟨m, hm_in, hmP, hm_min⟩
      by_cases ha : P a
      · by_cases hle : cost a ≤ cost m
        · refine ⟨a, List.mem_cons_self, ha, ?_⟩
          intro y hy hyP
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Rat.le_refl
          · exact Rat.le_trans hle (hm_min y hy' hyP)
        · refine ⟨m, List.mem_cons_of_mem a hm_in, hmP, ?_⟩
          intro y hy hyP
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Rat.le_of_lt (Rat.not_le.mp hle)
          · exact hm_min y hy' hyP
      · refine ⟨m, List.mem_cons_of_mem a hm_in, hmP, ?_⟩
        intro y hy hyP
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hyP ha
        · exact hm_min y hy' hyP
    · rcases hne with ⟨x, hx, hxP⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨x, List.mem_cons_self, hxP, ?_⟩
        intro y hy hyP
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Rat.le_refl
        · exact absurd ⟨y, hy', hyP⟩ has
      · exact absurd ⟨x, hx', hxP⟩ has

end GoemansTwoTerminal
