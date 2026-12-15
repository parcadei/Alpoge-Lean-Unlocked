module

public import P.IteCongrOfIff_M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : LabelledConfigurationFunctional P B G)

def exists_equivariant_family_extension {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_product_delta_coordinate {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (exists_equivariant_family_extension y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ u) (h0 _ hu), mul_zero,
      zero_mul]
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = exists_equivariant_family_extension y c from
        funext fun p => by rcases p with v | ⟨⟩ <;> rfl]
    simp [exists_equivariant_family_extension, h1]

def flat (T : Inv_100 B Z W V X) (x : ∀ p, transformed_pair_mem X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def extend_polynomial_matrix {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, transformed_pair_mem X (fun _ : Unit => Λ) p → transformed_pair_mem Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem siegel_value_le_of_polynomial_map (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : Inv_100 B Z W V X} {T : Inv_100 B Z W V Y}
    (h : ∀ z w, polynomial_kernel_relation A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd : polynomial_kernel_relation (extend_polynomial_matrix ((B → Z) × (B → W)) A) e (flat S) (flat T) := by
    intro x i hi
    rw [sum_product_delta_coordinate (fun p => extend_polynomial_matrix _ A p (x p)) (x (.inr ())) (by simp [extend_polynomial_matrix])
      (fun b hb => by simp [extend_polynomial_matrix, hb]) fun y => Polynomial.C (flat T y)]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := polynomial_kernel_relation.polynomial_matrix_specialization (extend_polynomial_matrix ((B → Z) × (B → W)) A) e (.inl v₀)
  refine le_of_mul_le_add_log D hG.le fun n => ?_
  obtain ⟨L, coefficient_norm_4, hL2⟩ := hD n
  have hL := fun j => coefficient_norm_4 j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp only [extend_polynomial_matrix]; congr
  let R : Fin (D * n + 1) → Inv_100 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
    fun j z w => map_sum_bilinear_columns (fun v => L j (.inl v)) (T.exists_uniform_valuation_bound_of_is_algebraic n z w)
  have hR : S.exists_uniform_valuation_bound_of_is_algebraic n = ∑ j, R j := by
    funext z w x
    simp only [Finset.sum_apply]
    refine (congrFun (hL2 _ _ hd) (exists_equivariant_family_extension x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      sum_product_delta_coordinate (E := fun p => Fin n → transformed_pair_mem Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · show L j (.inr ()) _ _ = 1
      rw [hL j]; simp [exists_equivariant_family_extension]
    · intro b hb
      show L j (.inr ()) _ _ = 0
      rw [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [← FiniteEnumeration_16.pow ψ S y n, ← FiniteEnumeration_16.pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (nonneg_of_invariant_approximation ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      bound_of_disjoint_prime_supports ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : MonotoneTensorFunctional P}

theorem invariant_siegel_family_apply (hF : ψ.edge_embedding_compatible F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : Inv_100 B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => exists_bounded_integer_kernel_generators (T z w) U : Inv_100 B Z W V _) y = ψ.val T y + F.val (is_term_eval_section U y) := by
  refine (binary_monomial_row_succ ψ (T := T.exists_bounded_integer_kernel_generators (Inv_100.siegel_family_of_rat_function B U)) (y := y) ?_ ?_).trans ?_
  · exact labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit Z).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (siegel_family_ne_zero_iff.2 hU)]
    exact congrArg _ (hF U y)

def cyclic_pair_indices (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem finite_pair_set_nonempty (m : ℕ) [NeZero m] (b b' : B) : (cyclic_pair_indices m b b').Nonempty := by
  unfold cyclic_pair_indices
  split_ifs <;> simp

theorem constant_scaled_sum_value (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (scaled_pair_sum (fun _ : A => b) (cyclic_pair_indices m b)) pos = ψ.I b pos * Real.log m := by
  rw [value_eq_sum_log_card ψ _ pos (finite_pair_set_nonempty m b),
    Fintype.sum_eq_single b fun b' hb => by simp [cyclic_pair_indices, hb],
    show cyclic_pair_indices m b b = univ from if_pos rfl, card_univ, Fintype.card_fin]
  congr 1
  exact invariant_comp_surjective ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩

theorem log_weight_comparison (hG : 0 < G) (hF : ψ.edge_embedding_compatible F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo : Option A → P := fun o => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by simp [S]
  let T' : Inv_100 B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => scaled_pair_sum (fun _ : A => b) (cyclic_pair_indices m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 (scaled_pair_sum_ne_zero (fun _ : A => b) (finite_pair_set_nonempty m b))
    exact family_ne_zero_iff.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := exists_polynomial_matrix_family m S (by simp [S]) none hq fun _ => id
  have h1 := siegel_value_le_of_polynomial_map ψ hG (S := fun z w => variable_condition_extend S none (fun _ => id) (T' z w))
    (fun z w => hrel (T' z w) fun x hx u hu v wed_100 => by
      simp only [T', scaled_pair_sum] at hx
      split_ifs at hx with hl
      · obtain _ | a := u; · exact absurd hu hq
        obtain _ | a' := v; · exact absurd wed_100 hq
        exact (hl.2 a).trans (hl.2 a').symm
      · exact absurd rfl hx) yo
  have h2 := value_mono_of_labelled ψ (y' := yo) (y := yo) (S := fun z w =>
      exists_bounded_integer_kernel_generators (scaled_pair_sum (fun _ : Option A => b) (cyclic_pair_indices m b) z w) (finite_product_integrality (A := Fin m) S))
    (labelled_configuration_relation.square_corner_bounds_reindex (T := fun z w => variable_condition_extend S none (fun _ => id) (T' z w)) (.refl _) id
    (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => (a.1, if o = none then a.1 else a.2))
    fun z w indexed_univariate_polynomial => by
      have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      simp only [exists_bounded_integer_kernel_generators, variable_condition_extend, T', scaled_pair_sum, finite_product_integrality, hS, Option.forall, id, Equiv.refl_apply, ← ite_and,
        reduceCtorEq, ↓reduceIte]
      refine (indicator_and_eq_mul ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 a₀).symm.trans (h4 a₀), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := value_mono_of_labelled ψ (y' := yo) (y := pos)
    (labelled_configuration_relation.square_corner_bounds_reindex (S := T') (T := scaled_pair_sum (fun _ : A => b) (cyclic_pair_indices m b)) (.refl _) id
    (SignExponentEncoding.matrix_bound_of_split_map (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [invariant_siegel_family_apply ψ hF hT' (finite_assignment_bound _), F.eval_section_val, Fintype.card_fin,
    show S.card = Fintype.card A by simp [S],
    F.value_eq_of_range_eq (y' := yo) (by ext; simp [S, yo, Option.exists])] at h1
  rw [invariant_siegel_family_apply ψ hF (scaled_pair_sum_ne_zero _ (finite_pair_set_nonempty m b)) (finite_assignment_bound _),
    constant_scaled_sum_value, F.eval_section_val,
    Fintype.card_fin, F.value_eq_of_range_eq (y' := pos) (by ext; simp [S, yo])] at h2
  rw [constant_scaled_sum_value] at h3
  linarith

theorem labelled_value_option_le (hG : 0 < G) (hF : ψ.edge_embedding_compatible F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (le_of_all_nsmul_le_add (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := log_weight_comparison ψ hG hF b pos q (2 ^ n)
  have hl : Real.log ((2 * Fintype.card A * 2 ^ n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.g_nonneg_1 (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.edge_embedding_compatible F id id) [Nonempty M] (T : Inv_100 B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [ψ.zero, zero_add]
    exact mul_nonneg (F.degree_nonneg_of_frame _ _) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let yo : Option V → P := fun o => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨differential_growth_estimate, -, hBt⟩ := exists_two_site_boolean_family (X := fun _ : Option V => M) (some v) none (by simp) a₀
  have ist_101 := value_mono_of_labelled ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => etale_solution_iff none (H z w)) (labelled_configuration_relation.square_corner_bounds_reindex (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then a₀ else x u, a₀)) (fun o x x' h => by
      obtain _ | u := o
      · simp [h v (Function.update_self v q y)]
      by_cases hu : u = v
      · simp [hu]
      · simp [hu, h u (Function.update_of_ne hu q y)]) fun z w x =>
    congrArg (T z w) (funext fun u => by by_cases hu : u = v <;> simp [hu]))
  have ite_101 := value_mono_of_labelled ψ (labelled_configuration_relation.labelled_relation_of_based_comparison (y := yo) (S := fun z w => etale_solution_iff none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  have ite_102 := value_mono_of_labelled ψ (S := fun z w => etale_solution_iff (some v) (H z w)) (labelled_configuration_relation.square_corner_bounds_reindex (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      by_cases hu : u = v
      · subst hu; simp [h (some u) rfl]
      · simp [hu, h (some u) rfl]) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)
  have hS : (fun z w => etale_solution_iff (some v) (H z w) : Inv_100 B Z W (Option V) _) ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 hT
    exact family_ne_zero_iff.2
      ⟨z, w, fun o => o.elim (a₀, a₀) fun u => (x u, x u), by simpa [H, etale_solution_iff] using hx⟩
  rw [invariant_siegel_family_apply ψ hF hS (finite_assignment_bound _), F.pair_indicator_eq_if] at ite_101
  exact ist_101.trans (ite_101.trans (add_le_add ite_102 le_rfl))

theorem eval_section_le_log_card_sum (hF : ψ.edge_embedding_compatible F id id) [Nonempty M] (T : Inv_100 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert ha]
      have := move ψ hF T (s.piecewise y' y) a (y' a)
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha] at this
      linarith
  simpa using key univ

theorem functional_le_add_sum_dist (hF : ψ.edge_embedding_compatible F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold LabelledConfigurationFunctional.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using eval_section_le_log_card_sum ψ hF (Inv_100.constant_siegel_family b A) pos pos'

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
