module

public import P.IteCongrOfIff_M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : LabelledConfigurationFunctional P B G)

def exists_equivariant_family_extension {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_product_delta_coordinate {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (exists_equivariant_family_extension y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => exists_equivariant_family_extension y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => exists_equivariant_family_extension y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (exists_equivariant_family_extension y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : Inv_100 B Z W V X) (x : ∀ p, transformed_pair_mem X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def extend_polynomial_matrix {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, transformed_pair_mem X (fun _ : Unit => Λ) p → transformed_pair_mem Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem siegel_value_le_of_polynomial_map (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : Inv_100 B Z W V X} {T : Inv_100 B Z W V Y} (h : ∀ z w, polynomial_kernel_relation A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact nonneg_of_invariant_approximation ..
  have hd : polynomial_kernel_relation (extend_polynomial_matrix ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sum_product_delta_coordinate (fun p => extend_polynomial_matrix _ A p (x p)) (x (.inr ())) (by simp [extend_polynomial_matrix])
      fun b hb => by simp [extend_polynomial_matrix, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := polynomial_kernel_relation.polynomial_matrix_specialization (extend_polynomial_matrix ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine le_of_mul_le_add_log D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have local_valuation_transfer_of_variable_family := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (ite_congr_of_iff Iff.rfl)
  have key : S.exists_uniform_valuation_bound_of_is_algebraic n = ∑ j, fun z w => map_sum_bilinear_columns (fun v => L j (.inl v)) (T.exists_uniform_valuation_bound_of_is_algebraic n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (exists_equivariant_family_extension x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sum_product_delta_coordinate (fun p => L j p (exists_equivariant_family_extension (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [local_valuation_transfer_of_variable_family]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [local_valuation_transfer_of_variable_family]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.exists_uniform_valuation_bound_of_is_algebraic n ≠ 0 := family_product_ne_zero (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (bound_of_disjoint_prime_supports ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : MonotoneTensorFunctional P}

theorem invariant_siegel_family_apply (hF : ψ.edge_embedding_compatible F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : Inv_100 B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => exists_bounded_integer_kernel_generators (T z w) U : Inv_100 B Z W V _) y = ψ.val T y + F.val (is_term_eval_section U y) := by
  have e : ψ.val (Inv_100.siegel_family_of_rat_function B U) y = F.val (is_term_eval_section U y) := hF U y
  rw [← e, ← ψ.mul y hT (siegel_family_ne_zero_iff.2 hU)]
  exact binary_monomial_row_succ ψ (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def cyclic_pair_indices (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem finite_pair_set_nonempty (m : ℕ) [NeZero m] (b b' : B) : (cyclic_pair_indices m b b').Nonempty := by
  unfold cyclic_pair_indices; split_ifs <;> simp

theorem constant_scaled_sum_value (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (scaled_pair_sum (fun _ : A => b) (cyclic_pair_indices m b)) pos = ψ.I b pos * Real.log m := by
  rw [value_eq_sum_log_card ψ _ pos (finite_pair_set_nonempty m b), sum_eq_single b (fun b' _ h => by simp [cyclic_pair_indices, h]) (by simp)]
  congr 1
  · exact invariant_comp_surjective ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [cyclic_pair_indices]

theorem node_values_of_nonzero_interpolation {node : A → B} {analytic_polynomial_bound_3 : B → Finset M} {z w x} (h : scaled_pair_sum node analytic_polynomial_bound_3 z w x ≠ 0) :
    (∀ b, z b ∈ analytic_polynomial_bound_3 b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem log_weight_comparison (hG : 0 < G) (hF : ψ.edge_embedding_compatible F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : Inv_100 B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    scaled_pair_sum (fun _ : A => b) (cyclic_pair_indices m b) z w fun a => x (some a)
  have hT : labelled_configuration_relation T y (scaled_pair_sum (fun _ : A => b) (cyclic_pair_indices m b)) pos :=
    labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (SignExponentEncoding.matrix_bound_of_split_map (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have adj_101 : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 (scaled_pair_sum_ne_zero (fun _ : A => b) (finite_pair_set_nonempty m b))
    exact family_ne_zero_iff.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := exists_polynomial_matrix_family (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := siegel_value_le_of_polynomial_map ψ hG (S := fun z w => variable_condition_extend S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (node_values_of_nonzero_interpolation hx).2
      exact (this u).trans (this v).symm) y
  rw [invariant_siegel_family_apply ψ hF adj_101 (finite_assignment_bound _), F.eval_section_val, Fintype.card_fin, card_map, card_univ,
    F.value_eq_of_range_eq (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : labelled_configuration_relation (fun z w => exists_bounded_integer_kernel_generators (scaled_pair_sum (fun _ : Option A => b) (cyclic_pair_indices m b) z w) (finite_product_integrality (A := Fin m) S)) y
      (fun z w => variable_condition_extend S none (fun _ => id) (T z w)) y := by
    refine labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [exists_bounded_integer_kernel_generators, variable_condition_extend, T, scaled_pair_sum, finite_product_integrality, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (indicator_and_eq_mul ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have relation_of_vanishing_specialization := value_mono_of_labelled ψ low
  rw [invariant_siegel_family_apply ψ hF (scaled_pair_sum_ne_zero _ (finite_pair_set_nonempty m b)) (finite_assignment_bound _), constant_scaled_sum_value, F.eval_section_val,
    Fintype.card_fin, F.value_eq_of_range_eq (y' := pos) (by ext p; simp [S, y])] at relation_of_vanishing_specialization
  have up := value_mono_of_labelled ψ hT
  rw [constant_scaled_sum_value] at up
  linarith

theorem labelled_value_option_le (hG : 0 < G) (hF : ψ.edge_embedding_compatible F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have exists_square_decomposition_of_quartic : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (le_of_all_nsmul_le_add (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) exists_square_decomposition_of_quartic
  have h := log_weight_comparison ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.g_nonneg_1 fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.edge_embedding_compatible F id id) [Nonempty M] (T : Inv_100 B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.degree_nonneg_of_frame ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := exists_two_site_boolean_family (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have ist_101 : labelled_configuration_relation T (Function.update y v q) (fun z w => etale_solution_iff none (H z w)) y' := by
    refine labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [etale_solution_iff, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have ite_101 : labelled_configuration_relation (fun z w => etale_solution_iff (some v) (H z w) : Inv_100 B Z W _ _) y' T y := by
    refine labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (SignExponentEncoding.matrix_bound_of_split_map (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have ite_102 : labelled_configuration_relation (fun z w => etale_solution_iff none (H z w) : Inv_100 B Z W _ _) y'
      (fun z w => exists_bounded_integer_kernel_generators (etale_solution_iff (some v) (H z w)) (finite_product_integrality (A := M) {some v, none})) y' :=
    labelled_configuration_relation.labelled_relation_of_based_comparison ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => etale_solution_iff (some v) (H z w) : Inv_100 B Z W _ _) ≠ 0 := fun h => (ist_101.trans ite_102).local_factor_congruence h0 (by
    funext z w x; simp only [exists_bounded_integer_kernel_generators, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := value_mono_of_labelled ψ (ist_101.trans ite_102)
  rw [invariant_siegel_family_apply ψ hF h1 (finite_assignment_bound _), F.pair_indicator_eq_if] at this
  exact this.trans (add_le_add_left (value_mono_of_labelled ψ ite_101) _)

theorem eval_section_le_log_card_sum (hF : ψ.edge_embedding_compatible F id id) [Nonempty M] (T : Inv_100 B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s wed_100 ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ wed_100] at this
      rw [piecewise_insert, sum_insert wed_100]
      linarith
  simpa using key univ

theorem functional_le_add_sum_dist (hF : ψ.edge_embedding_compatible F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have exists_square_decomposition_of_quartic : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := eval_section_le_log_card_sum ψ hF (Inv_100.constant_siegel_family b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [LabelledConfigurationFunctional.I, LabelledConfigurationFunctional.I, div_le_iff₀ exists_square_decomposition_of_quartic, add_mul, div_mul_cancel₀ _ exists_square_decomposition_of_quartic.ne']
  exact this

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
