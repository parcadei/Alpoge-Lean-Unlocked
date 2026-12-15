module

public import P.LogBoundByMinorCard_M38355

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : FiniteFamilyData B}

def transformed_parameter_weight (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → transformed_pair_mem X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => algebraic_independent_of_adjoin_eq_top (x = h.1 v)
  | .inr q, h, x => algebraic_independent_of_adjoin_eq_top (q.isLeft → x.2 = h.2.2 (faithful_killing_representation D q)) * algebraic_independent_of_adjoin_eq_top (hz q → x.1 = h.2.1 (faithful_killing_representation D q))

def nonempty_limit_model_reindex (T₀ : Inv_100 B Z₀ W₀ V X₀) (hz : Q D → Prop) :
    (∀ p, transformed_pair_mem X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  power_series_lift_of_generators (fun h => T₀ h.2.1 h.2.2 h.1) (transformed_parameter_weight hz)

variable (T₀ : Inv_100 B Z₀ W₀ V X₀)

theorem siegel_node_weight_apply (x : ∀ p, transformed_pair_mem X₀ (fun _ : Q D => Z₀ × W₀) p) : nonempty_limit_model_reindex T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, algebraic_independent_of_adjoin_eq_top (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [nonempty_limit_model_reindex, power_series_lift_of_generators, Fintype.sum_prod_type, Fintype.prod_sum_type, transformed_parameter_weight, faithful_killing_representation, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, indicator_true, mul_one, prod_const_one, Prod.ext_iff, forall_and, indicator_and_1]
  simp only [prod_mul_distrib, prod_indicator_eq_indicator_forall]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp only [eq_self_iff_true, implies_true, indicator_true, one_mul]
    exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by ring
  · exact fun ξ hξ => by simp [indicator_eq_zero_of_not (mt funext hξ.symm)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem siegel_node_weight_eq_ite (x : ∀ p, transformed_pair_mem X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.siegel_node_weight D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, algebraic_independent_of_adjoin_eq_top (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => ?_
  split_ifs with h
  · rw [indicator_eq_one_of_true h, one_mul]
  · rw [indicator_eq_zero_of_not h, zero_mul]

def eventually_transfer_to_alg_closed_fields {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, transformed_pair_mem Y (fun _ => M) p') → transformed_pair_mem Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.kronecker_mul_vec_apply_1 D.kronecker_mul_vec_apply_1) q))

theorem based_comparison_push :
    BasedComparisonFamily (push (Sum.map id Sum.inl) (T₀.siegel_node_weight D.node)) (nonempty_limit_model_reindex (D := D) T₀ fun _ => True) := by
  have key (z : Z₀) : ∑ ι : Z₀, algebraic_independent_of_adjoin_eq_top (ι = z) = 1 := by simpa using sum_delta_mul z fun _ => (1 : ℚ)
  refine (BasedComparisonFamily.sub' (T := nonempty_limit_model_reindex T₀ fun q => q.isLeft) eventually_transfer_to_alg_closed_fields fun z => ?_).trans ?_
  · rw [siegel_node_weight_apply, Ari_102.push, siegel_node_weight_eq_ite] <;> rfl
  unfold nonempty_limit_model_reindex
  refine based_comparison_reindex (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.loc_of_precomp id fun _ _ _ => by simp [transformed_parameter_weight]
  all_goals
    refine Loc.pol_100 (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, (y : Z₀ × W₀).2)) fun _ _ _ => ?_
  all_goals simp [transformed_parameter_weight, key]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem siegel_node_weight_ne_zero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.siegel_node_weight D.node ≠ 0 := by
  obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, T₀ z w ξ ≠ 0 := by simpa [funext_iff] using h0
  have key (z' : B → Z₀) (w' : B → W₀) : algebraic_independent_of_adjoin_eq_top (∀ a, (z (D.node a), w (D.node a)) =
      (z' (D.node a), w' (D.node a))) = algebraic_independent_of_adjoin_eq_top (w = w' ∧ z = z') :=
    indicator_congr ⟨fun hh => ⟨funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).2),
      funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
  intro hc
  have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
  simp only [siegel_node_weight_eq_ite, key, indicator_and_1, mul_assoc, sum_indicator_mul, Pi.zero_apply] at e
  exact h e

variable (t : FiniteIndexData_1 D Z W) (T : Inv_100 B Z W V X)

def exists_rational_matrix_polynomials : ∀ p, (∀ v, X v) × complex_function_condition_2 t → transformed_pair_mem X (fun _ : Q D => NatBoundIndex t × LatticeSpanningWitness t) p → ℚ
  | .inl v, h, x => algebraic_independent_of_adjoin_eq_top (x = h.1 v)
  | .inr q, h, x => slice_intersection_dimension_bound t (finite_constraint_condition univ q) q (bound_index t q h.2) x.1 x.2

def arithmeticAction_1 : (∀ p, transformed_pair_mem X (fun _ : Q D => NatBoundIndex t × LatticeSpanningWitness t) p) → ℚ :=
  power_series_lift_of_generators (fun h => family_tensor t T h.2.1 h.1) (exists_rational_matrix_polynomials t)

def transform_pair_to_constant : ∀ p, transformed_pair_mem X t.summand_index_type p → transformed_pair_mem X (fun _ : Q D => NatBoundIndex t × LatticeSpanningWitness t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (LatticeSpanningWitness t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem partial_map_indicator_eq (a : D.A) (l l' : t.ArithmeticCompatibility) (m : t.auxiliary_matrix_minor) (o : LatticeSpanningWitness t) :
    slice_intersection_dimension_bound t (finite_constraint_condition univ (.inl a)) (.inl a) (l, m) (l', m) o = algebraic_independent_of_adjoin_eq_top (D.partial_map a = none → l' = l) := by
  cases h : D.partial_map a <;> simp [slice_intersection_dimension_bound, finite_constraint_condition, optional_coordinate_1, h, post]

theorem partial_assignment_value_single (x : ∀ p, transformed_pair_mem X t.summand_index_type p) :
    t.partial_assignment_value T x = arithmeticAction_1 t T fun p => transform_pair_to_constant t p (x p) := by
  unfold FiniteIndexData_1.partial_assignment_value
  simp only [arithmeticAction_1, power_series_lift_of_generators, Fintype.sum_prod_type, Fintype.prod_sum_type, exists_rational_matrix_polynomials, transform_pair_to_constant, bound_index,
    partial_map_indicator_eq, finite_constraint_iff_index_mem, not_constraint_right, mem_univ, slice_bound_eq_post, slice_eq_indicator_of_not, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [prod_indicator_eq_indicator_forall]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, indicator_true, one_mul, mul_one, family_tensor]
      split_ifs with hc
      · rw [indicator_eq_one_of_true hc]; ring
      · rw [indicator_eq_zero_of_not hc]; ring
    · exact fun m hm => by simp [indicator_eq_zero_of_not (mt funext hm.symm)]
  · exact fun ξ hξ => by simp [indicator_eq_zero_of_not (mt funext hξ.symm)]

theorem based_comparison_partial_assignment : BasedComparisonFamily (t.partial_assignment_value T) (arithmeticAction_1 t T) := BasedComparisonFamily.sub' (transform_pair_to_constant t) (partial_assignment_value_single t T)

end Ari_102.FiniteConfigurations.FiniteSelections
