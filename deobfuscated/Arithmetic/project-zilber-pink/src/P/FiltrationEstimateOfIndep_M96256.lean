module

public import P.ArithmeticAction_M01068
public import P.FiltrationPairAgreement_M12743

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : FiniteFamilyData B} (t : FiniteIndexData_1 D Z W) (T : Inv_100 B Z W V X) (T₀ : Inv_100 B Z₀ W₀ V X₀)

def relation_height_data : (∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => characteristic_locus Z₀ W₀ t) p) → ℚ :=
  power_series_lift_of_generators (wt t T T₀ fun _ => univ) (local_configuration_factor t (fun _ => True) (finite_constraint_condition univ) fun q z => z (faithful_killing_representation D q))

def filtration_estimate_of_indep : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × complex_function_condition_2 t) × (Z₀ → complex_function_condition_2 t) ≃
    FinitelyIndexedTypes Z₀ W₀ X X₀ t × complex_function_condition_2 t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem based_comparison_of_pointwise_family :
    BasedComparisonFamily (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (nonempty_limit_model_reindex T₀ fun _ => True) (arithmeticAction_1 t T))
            (family_comparison_of_pointwise (X := fun (_ : Z₀) _ => NatBoundIndex t × LatticeSpanningWitness t) fun _ => eval2_pderiv_sum_smul_map t V ∅))
      (exists_bounded_integer_kernel_generators (eval2_pderiv_sum_smul_map t V ∅) (relation_height_data t T T₀)) := by
  unfold nonempty_limit_model_reindex arithmeticAction_1 eval2_pderiv_sum_smul_map relation_height_data
  rw [power_series_lift_product (fun (_ : Z₀) => lattice_test_pairing t V ∅)]
  simp only [product_block_expansion]
  refine based_comparison_reindex ((filtration_estimate_of_indep t).trans (configuration_decomposition t
    fun (g : (∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, filtration_estimate_of_indep, configuration_decomposition, transform_function_pair]
  rintro (v | q)
  · refine Loc.loc_of_precomp (fun y => (Classical.arbitrary _, y.1.2, y.1.1)) fun h _ y => ?_
    simp [transformed_parameter_weight, exists_rational_matrix_polynomials, lattice_test_pairing, local_configuration_factor, filtration_estimate_of_indep, configuration_decomposition, indicator_and_1, mul_comm]
  refine Loc.loc_of_precomp (fun y => (y.2 y.1.1.1, y.1.1,
    Function.update (fun ι => (y.2 ι).1) y.1.1.1 y.1.2.1, y.1.2.2)) fun h _ y => ?_
  obtain ⟨⟨⟨x₀, z, w⟩, definable_exists_coordinates, en⟩, σ⟩ := h
  obtain ⟨⟨⟨ι, w'⟩, k, o⟩, κ⟩ := y
  simp only [transformed_parameter_weight, exists_rational_matrix_polynomials, lattice_test_pairing, local_configuration_factor, gen, Sum.elim_inr, Equiv.trans_apply, filtration_estimate_of_indep, configuration_decomposition,
    Equiv.coe_fn_mk, slice_eq_indicator_of_not t (not_finite_constraint_empty q), transform_function_pair_fst, Option.elim_some]
  rw [bound_index_update t (fun b => some (z b)) (en, σ) q rfl]
  by_cases hι : ι = z (faithful_killing_representation D q)
  · subst hι
    rw [relation_generator_set, indicator_update_eq_off_coord, prod_indicator_eq_indicator_forall, Function.update_self, Function.update_self]
    have : algebraic_independent_of_adjoin_eq_top (∀ i, (κ i).1 = bound_index t q (σ i)) = algebraic_independent_of_adjoin_eq_top (_ ∧ _) :=
      indicator_congr ⟨fun h => ⟨h (z (faithful_killing_representation D q)), fun i (_ : i ≠ _) => h i⟩, fun h i => by
        by_cases hi : i = z (faithful_killing_representation D q); exacts [hi ▸ h.1, h.2 i hi]⟩
    rw [this, indicator_and_1]
    ring
  · simp [hι]

def characteristic_locus_fiber {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, transformed_pair_mem Y (fun _ : Q D => characteristic_locus Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem relation_height_eq_lift (z₀ : B → Z₀) : relation_height_data t T T₀ = power_series_lift_of_generators (wt t T T₀ fun _ => univ) fun p h x =>
    local_configuration_factor t (PolynomialTraceRealization univ) (finite_constraint_condition univ) (fun q z => z (faithful_killing_representation D q)) p h x *
      algebraic_independent_of_adjoin_eq_top (∀ b, p ∈ sum_filtered_indices V (fun q => faithful_killing_representation D q = b) → characteristic_locus_fiber t (z₀ b) p x = h.1.2.1 b) := by
  unfold relation_height_data
  congr 1
  funext p h x
  rcases p with v | q
  · simp [local_configuration_factor]
  · by_cases hq : x.1.1 = h.1.2.1 (faithful_killing_representation D q) <;> simp [local_configuration_factor, gen, characteristic_locus_fiber, hq]

omit [Fintype B] [DecidableEq B] in
theorem trace_realization_inl {a : D.A} (ha : D.ValuativeInterpolationHypotheses a) : PolynomialTraceRealization univ (.inl a : Q D) := by
  rcases ha with h | h
  exacts [.inl ⟨_, mem_univ _, (Option.ne_none_iff_exists'.1 h).choose_spec⟩, .inr ⟨rfl, h⟩]

variable {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀) (F : Flat) (y : V → double_block_equiv)
include hD

omit [Fintype B] [DecidableEq V] in
theorem filtered_trace_fiber_nonempty (b : B) : (sum_filtered_indices V fun q : Q D => PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b).Nonempty := by
  obtain ⟨a, rfl, ha⟩ := (hD.rational_functional_value b).1
  exact ⟨.inr (.inl a), inr_mem_iff.2 ⟨trace_realization_inl ha, rfl⟩⟩

theorem trace_realization_fiber_bound (b : B) :
    witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | faithful_killing_representation D q = b}) - witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b}) ≤ ε := by
  have h2 : witt_lift_binary_variable_weight (D.pos '' {a | D.node a = b ∧ D.ValuativeInterpolationHypotheses a}) ≤
      witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b}) :=
    bounded_set_bound_mono (by rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩; exact ⟨.inl a, ⟨trace_realization_inl ha, rfl⟩, rfl⟩)
      (bounded_trace_adjoint_image _)
  linarith [(hD.rational_functional_value b).2, witt_lift_image_le hD (r := (faithful_killing_representation D · = b)) fun _ => id]

theorem configuration_weight_ne_zero_and_bound (z₀ : B → Z₀) (h0 : relation_height_data t T T₀ ≠ 0) : configuration_weight t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (is_term_eval_section (relation_height_data t T T₀) (D.extend_block_coordinates y)) ≤
      F.val (is_term_eval_section (configuration_weight t T T₀ (fun _ => univ) univ) (D.extend_block_coordinates y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hS := filtered_trace_fiber_nonempty (V := V) hD
  have analytic_condition_12 : ∀ b, sum_filtered_indices V (fun q : Q D => PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b) ⊆ sum_filtered_indices V fun q => faithful_killing_representation D q = b :=
    fun b => sum_filtered_indices_mono fun _ h => h.2
  have hf : ∀ b, ∀ u ∈ sum_filtered_indices V (fun q : Q D => PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b), ∀ (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) x,
      local_configuration_factor t (PolynomialTraceRealization univ) (finite_constraint_condition univ) (fun q z => z (faithful_killing_representation D q)) u h x ≠ 0 →
        characteristic_locus_fiber t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_filtered_indices v)
    obtain ⟨hq, rfl⟩ := inr_mem_iff.1 hu
    exact residual_independence_nonzero_consequence (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  rw [relation_height_eq_lift t T T₀ z₀] at h0 ⊢
  have key := weighted_flat_label_bound F (D.extend_block_coordinates y) (wt t T T₀ fun _ => univ) (fun b => characteristic_locus_fiber t (z₀ b))
    (fun b (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) => h.1.2.1 b) hS analytic_condition_12 hf
  refine ⟨support_label_compatibility hS analytic_condition_12 hf h0, key.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))⟩
  simp only [witness_indices_eq_image]
  simpa using sum_le_card_nsmul univ _ ε fun b _ => trace_realization_fiber_bound hD b

theorem configuration_weight_univ_1 (h0 : T₀ ≠ 0) (hact : t.partial_assignment_value T ≠ 0) : configuration_weight t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (is_term_eval_section (T₀.siegel_node_weight D.node) (Sum.elim y D.pos)) + F.val (is_term_eval_section (t.partial_assignment_value T) (D.extend_block_coordinates y)) ≤
      F.val (is_term_eval_section (configuration_weight t T T₀ (fun _ => univ) univ) (D.extend_block_coordinates y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) +
          (1 - Fintype.card Z₀) * ∑ b, t.prime_measure_scale_estimate b := by
  obtain ⟨z₀, -⟩ := Function.ne_iff.1 h0
  have hc := (based_comparison_push (D := D) T₀).local_factor_congruence (push_ne_zero (siegel_node_weight_ne_zero T₀ hD.exists_theta_mem_mul_with_smul_identity h0) _)
  have ha := (based_comparison_partial_assignment t T).local_factor_congruence hact
  have he := coordinate_factor_empty_ne_zero (V := V) t
  have hR := (based_comparison_of_pointwise_family t T T₀).local_factor_congruence (siegel_product_ne_zero (siegel_product_ne_zero hc ha) (product_form_ne_zero fun _ => he))
  have hf : relation_height_data t T T₀ ≠ 0 := fun h => hR (by funext x; simp [exists_bounded_integer_kernel_generators, h])
  obtain ⟨hn, wed_100⟩ := configuration_weight_ne_zero_and_bound t T T₀ hD F y z₀ hf
  have h1 := F.exists_residue_specialization (based_comparison_of_pointwise_family t T T₀) (D.extend_block_coordinates y)
  rw [F.mul _ _ _ (siegel_product_ne_zero hc ha) (product_form_ne_zero fun _ => he), F.mul _ _ _ hc ha,
    F.family_comparison_of_pointwise _ (fun _ => he),
    F.mul _ _ _ he hf, le_antisymm (valuation_empty_factor_le_sum t hD F y) (eval_section_le_extend_coordinates t F y)] at h1
  have h2 := F.exists_residue_specialization (based_comparison_push (D := D) T₀) (D.extend_block_coordinates y)
  rw [F.push', show D.extend_block_coordinates y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by
    funext p; rcases p with v | a <;> rfl] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  exact ⟨hn, by linarith [F.exists_residue_specialization (based_comparison_partial_assignment t T) (D.extend_block_coordinates y)]⟩

end Ari_102.FiniteConfigurations.FiniteSelections
