module

public import P.ArithmeticAction_M01068
public import P.FiltrationPairAgreement_M12743

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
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
    BasedComparisonFamily (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (nonempty_limit_model_reindex T₀ fun _ => True) (arithmeticAction_1 t T)) (family_comparison_of_pointwise (X := fun (_ : Z₀) _ => NatBoundIndex t × LatticeSpanningWitness t) fun _ => eval2_pderiv_sum_smul_map t V ∅))
      (exists_bounded_integer_kernel_generators (eval2_pderiv_sum_smul_map t V ∅) (relation_height_data t T T₀)) := by
  simp only [nonempty_limit_model_reindex, arithmeticAction_1, eval2_pderiv_sum_smul_map, relation_height_data, power_series_lift_product, product_block_expansion]
  refine based_comparison_reindex ((filtration_estimate_of_indep t).trans (configuration_decomposition t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, configuration_decomposition, transform_function_pair, filtration_estimate_of_indep]
  rintro (v | q)
  · refine Loc.loc_of_precomp (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [transformed_parameter_weight, exists_rational_matrix_polynomials, lattice_test_pairing, local_configuration_factor, configuration_decomposition, filtration_estimate_of_indep, indicator_and_1, mul_comm]
  refine Loc.loc_of_precomp (fun x : ((Z₀ × W₀) × NatBoundIndex t × LatticeSpanningWitness t) × (Z₀ → NatBoundIndex t × LatticeSpanningWitness t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [transformed_parameter_weight, exists_rational_matrix_polynomials, lattice_test_pairing, local_configuration_factor, gen, relation_generator_set, Sum.elim_inr, Equiv.trans_apply, configuration_decomposition, filtration_estimate_of_indep,
    Equiv.coe_fn_mk, transform_function_pair_fst, Option.elim_some, slice_eq_indicator_of_not t (not_finite_constraint_empty q), prod_indicator_eq_indicator_forall, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (faithful_killing_representation D q)
  · have hk := bound_index_update t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have szp_100 : algebraic_independent_of_adjoin_eq_top (∀ ι, (x.2 ι).1 = bound_index t q (h.2 ι)) =
        algebraic_independent_of_adjoin_eq_top ((x.2 x.1.1.1).1 = bound_index t q (h.2 x.1.1.1)) *
          algebraic_independent_of_adjoin_eq_top (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = bound_index t q (h.2 ι)) := by
      rw [← indicator_and_1]
      refine indicator_congr ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, szp_100]
    rw [indicator_update_eq_off_coord t (fun ι => (x.2 ι).1) fun ι => bound_index t q (h.2 ι)]
    ring
  · simp [indicator_eq_zero_of_not e]

def characteristic_locus_fiber {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, transformed_pair_mem Y (fun _ : Q D => characteristic_locus Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem relation_height_eq_lift (z₀ : B → Z₀) : relation_height_data t T T₀ = power_series_lift_of_generators (wt t T T₀ fun _ => univ) fun p h x =>
    local_configuration_factor t (PolynomialTraceRealization univ) (finite_constraint_condition univ) (fun q z => z (faithful_killing_representation D q)) p h x *
      algebraic_independent_of_adjoin_eq_top (∀ b, p ∈ sum_filtered_indices V (fun q => faithful_killing_representation D q = b) → characteristic_locus_fiber t (z₀ b) p x = h.1.2.1 b) := by
  rw [relation_height_data]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [local_configuration_factor]
  · by_cases e : x.1.1 = h.1.2.1 (faithful_killing_representation D q) <;> simp [local_configuration_factor, gen, characteristic_locus_fiber, e]

omit [Fintype B] [DecidableEq B] in
theorem trace_realization_inl {a : D.A} (ha : D.ValuativeInterpolationHypotheses a) : PolynomialTraceRealization univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀) (F : Flat) (y : V → double_block_equiv)
include hD

omit [Fintype B] [DecidableEq V] in
theorem filtered_trace_fiber_nonempty (b : B) : (sum_filtered_indices V fun q : Q D => PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.rational_functional_value b).1
  ⟨.inr (.inl a), inr_mem_iff.2 ⟨trace_realization_inl h, ha⟩⟩

theorem trace_realization_fiber_bound (b : B) : witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | faithful_killing_representation D q = b}) - witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b}) ≤ ε := by
  have h : witt_lift_binary_variable_weight (D.pos '' {a | D.node a = b ∧ D.ValuativeInterpolationHypotheses a}) ≤ witt_lift_binary_variable_weight (trace_adjoint_mul_nonneg_and_eq_zero D '' {q | PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b}) := by
    refine bounded_set_bound_mono ?_ (bounded_trace_adjoint_image _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨trace_realization_inl ha.2, ha.1⟩, rfl⟩
  linarith [(hD.rational_functional_value b).2, witt_lift_image_le (r := fun q => faithful_killing_representation D q = b) hD fun _ h => h]

theorem configuration_weight_ne_zero_and_bound (z₀ : B → Z₀) (h0 : relation_height_data t T T₀ ≠ 0) : configuration_weight t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (is_term_eval_section (relation_height_data t T T₀) (D.extend_block_coordinates y)) ≤ F.val (is_term_eval_section (configuration_weight t T T₀ (fun _ => univ) univ) (D.extend_block_coordinates y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (sum_filtered_indices V fun q : Q D => PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b) ⊆ sum_filtered_indices V fun q => faithful_killing_representation D q = b :=
    fun b => sum_filtered_indices_mono fun _ h => h.2
  have h_mem_1440 : ∀ b, ∀ u ∈ sum_filtered_indices V fun q : Q D => PolynomialTraceRealization univ q ∧ faithful_killing_representation D q = b, ∀ (h : FinitelyIndexedTypes Z₀ W₀ X X₀ t) x,
      local_configuration_factor t (PolynomialTraceRealization univ) (finite_constraint_condition univ) (fun q z => z (faithful_killing_representation D q)) u h x ≠ 0 → characteristic_locus_fiber t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_filtered_indices v)
    · obtain ⟨hq, rfl⟩ := inr_mem_iff.1 hu
      exact residual_independence_nonzero_consequence (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := weighted_flat_label_bound F (D.extend_block_coordinates y) (wt t T T₀ fun _ => univ) (fun b => characteristic_locus_fiber t (z₀ b)) (fun b h => h.1.2.1 b)
    (filtered_trace_fiber_nonempty hD) hsub h_mem_1440
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => trace_realization_fiber_bound hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← relation_height_eq_lift t T T₀ z₀, ← configuration_weight] at v1
  simp only [witness_indices_eq_image] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨support_label_compatibility (filtered_trace_fiber_nonempty hD) hsub h_mem_1440 (relation_height_eq_lift t T T₀ z₀ ▸ h0), by linarith⟩

theorem configuration_weight_univ_1 (h0 : T₀ ≠ 0) (hact : t.partial_assignment_value T ≠ 0) : configuration_weight t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (is_term_eval_section (T₀.siegel_node_weight D.node) (Sum.elim y D.pos)) + F.val (is_term_eval_section (t.partial_assignment_value T) (D.extend_block_coordinates y)) ≤
      F.val (is_term_eval_section (configuration_weight t T T₀ (fun _ => univ) univ) (D.extend_block_coordinates y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.prime_measure_scale_estimate b := by
  have hc := (based_comparison_push T₀).local_factor_congruence (push_ne_zero (siegel_node_weight_ne_zero T₀ hD.exists_theta_mem_mul_with_smul_identity h0) _)
  have ha := (based_comparison_partial_assignment t T).local_factor_congruence hact
  have he := coordinate_factor_empty_ne_zero (V := V) t
  have hp : family_comparison_of_pointwise (X := fun (_ : Z₀) _ => NatBoundIndex t × LatticeSpanningWitness t) (fun _ => eval2_pderiv_sum_smul_map t V ∅) ≠ 0 := product_form_ne_zero fun _ => he
  have hres := based_comparison_of_pointwise_family t T T₀
  have h_loc_12449 : relation_height_data t T T₀ ≠ 0 := fun h => hres.local_factor_congruence (siegel_product_ne_zero (siegel_product_ne_zero hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := configuration_weight_ne_zero_and_bound t T T₀ hD F y (Function.ne_iff.1 h0).choose h_loc_12449
  refine ⟨hN, ?_⟩
  have v2 := F.exists_residue_specialization hres (D.extend_block_coordinates y)
  rw [F.mul _ _ _ (siegel_product_ne_zero hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he h_loc_12449, F.family_comparison_of_pointwise _ fun _ => he,
    le_antisymm (valuation_empty_factor_le_sum t hD F y) (eval_section_le_extend_coordinates t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.exists_residue_specialization (based_comparison_push T₀) (D.extend_block_coordinates y)
  rw [F.push', show D.extend_block_coordinates y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.exists_residue_specialization (based_comparison_partial_assignment t T) (D.extend_block_coordinates y)]

end Ari_102.FiniteConfigurations.FiniteSelections
