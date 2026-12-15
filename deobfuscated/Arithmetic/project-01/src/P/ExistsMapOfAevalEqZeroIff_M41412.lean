import P.WeightedIrreducibilityBounds_M55354
import P.ScaledMulMemFiltration_M16758

set_option autoImplicit false
namespace UniformPoints_1.EffectiveValuation
open MvPolynomial Set Submodule
theorem exists_map_of_aeval_eq_zero_iff (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (uniform_points_of_measure_bound : UniformPoints_1.number_field_polynomial_bound_16) (jac : UniformPoints_1.polynomial_boundedness) (lie_102 : UniformPoints_1.intermediate_field_valuation_extension_property) : UniformPoints_1.valuation_extension_assumption := by
  obtain ⟨a, coeff_add_2, ha⟩ := lie_102
  obtain ⟨c', cc, hc⟩ := uniform_points_of_measure_bound
  have c1 : Computable fun s : ℕ => 2 * s + 1 := Computable.succ.comp ((arithmetic_analytic_parametrization_base_change _ id).2 (Computable.const 2) Computable.id).2.1
  have c2 : Computable fun s : ℕ => a s * (2 * s + 1) := ((arithmetic_analytic_parametrization_base_change _ _).2 coeff_add_2 c1).2.1
  have curve_point_vanishing_of_fiber_hypotheses : Computable fun s : ℕ => (s * (2 * s + 1)) ^ s := ((arithmetic_analytic_parametrization_base_change _ id).2 ((arithmetic_analytic_parametrization_base_change id _).2 Computable.id c1).2.1 Computable.id).2.2.1
  have integer_ring_criterion_of_saturation : Computable fun s : ℕ => c' (s + a s * (2 * s + 1)) := cc.comp ((arithmetic_analytic_parametrization_base_change id _).2 Computable.id c2).1
  refine ⟨_, ((arithmetic_analytic_parametrization_base_change _ _).2 curve_point_vanishing_of_fiber_hypotheses ((arithmetic_analytic_parametrization_base_change _ _).2 integer_ring_criterion_of_saturation ((arithmetic_analytic_parametrization_base_change _ _).2 curve_point_vanishing_of_fiber_hypotheses c2).2.1).1).1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ac _ M entrywise_finite_place_sum x l u x1 top cont_diff_at_smul_fderiv_apply rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords m scaled_det_eq_of_mem_span c cs
  obtain ⟨b, filtration_height_data⟩ := id x1
  have tg := (cont_diff_at_smul_fderiv_apply b).2
  simp only [filtration_height_data, div_one] at tg
  obtain ⟨J, -, -, -, tb⟩ := jac k K fg σ z D exists_valuation_comparison_family (Fin M) x top ac tg ⊤ (fun _ => ValuationSubring.mem_top _) fun _ => ValuationSubring.mem_top _
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, filtration_height_data]; exact isAlgebraic_one)
  have lt_one_of_mul_lt_1 := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := integral_field_realization_norm_of_coords (l - m) (Nat.sub_pos_of_lt scaled_det_eq_of_mem_span)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) exists_witness_of_auxiliary_minor.2.1) symmetric_shear_conjugation
  have mem : ∀ h ∈ UniformBounds_1.valuation_bounded_submodule D m fun O => UniformBounds_1.ht x O ^ c, u ^ (2 * s) * g * h ∈ UniformBounds_1.ThetaAdditionLaw D (l * (2 * s + 1)) := fun h q => scaled_mul_mem_filtration exists_witness_of_auxiliary_minor.2.2.1 scaled_det_eq_of_mem_span cs hg (UniformBounds_1.mem_valuation_submodule_iff.1 q)
  generalize (UniformBounds_1.valuation_bounded_submodule D m fun O => UniformBounds_1.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := lie_comparison_of_sequence_inclusion (uniform_algebra_bounds_of_dehomogenization k K fg σ z D exists_valuation_comparison_family _).1 e0 mem
  replace rk := (rk.trans (exists_witness_of_auxiliary_minor.2.2.2 _ (Nat.succ_pos _))).trans (exists_exponential_counting_parameters (lt_one_of_mul_lt_1.le.trans entrywise_finite_place_sum)).2
  have mu := normalized_inverse_data (UniformBounds_1.ValuationSupport_2.coordinate_pow_mem_of_homogeneous_system.1 exists_witness_of_auxiliary_minor.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D exists_valuation_comparison_family (lt_one_of_mul_lt_1.le.trans entrywise_finite_place_sum) (Fin M) x l u b J exists_witness_of_auxiliary_minor
  simp only [filtration_height_data, div_one] at h
  obtain ⟨U, hU⟩ := coordinate_neighborhood_false rk
  choose p p0 pd complex_coordinate_components using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', h_loc_15331, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right entrywise_finite_place_sum) _ (Nat.le_add_left _ _) k K fg σ _ D' h_loc_15331 x (range_comp_subset_range J x) top fun θ q =>
    (exists_nonzero_polynomial_of_mem_span rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := coordinate_neighborhood_false (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ exists_witness_of_auxiliary_minor.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => eval_pair_mem_of_variables_mem (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => etale_solution_of_valuation_bound (finite_bound_of_analytic_condition k K fg σ _ D' h_loc_15331 O o).1 (range_comp_subset_range J x) lt_one_of_mul_lt_1 (complex_coordinate_components i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end UniformPoints_1.EffectiveValuation
