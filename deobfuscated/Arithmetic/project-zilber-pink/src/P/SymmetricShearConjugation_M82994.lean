import P.DirectionalProductMem_M12487
import P.DerivativeBoundsIffList_M31985
import P.ExistsFiniteFiberOffExceptionalSet_M64687
import P.AnalyticCoordinateData_M41451
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def block_diagonal_linear_map_1 (𝔪 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lie_of_predicate (fun Y => exists_subst_hom_preserving_constant false true Y = 0 ∧ exists_subst_hom_preserving_constant true false Y = 0 ∧
    exists_subst_hom_preserving_constant true true Y ∈ 𝔪) ⟨rfl, rfl, zero_mem _⟩
  (fun a b h k => by
    simp only [substitution_map_add, h.1, h.2.1, k.1, k.2.1, add_zero, true_and]; exact add_mem h.2.2 k.2.2)
  (fun c a h => by simp only [substitution_map_smul, h.1, h.2.1, smul_zero, true_and]; exact 𝔪.smul_mem c h.2.2)
  fun a b h k => by
    simp only [substitution_sub, subst_mul_3, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and]
    exact ad_mem_of_mem_derivation_residue h.2.2 k.2.2
theorem block_mem_complexified_subspace {𝔪 : Lie (g + r)} {Y} (h : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (block_diagonal_linear_map_1 𝔪)) : exists_subst_hom_preserving_constant true true Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔪 :=
  mem_complexification_iff.2 fun l => (mem_complexification_iff.1 h l).2.2
def local_property_of_uniform_presentations (r : ℕ) (𝔪 : Lie g) : Lie (g + r) := lie_of_predicate (fun A => (∃ c, ArithmeticAnalyticParametrization c A) ∧ algebraic_descent_of_valuation_tests A ∈ 𝔪) ⟨⟨0, arithmetic_parametrization_zero⟩, zero_mem _⟩
  (fun _ _ h k => ⟨add_mem (S := Lie _) (s := exists_bounded_integral_realization g r) h.1 k.1, add_mem h.2 k.2⟩)
  (fun c _ h => ⟨(exists_bounded_integral_realization g r).smul_mem c h.1, 𝔪.smul_mem c h.2⟩)
  fun _ _ ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, a.exists_integral_commutator_expansion b⟩, by rw [valuation_descent_sub, descent_mul_1 a b, descent_mul_1 b a]; exact ad_mem_of_mem_derivation_residue h k⟩
theorem mem_residue_of_complex_lift {𝔪 : Lie g} {Y : upper_half_plane_relation (g + r) ℂ} {X : upper_half_plane_relation g ℝ} (h : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (local_property_of_uniform_presentations r 𝔪)) (e : algebraic_descent_of_valuation_tests Y = exists_nonzero_twisted_power_sum X) : X ∈ derivation_residue_set 𝔪 :=
  (mem_extended_matrix_subspace (U := 𝔪.toSubmodule)).1 (e ▸ mem_complex_span_iff_forall_linear_map.2 fun l => (mem_complexification_iff.1 h l).2)
theorem local_matrix_data_inv {G : ℕ} {α : upper_half_plane_relation G ℚ} (d : IsUnit α.det) {a b : Lie G} (h : SiegelGeometry.RationalAndLocalMatrixData α a b) : SiegelGeometry.RationalAndLocalMatrixData α⁻¹ b a := fun A => by
  rw [h, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one]
theorem valuation_subspace_splitting : OrthogonalMatrixSplitting (valuation_subspace_2 r) := fun S hS => by
  induction hS using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
namespace DifferentialGeneratingSystem
variable (F : DifferentialGeneratingSystem) {T : WittCoordinateLift (g + r)} {𝔲 : Sub r}
include F
theorem proj_comp_smul_add (differential_submodule_condition_1 : lie_membership_trace_criterion) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (a : Bool → WittCoordinateLift (g + r)) (N : ℕ), (∀ j, period_matrix_bound_3 c (a j)) →
    PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) N → ∃ 𝔮, PolynomialExpressionBound 𝔮 ((N + 2) ^ e) ∧ is_admissible_matrix.subobject_of_weighted_submodule (a true) ≤ 𝔮 ∧ 𝔮 ≤ arithmetic_lie_lift ⊥ (a true) ∧
      ∀ T : Bool → WittCoordinateLift (g + r), (∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) → is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound T) → transfer_invariant_valuation_predicate (T true) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (is_admissible_matrix.subobject_of_weighted_submodule (a true)) := by
  obtain ⟨e, differential_submodule_condition_1⟩ := differential_submodule_condition_1 (g + g) (r + r) c hc
  refine ⟨e, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.invariant_block_sum fun j => (ha j).1
  have ad := F.arithmetic_lie_lift_small_range m orthogonal_splitting_bot
  obtain ⟨h, _, h1, h2, -⟩ := differential_submodule_condition_1 _ _ N (((F.card_budget_le g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have evr_100 : transfer_invariant_valuation_predicate (polynomial_sum_range_bound a) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (block_diagonal_linear_map_1 (is_admissible_matrix.subobject_of_weighted_submodule (a true))) := mem_complexification_iff.2 fun l => by
    rw [gb, map_mem_differential_space _ (map_zero l)]
    exact ⟨block_diagonal_entry _ _ _, block_diagonal_entry _ _ _, by rw [block_diagonal_entry, if_pos rfl]; exact mem_complexification_iff.1 (F.small_range_sequence_of_det (ha true).1).2.2 l⟩
  have blm_100 : witt_lie_lift ⊥ (polynomial_sum_range_bound a) ≤ block_diagonal_linear_map_1 (is_admissible_matrix.subobject_of_weighted_submodule (a true)) := sup_le (F.transform_subobject_le_lie m evr_100) (doubled_bot_le _)
  let 𝔮 : Lie (g + r) := lie_of_predicate (fun A => ∃ Y ∈ arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a) ⊓ block_diagonal_linear_map_1 ⊤, exists_subst_hom_preserving_constant true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, ad_mem_of_mem_derivation_residue h k, by rw [substitution_sub, subst_mul_3, subst_mul_3, h.2.1, k.2.1]; simp⟩)
  have bracket_quadratic_form_le : ∀ Y ∈ arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a), exists_subst_hom_preserving_constant true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := commutator_stability_of_lift.1 hY
    obtain ⟨d, y2⟩ := theta_elimination_iff.1 y2
    refine ⟨lie_comparison_of_root_relations fun j => exists_subst_hom_preserving_constant j j Y, ⟨commutator_stability_of_lift.2 ⟨fun b hb => ?_, theta_elimination_iff.2 ⟨d, analytic_parametrization_of_family y2.exists_subst_hom_preserving_constant⟩⟩, block_diagonal_entry _ _ _, block_diagonal_entry _ _ _,
      trivial⟩, block_diagonal_entry _ _ _⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := blm_100 hb
    obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := blm_100 (mixed_anticommutator_eq_scaled_delta b hb)
    refine (congrArg (· ∈ witt_lie_lift ⊥ (polynomial_sum_range_bound a)) (ext_substitution fun s t => ?_)).mpr (mixed_anticommutator_eq_scaled_delta b hb)
    rw [substitution_sub, subst_block_mul, block_mul_diagonal]
    cases s <;> cases t
    · rw [substitution_sub, subst_mul_3, subst_mul_3, shifted_commutator_sandwich_eq_zero, mul_106]; simp
    · rw [shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]; simp
    · rw [mul_106, scaled_product_le_scaled_sq]; simp
    · rw [substitution_sub, subst_mul_3, subst_mul_3, shifted_commutator_sandwich_eq_zero, mul_106]; simp
  refine ⟨𝔮, ⟨1, laurent_series_compatible_one, ?_⟩, F.transform_subobject_le_lie (ha true).1 (mem_complexification_iff.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have mixed_anticommutator_eq_scaled_delta : Y ∈ Submodule.span ℚ (Set.range fun k => exists_derivation_over_algebraic_extension (h k)) := mem_of_matrix_base_change_mem (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact map_mem_matrix_span (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (base_change_mem_complex_lie hY.1)))
    refine (Submodule.mem_comap (f := block_projection true true)).1 (Submodule.span_le.2 ?_ mixed_anticommutator_eq_scaled_delta)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨bracket_quadratic_form_le _ (mem_of_matrix_base_change_mem (K := ℂ) (U := (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), exists_subst_hom_preserving_constant true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (one_action_apply_2 _).symm⟩
  · have := bracket_quadratic_form_le _ (mem_complexification_iff.1 ad.2.2 l)
    rwa [gb, map_mem_differential_space _ (map_zero l), block_diagonal_entry, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := block_mem_complexified_subspace (linear_map_mem_of_span blm_100 (F.mul_mem_witt_span m orthogonal_splitting_bot (base_change_mem_complex_lie hY.1)))
    rw [gb, substitution_sub, subst_block_mul, block_mul_diagonal] at this
    exact F.mem_arithmetic_lie_lift (ha true).1 orthogonal_splitting_bot (theta_elimination_iff.2 ((theta_elimination_iff.1 (commutator_stability_of_lift.1 hY.1).2).imp fun _ h => h.exists_subst_hom_preserving_constant true))
      (linear_map_mem_of_span (le_sup_left.trans (F.witt_splitting_of_transform (ha true).1 orthogonal_splitting_bot)) this)
  · have := block_mem_complexified_subspace (F.prime_quotient_substitution_relations m k evr_100)
    rwa [(F.invariant_block_sum hT).2, block_diagonal_entry, if_pos rfl] at this
theorem local_lift_mem_weighted_submodule (exists_affine_fourth_power_repr : exponential_coordinate_list) (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) : witt_lie_lift 𝔲 T ≤ local_property_of_uniform_presentations r (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) :=
  sup_le (F.transform_subobject_le_lie h (mem_complexification_iff.2 fun l => ⟨⟨_, (F.analytic_parametrization_neg_i h).scaled_det_eq_of_mem_span l⟩, by
    change (algebraic_descent_of_valuation_tests (transfer_invariant_valuation_predicate T)).map l ∈ _
    rw [F.projection_matrix_compatibility h]
    exact mem_complex_span_iff_forall_linear_map.1 ((mem_extended_matrix_subspace (U := (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)).toSubmodule)).2 ((exists_affine_fourth_power_repr g).2.2.2.2 _ h.2).1.2.2) l⟩)) fun x hx =>
    ⟨theta_elimination_iff.1 ((F.witt_lift_sequence h u).2.1 x ((le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ witt_lie_lift 𝔲 T) hx)), by
      obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 x).1 hx
      rw [F.recover_common_denominator_parameter]; exact zero_mem _⟩
theorem mem_normalizer_of_lie_lift (exists_affine_fourth_power_repr : exponential_coordinate_list) (h : T ∈ theta_coordinate_value_pow_four_transform g r) (u : OrthogonalMatrixSplitting 𝔲) {A} (hA : A ∈ arithmetic_lie_lift 𝔲 T) : algebraic_descent_of_valuation_tests A ∈ (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)).normalizer := by
  obtain ⟨c, hc⟩ := theta_elimination_iff.1 (commutator_stability_of_lift.1 hA).2
  refine isi_100 exists_affine_fourth_power_repr h.2 (mem_residue_of_complex_lift (linear_map_mem_of_span (F.local_lift_mem_weighted_submodule exists_affine_fourth_power_repr h u) (F.mul_mem_witt_span h u (base_change_mem_complex_lie hA))) ?_)
  rw [valuation_descent_sub, descent_mul_1 hc.arithmetic_analytic_parametrization_base_change (F.analytic_parametrization_neg_i h), descent_mul_1 (F.analytic_parametrization_neg_i h) hc.arithmetic_analytic_parametrization_base_change, F.projection_matrix_compatibility h, matrix_transform_sub, real_matrix_map_mul, real_matrix_map_mul, complexify_real_base_change]; rfl
theorem block_add_smul (t : ℚ) (a a' : upper_half_plane_relation g ℚ) (v v' : is_admissible_matrix.is_projective_tensor_power g r ℚ) (S S' : IteratedIdealBounds r ℚ) :
    bounded_aeval_of_common_denominator 0 a v S + t • bounded_aeval_of_common_denominator 0 a' v' S' = bounded_aeval_of_common_denominator 0 (a + t • a') (v + t • v') (S + t • S') := by
  simpa only [mul_zero, add_zero] using ((F.m1 g r).1 ℚ 0 0 t a a' v v' S S').1
theorem parameters_eq_of_evaluation_eq {c c' : ℚ} {a a' : upper_half_plane_relation g ℚ} {v v' : is_admissible_matrix.is_projective_tensor_power g r ℚ} {S S' : IteratedIdealBounds r ℚ} (h : bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S') :
    a = a' ∧ v = v' ∧ S = S' := (((F.m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 h).2
theorem bracket_block_matrix_formula (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ w ∈ is_admissible_matrix.subobject_of_weighted_submodule T, ArithmeticAnalyticParametrization (-1) w ∧ algebraic_descent_of_valuation_tests w = 0 ∧ ∃ v, ∀ (b : is_admissible_matrix.is_projective_tensor_power g r ℚ) S,
    bounded_aeval_of_common_denominator 0 0 b S * w - w * bounded_aeval_of_common_denominator 0 0 b S = bounded_aeval_of_common_denominator 0 0 b (bilinear_operation_bound b v + (2 : ℚ) • S) := by
  obtain ⟨w, wei_121, tez_100, twm_100⟩ := F.exp_coordinate_formula h
  obtain ⟨v, S', -, -, e⟩ := F.exists_symmetric_matrix_decomposition tez_100
  refine ⟨w, wei_121, tez_100, twm_100, v, fun b S => ?_⟩
  rw [e, twm_100, F.block_matrix_commutator _ _ _ _ _ _ zero_family_of_tendsto_at_top zero_family_of_tendsto_at_top]
  simp
theorem exists_witt_lie_lift (h : T ∈ theta_coordinate_value_pow_four_transform g r) {b : is_admissible_matrix.is_projective_tensor_power g r ℚ} {S} (k : bounded_aeval_of_common_denominator 0 0 b S ∈ arithmetic_lie_lift 𝔲 T) : ∃ S', bounded_aeval_of_common_denominator 0 0 b S' ∈ witt_lie_lift 𝔲 T := by
  obtain ⟨w, wei_121, -, -, v, e⟩ := F.bracket_block_matrix_formula h
  exact ⟨_, e b S ▸ (commutator_stability_of_lift.1 k).1 w ((le_sup_left : is_admissible_matrix.subobject_of_weighted_submodule T ≤ witt_lie_lift 𝔲 T) wei_121)⟩
theorem block_mem_lifted_subspace (h : T ∈ theta_coordinate_value_pow_four_transform g r) {b : is_admissible_matrix.is_projective_tensor_power g r ℚ} {S} (k : bounded_aeval_of_common_denominator 0 0 b S ∈ witt_lie_lift (valuation_subspace_2 r) T) :
    bounded_aeval_of_common_denominator 0 0 b 0 ∈ witt_lie_lift (valuation_subspace_2 r) T := by
  obtain ⟨c, hc⟩ := theta_elimination_iff.1 ((F.witt_lift_sequence h valuation_subspace_splitting).2.1 _ k)
  obtain ⟨v, S', -, s, e⟩ := F.exists_symmetric_matrix_decomposition hc
  have := add_mem k (LieSubalgebra.smul_mem _ (-1) ((le_sup_right : bounded_doubled_coordinates g _ ≤ witt_lie_lift (valuation_subspace_2 r) T)
    (((F.m1 g r).2.2.1 _ _).2 ⟨S, Submodule.subset_span ((F.parameters_eq_of_evaluation_eq e).2.2 ▸ s), rfl⟩)))
  rw [F.block_add_smul] at this
  simpa using this
theorem symmetric_shear_conjugation (b : is_admissible_matrix.is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ} (hc : c.IsSymm) : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 b c) ∧ IsUnit (rel_index_bound_and_finite_cover 1 b c).det ∧
    (∀ a v S, PlaceSpecialization a → rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator 0 a v S * (rel_index_bound_and_finite_cover 1 b c)⁻¹ =
      bounded_aeval_of_common_denominator 0 a (v - a * b) (S + bilinear_operation_bound b v - (2 : ℚ)⁻¹ • bilinear_operation_bound b (a * b))) ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c)⁻¹ T ∈ theta_coordinate_value_pow_four_transform g r ∧ upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c) (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c)⁻¹ T) = T ∧
      local_component_lifting (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c)⁻¹ T) = local_component_lifting T ∧ elliptic_quotient_parameter (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c)⁻¹ T) = elliptic_quotient_parameter T - exists_positive_trace_ratio b := by
  obtain ⟨a1, -, a3⟩ := (F.dot_product_singleton_words g r).1 ℚ
  have p : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 b c) := (a1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have d := SymplecticGroup.symplectic_det p.1
  refine ⟨p, d, fun a v S h => ?_, fun T h => ?_⟩
  · rw [(a3 1 (one_mem _) b c).2.2 0 a v S h, mul_assoc, mul_nonsing_inv _ d]; simp
  · obtain ⟨m, -, k⟩ := (F.number_field_polynomial_data_2 g r T h).2.2.2 _ (F.linear_independence_eq g r _ p).1
    have e := k _ p
    rw [mul_nonsing_inv _ d, ((F.exists_square_decomposition_of_quartic _).2.2.1 T).1] at e
    refine ⟨m, e.symm, ?_⟩
    generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c)⁻¹ T = T' at m e
    obtain ⟨evr_100, blm_100, -⟩ := (F.ad_cube_apply_eq_ad_apply g r).1 T' m
    have e2 := ((F.ad_cube_apply_eq_ad_apply g r).2.1 _ m.2 (elliptic_quotient_parameter T') _ blm_100).2.2.2.2 1 (one_mem _) b c hc
    rw [show toR (1 : upper_half_plane_relation g ℚ) = 1 from matrix_base_change_one, Matrix.one_mul, ((F.exists_square_decomposition_of_quartic _).2.2.1 _).1] at e2
    have spe_100 := (F.ad_cube_apply_eq_ad_apply g r).2.1 _ m.2 (elliptic_quotient_parameter T' + exists_positive_trace_ratio b) (is_semisimple_ad_of_commuting T' + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (elliptic_quotient_parameter T')))
      (blm_100.add (((hc.map _).add (((F.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)).map _))
    rw [e, ← congrArg (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c)) evr_100]
    exact ⟨((congrArg local_component_lifting e2).trans spe_100.2.1).symm, eq_sub_of_add_eq ((congrArg elliptic_quotient_parameter e2).trans spe_100.2.2.1).symm⟩
end DifferentialGeneratingSystem
theorem finite_index_span_of_coordinate_map {m n k : Type} [Fintype n] {U : Submodule ℚ (Matrix n k ℚ)} {ε : Matrix m n ℚ} {e : Matrix m n ℤ}
    {q N K N' : ℕ} (hq : 0 < q) (he : e.map (Int.cast : ℤ → ℚ) = (q : ℚ) • ε) (b : has_normalized_inverse_data K e) (h : finite_index_span_condition U N)
    (le : Fintype.card n * (K * N) ≤ N') : finite_index_span_condition (U.map (left_mul_linear_map ε)) N' := by
  rintro _ ⟨A, hA, rfl⟩
  refine (Submodule.mem_comap (f := left_mul_linear_map ε)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, hB, rfl⟩
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq.ne')).1 (Submodule.subset_span
    ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem a), e * B, derivative_bounds_iff_list.1 (normalized_inverse_mono (normalized_inverse_data_mul_2 b (derivative_bounds_iff_list.2 hB)) (by exact_mod_cast le)), ?_⟩))
  rw [show (e * B).map (Int.cast : ℤ → ℚ) = _ from Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact (congrArg (· * _) he).trans (Matrix.smul_mul _ _ _)

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
