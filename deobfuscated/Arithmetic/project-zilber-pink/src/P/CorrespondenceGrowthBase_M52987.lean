import P.PairedRepresentationBounds_M36061
import P.UniformLevelBound_M53159
import P.SquareCornerBounds_M28939
import P.TransferOfAlgebraicIndependentImages_M79576
import P.ValuationBoundOfEightLe_M98627
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
set_option maxHeartbeats 400000 in
theorem correspondence_growth_base (E : Ext) (h0 : integral_differential_tensor_lattice) (wt : FiniteVariableFamily) (exists_integral_lift_of_integer : galois_equivariant_correspondence_growth.witt_weighted_submodule_membership_condition) (card_budget_le : analytic_continuation_condition_4) {M j R₀ : ℕ} (l : galois_equivariant_correspondence_growth.Lw g M) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀)
    (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) (rc : galois_equivariant_correspondence_growth.uniform_lift_valuation j R₀ g r M fun _ T' O => witt_lift_valuation_level_condition M T' O ∧ ¬ Gal_100 M ⊥ T' O) :
    galois_equivariant_correspondence_growth.uniform_lift_valuation (j + 2) (PolynomialMatrix_4.E 1 R₀) g r M fun _ T' O => witt_lift_valuation_level_condition M T' O := by
  obtain ⟨cc, pushout_pushout, rc⟩ := rc
  obtain ⟨_, _, g_of_lefschetz_and_symmetric_operators, -⟩ := l.2.1 g (.inl rfl)
  have combine_algebra_blocks := E.b.2.2.2.2.1 g r M _ _ g_of_lefschetz_and_symmetric_operators
  have M0 := g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1
  obtain ⟨q, eq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix g r M) ^ 2 = q := ⟨_, rfl⟩
  have hq := eq.le
  have graded_generator_bound := (((labeled_family_agreement.const 3).mul ((labeled_family_agreement.const q).pow 2)).mul labeled_family_agreement.analytic_at_matrix_of).add labeled_family_agreement.exists_rescaled_parameter_bounds
  have h_lt_1165 := (((labeled_family_agreement.const (Fintype.card (analytic_index_space r → FiniteRelationWitnesses g M))).mul (((labeled_family_agreement.exists_rescaled_parameter_bounds.mul graded_generator_bound).add labeled_family_agreement.tendsto_of_flat_valuation_transfer).pow (Fintype.card (InvolutionPreservingRepresentation r)))).mul
    (graded_generator_bound.mul ((graded_generator_bound.mul graded_generator_bound).mul (labeled_family_agreement.tendsto_of_flat_valuation_transfer.add ((labeled_family_agreement.const q).mul (labeled_family_agreement.exists_rescaled_parameter_bounds.mul graded_generator_bound)))))).add labeled_family_agreement.tendsto_of_flat_valuation_transfer
  obtain ⟨nat_matrix_cast, h_loc_13401, h_arg_5764⟩ := h_lt_1165.differential_elimination_bound (c' := PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 40 R₀) ((by rw [← eq]; repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun) : PolynomialMatrix_4.Le 40 (PolynomialMatrix_4.E 0 R₀) _) hR)
  replace h_lt_1165 : labeled_family_agreement nat_matrix_cast _ := h_arg_5764
  replace h_loc_13401 : ∀ i, PolynomialMatrix_4.Le (i + 40) (PolynomialMatrix_4.E 0 R₀) nat_matrix_cast := fun i _ => h_loc_13401.trans (PolynomialMatrix_4.refinement_mono_left (Nat.le_add_left _ _) _)
  have ad_mul_vec_decomposition := (((labeled_family_agreement.const 3).mul labeled_family_agreement.analytic_at_matrix_of).mul h_lt_1165).pow cc
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := ((((ad_mul_vec_decomposition.add (h_lt_1165.mul ad_mul_vec_decomposition)).add (labeled_family_agreement.const M)).add ((labeled_family_agreement.const 3).mul graded_generator_bound)).add
    (((labeled_family_agreement.const 3).mul labeled_family_agreement.analytic_at_matrix_of).mul h_lt_1165)).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 0) hR (by rw [← eq]; repeat' first | exact h_loc_13401 _ | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  clear h_loc_13401 h_arg_5764 eq
  refine ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, power_growth_estimate_of_le_pow⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc power_growth_estimate_of_le_pow
  have fixed_subfield : 0 ≤ F := (Nat.cast_nonneg n).trans power_growth_estimate_of_le_pow
  obtain ⟨Z, int_109⟩ : ∃ Z : ℝ, Fintype.card (analytic_index_space r → FiniteRelationWitnesses g M) * (2 * F + 1) ^ Fintype.card (InvolutionPreservingRepresentation r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [int_109] at hc
  have rational_matrix_subspace_power_bounds : 1 ≤ Z := int_109 ▸ le_add_of_nonneg_left (by positivity)
  have root_pairing_trichotomy_2 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, add_le_of_power_bounds, rc⟩ := rc _ root_pairing_trichotomy_2
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc eventually_zero_of_wronskian_eq_zero
  have finite_weighted_values : 0 ≤ Z * W := by positivity
  have h_lt_644 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, (add_comm _ _).trans_le (PolynomialMatrix_4.add_le_of_power_bounds (hR.E 1) (PolynomialMatrix_4.le_expansion 1 R₀) eval_eq_zero_of_aeval_eq_zero_of_indep (by linarith) (by linarith)
    (by push_cast; linarith) add_le_of_power_bounds), fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have frame_residual := ht_nonneg_of_number_field y
  have key : ∀ Q : ValuationSubring ℂ → Prop, DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧
      (witt_lift_valuation_level_condition M T' O ∧ ¬ Gal_100 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : InvolutionPreservingRepresentation r → ℤ) O, (∀ m, |a m| ≤ n) → has_prescribed_valuation_exponents M T' k c a O → Q O → bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a}) ≤ witt_lie_lift 𝔲 T' →
        ∀ T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a})) T, ∀ T₁' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a})) T',
        ∀ (K : Equ_100) [NumberField K] z z', TorusCoordinateRealization M T₁ K z → TorusCoordinateRealization M T₁' K z' → DifferentialHeightData K (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T₁))
          (definable_coordinate_bounds (co M T₁')) O ∧ witt_lift_valuation_level_condition M T₁' O ∧ ¬ Gal_100 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧ witt_lift_valuation_level_condition M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q tez_100 H
    refine differential_height_of_local (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := conjugate_coordinate_estimate h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have twm_100 := differential_height_of_finite_cover (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => differential_height_data_mono ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (normalized_height_eq_log_height_div_degree h0 k (y' i) ▸ coordinate_height_le_2 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have analytic_tensor_entry := differential_height_of_finite_cover (Q := fun O => ∃ c, ∃ a : InvolutionPreservingRepresentation r → ℤ, (∀ m, |a m| ≤ n) ∧ matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧ has_prescribed_valuation_exponents M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : InvolutionPreservingRepresentation r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧ has_prescribed_valuation_exponents M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => differential_height_of_local (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine differential_height_data_mono (torus_specialization_valuation_estimate E h0 wt (by linarith) eventually_zero_of_wronskian_eq_zero hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨evr_100, blm_100, def_100, -, π, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := b
        obtain ⟨_, s, rfl⟩ := (exists_generated_affine_relation E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (is_admissible_matrix.subobject_of_weighted_submodule T').smul_mem (t * 2) (exists_integral_lift_of_integer g M l r T' k y' O π p.1 _ p.2 hT' evr_100 blm_100 par_102 auxiliary_height_bound
          (((representation_matrix_symm p.2).map _).smul _) def_100 fun o => ⟨half_transfer_recovers_coordinates p.2 o, polynomial_matrix_data_1 o⟩)
        rw [smul_bounded_aeval _ _ _ _ _ E.scaled_det_eq_of_mem_span.1, smul_smul] at this
        exact le_sup_left (b := bounded_doubled_coordinates g 𝔲) (by simpa [transfer_of_algebraic_independent_images] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine differential_height_data_mono (differential_height_add wt M0 (differential_height_of_cover wt tez_100 (differential_height_of_cover wt (differential_height_data_mono twm_100 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (ht_nonneg_of_number_field y') (Nat.cast_nonneg n)))) analytic_tensor_entry fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (auxiliary_height_inequality_1 frame_residual (by linarith) rational_matrix_subspace_power_bounds q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, adjoin_image_eq_top_of_base_change, hQ⟩, h_loc_22997⟩
      refine or_iff_not_imp_left.2 fun mul_le_small_rpow => or_iff_not_imp_left.2 fun arithmetic_lie_lift => ?_
      obtain ⟨π, h_loc_14093, h_loc_21154, sum_109⟩ := exists_valuation_uniformizer k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => h_loc_21154 (Subtype.ext x)
      have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (combine_algebra_blocks.off T' hT'.1).2 o
          have : Nonempty (FiniteRelationWitnesses g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using eval_eq_zero_of_aeval_eq_zero_of_indep
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => sum_109 (y' (is_integrally_closed_mv_polynomial_fin s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => arithmetic_lie_lift ⟨_, ne none (some m), π, h_loc_14093, ?_⟩,
        le_of_not_gt fun x => arithmetic_lie_lift ⟨_, ne (some m) none, π, h_loc_14093, ?_⟩⟩, mv, ⟨h_loc_22997, adjoin_image_eq_top_of_base_change, hs, fun z => mul_le_small_rpow ⟨mv, ⟨adjoin_image_eq_top_of_base_change,
          valuation_coordinate_identity hs v0 ha' (zero_mem _) fun m => by simp [map_mod_principal, z]⟩, hQ⟩, π, h_loc_14093, h_loc_21154, ha'⟩, hQ⟩
      · rw [hT'.2.2, definable_coordinate_bounds, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_loc_14093.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_loc_14093.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← int_109]
      push_cast
      calc _ ≤ Fintype.card (analytic_index_space r → FiniteRelationWitnesses g M) * (2 * F + 1) ^ Fintype.card (InvolutionPreservingRepresentation r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => differential_height_data_mono (key (fun _ => True) (differential_height_data_mono (r1.resolve_right fun x => nb
      (bounded_lift_relation_mono x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun integral_matrix_hypotheses_of_growth => key _ (r2.resolve_right fun x => integral_matrix_hypotheses_of_growth
      (bounded_period_mono x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (orthogonal_splitting_sup hu (orthogonal_splitting_span_singleton a)) p p').1.resolve_right fun x => nb (bounded_lift_relation_mono
      (period_lift_comparison E card_budget_le hu (orthogonal_splitting_span_singleton a) (singleton_span_index_bound ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : transfer_of_algebraic_independent_images a ∈ 𝔲 := by_contra fun local_test_mul_left => integral_matrix_hypotheses_of_growth ⟨_, (((E.scaled_det_eq_of_mem_span.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (orthogonal_splitting_span_singleton a)).2.1,
    fun X x => ⟨x.1, mem_complexification_mono le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := specialize_of_kernel_inclusion E hT'.1 (S := arithmetic_analytic_parametrization_base_change ℂ (transfer_of_algebraic_independent_images a)) (((representation_matrix_symm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (exists_block_representation_1 E).1 (sub ⟨x, (exists_block_representation_1 E).2 ⟨_, map_mem_matrix_span (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ E.scaled_det_eq_of_mem_span.1] at e'
      exact local_test_mul_left (mem_of_matrix_base_change_mem (e'.2.2.2 ▸ s)),
    exists_bounded_polynomial_lift_2 ((doubled_coordinates_index_bound E (orthogonal_splitting_span_singleton a)).2 _ (finite_index_span_condition_mono (singleton_span_index_bound ha) (Nat.le_add_right _ _)))⟩
  have exists_square_decomposition_of_quartic := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, def_100, -, π, -, auxiliary_height_bound, polynomial_matrix_data_1⟩ := b
  have no := hQ.resolve_right (valuation_coordinate_identity def_100 ((map_ne_zero _).2 fun x => auxiliary_height_bound (Subtype.ext x)) polynomial_matrix_data_1 (𝔲.smul_mem _ hk) (half_transfer_recovers_coordinates a))
  exact differential_height_data_mono ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => integral_matrix_hypotheses_of_growth (period_bound_add E hu exists_square_decomposition_of_quartic (singleton_span_index_bound ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (period_sequence_compatibility E (fun γ h => ((combine_algebra_blocks.mem γ).1 h).1) hT'.1
      ⟨w.1, mem_complexification_mono (first_factor_comparison E exists_square_decomposition_of_quartic) w.2⟩ ⟨w'.1, mem_complexification_mono (first_factor_comparison E exists_square_decomposition_of_quartic) w'.2⟩ o)⟩) le_rfl
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem correspondence_growth_transfer {j j' b b' M : ℕ} {P} (h : galois_equivariant_correspondence_growth.uniform_lift_valuation j b g r M P) (hj : j ≤ j') (hb : b ≤ b') : galois_equivariant_correspondence_growth.uniform_lift_valuation j' b' g r M P :=
  h.imp fun _ x => ⟨x.1.trans hb, fun A a => (x.2 A a).imp fun _ y =>
    ⟨y.1.trans ((PolynomialMatrix_4.bound_mono_right j (Nat.add_le_add_right hb _)).trans (PolynomialMatrix_4.exp_bound_mono hj _)), y.2⟩⟩
theorem correspondence_growth_induction (h0 : integral_differential_tensor_lattice) (wt : FiniteVariableFamily) (gc : conjugate_lift_and_filtered_expansion) {M c2 j R₀ : ℕ} (M0 : 0 < M) (h_loc_9582 : 8 ∣ M) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hM : M ≤ R₀)
    (blm_100 : c2 ≤ R₀) (hq : ∀ a ≤ g, Fintype.card (is_admissible_complex_matrix a r M) ^ 2 ≤ R₀)
    (ih : ∀ a < g, galois_equivariant_correspondence_growth.uniform_lift_valuation j R₀ a r M (fun _ _ _ => True) ∧ level_action_with_cyclotomic_multiplier a M)
    (d2 : ∀ (X : ℝ) (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, 2 ≤ X →
      TorusCoordinateRealization M T k y → witt_coordinate_bound_3 X T → ∃ g₀ < g, ∃ (T₀ : WittCoordinateLift (g₀ + r)) (admissible_subobject : Sub r) (k₀ : Equ_100) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ TorusCoordinateRealization M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      OrthogonalMatrixSplitting admissible_subobject ∧ ∀ (σ : ℂ ≃+* ℂ) T' h_loc_7208 𝔲 (Y : ℝ), OrthogonalMatrixSplitting 𝔲 → σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M → F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T' →
      F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g₀ r) (is_admissible_matrix.co M) σ T₀ h_loc_7208 → bounded_lift_relation (𝔲 ⊔ admissible_subobject) Y h_loc_7208 T₀ → bounded_lift_relation 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c ≤ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 99 R₀, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y y', OrthogonalMatrixSplitting 𝔲 → TorusCoordinateRealization M T k y →
      TorusCoordinateRealization M T' k y' → witt_coordinate_bound_3 A T' →
      DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T'))) (ht y / A + A ^ c) ∨ bounded_lift_relation 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc1 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, evr_100, hc1⟩ : ∃ c1 ≤ R₀, ∀ a < g, c0 a ≤ c1 := ⟨_, le_rfl, hc1⟩
  obtain ⟨q, normalized_inverse_data_of_eval, hq⟩ : ∃ q ≤ R₀, ∀ a ≤ g, Fintype.card (is_admissible_complex_matrix a r M) ^ 2 ≤ q := ⟨_, le_rfl, hq⟩
  have pE := labeled_family_agreement.analytic_at_matrix_of.pow c2
  have ad_mul_vec_decomposition := (((((labeled_family_agreement.const q).add labeled_family_agreement.tendsto_of_flat_valuation_transfer).pow 2).mul (pE.pow 4)).mul labeled_family_agreement.analytic_at_matrix_of).pow c1
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := (((labeled_family_agreement.tendsto_of_flat_valuation_transfer.add ((pE.pow 3).mul ad_mul_vec_decomposition)).add (labeled_family_agreement.const M)).add ((labeled_family_agreement.analytic_at_matrix_of.add ad_mul_vec_decomposition).pow c2)).differential_elimination_bound (PolynomialMatrix_4.le_refinement_of_growth_bound hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, fun A A2 𝔲 T T' k _ y y' hu hT hT' bounded_complexity_of_uniform_implication => or_iff_not_imp_right.2 fun nb => ?_⟩
  clear eval_eq_zero_of_aeval_eq_zero_of_indep hR
  have hc := (hc A A2).2
  beta_reduce at hc
  have decode_assignment : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have root_pairing_trichotomy_2 : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ decode_assignment)))
  have hn := fun h₁ n => exists_uniform_scale_step_constants (h₁ := h₁) (n := n) decode_assignment q0 (ht_nonneg_of_number_field y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans root_pairing_trichotomy_2) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc root_pairing_trichotomy_2 hn
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ A' ^ c1 := by positivity
  have singleton_height_bound_iff : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have polynomial_differentiation_condition_1 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have frame_residual := div_nonneg (ht_nonneg_of_number_field y) (zero_le_two.trans A2)
  refine differential_height_data_mono (differential_height_add wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (differential_height_of_local (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({galois_equivariant_correspondence_growth.dou_100 M} ∪ Set.range (definable_coordinate_bounds (is_admissible_matrix.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := find_le_of_exists_le le
  have := exists_extension_matrix_data (IntermediateField.adjoin ℚ ({galois_equivariant_correspondence_growth.dou_100 M} ∪ Set.range (definable_coordinate_bounds (is_admissible_matrix.co M T'))))
  obtain ⟨a, integral_projection_criterion, T₀, admissible_subobject, k₀, _, y₀, h_le_7118, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({galois_equivariant_correspondence_growth.dou_100 M} ∪ Set.range (definable_coordinate_bounds (is_admissible_matrix.co M T'))))
    (fun i => ⟨definable_coordinate_bounds (is_admissible_matrix.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ bounded_complexity_of_uniform_implication
  obtain ⟨S, hS, power_series_ideal_1⟩ := lie_102 h_le_7118 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (conjugate_coordinate_estimate h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans decode_assignment))
  have pro_100 : ∀ {O σ}, preserves_tagged_data O σ → O.valuation (M : ℂ) = 1 → (definable_coordinate_bounds (is_admissible_matrix.co M T') = fun i => σ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) →
      σ.symm (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M ∧ ∀ i, σ.symm (definable_coordinate_bounds (is_admissible_matrix.co M T') i) = definable_coordinate_bounds (is_admissible_matrix.co M T) i := fun i v e =>
    ⟨double_pair_locus_eq (preserves_tagged_data_symm i) M0 h_loc_9582 v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine differential_height_data_mono (differential_height_of_finite_cover wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, preserves_tagged_data O σ ∧
      (definable_coordinate_bounds (is_admissible_matrix.co M T') = fun i => σ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => differential_height_of_local ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := ht_nonneg_of_number_field y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := pro_100 i₂ v₂ e₂
    obtain ⟨h_loc_7208, -, -, exists_alg_equiv_of_fixed_values⟩ := gc a r M M0 (ih a integral_projection_criterion).2 σ₂.symm (automorphism_fixes_double_pair_locus M0 z₂) T₀ h₀.1
    have aeval_tower_eq_eval_map : ∀ i, definable_coordinate_bounds (is_admissible_matrix.co M h_loc_7208) i = σ₂.symm (y₀ i) := fun i => by rw [coordinate_estimate_eq exists_alg_equiv_of_fixed_values.2.2, commutator_expansion_quotient, h₀.2.2]
    obtain ⟨K, complex_function_space, h_loc_24946, transform_generated_degree, map_affine_points⟩ := coordinate_reduction_hom k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨power_series_ideal_1 σ fun a ha => hσ a (le ha), power_series_ideal_1 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := mul_vec_mem_of_mem_adjoin σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := exists_extension_matrix_data K
    obtain ⟨B, -, hB⟩ := hc0 a integral_projection_criterion A' root_pairing_trichotomy_2
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a integral_projection_criterion)
    rcases (hB (𝔲 ⊔ admissible_subobject) h_loc_7208 T₀ K (fun i => ⟨_, map_affine_points (.inr i)⟩) (fun i => ⟨_, map_affine_points (.inl i)⟩) (orthogonal_splitting_sup hu hu₁)
      ⟨exists_alg_equiv_of_fixed_values.2.1, h_loc_24946 hT.2.1, fun i => (aeval_tower_eq_eval_map i).symm⟩ ⟨h₀.1, h_loc_24946 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine differential_height_data_mono (((wt k).2.2.2 K _ _ (S.card * S.card) h_loc_24946).2 (transform_generated_degree.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [aeval_tower_eq_eval_map, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact conjugate_coordinate_estimate h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a integral_projection_criterion.le)
    · refine absurd (bounded_lift_relation_mono (tr σ₂.symm T h_loc_7208 𝔲 _ hu z₂ ⟨hT'.1, hT.1, homogeneous_of_coordinate_eq ?_⟩ exists_alg_equiv_of_fixed_values (bounded_lift_relation_mono n up)) ?_) nb
      · rw [commutator_expansion_quotient]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, power_series_ideal_1 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := agree_on_adjoin σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(pro_100 i v e).1.trans (pro_100 i₁ v₁ e₁).1.symm, ((pro_100 i v e).2 j).trans ((pro_100 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]
theorem valuation_bound_of_galois_estimates (E : Ext) (h0 : integral_differential_tensor_lattice) (wt : FiniteVariableFamily) (exists_integral_lift_of_integer : galois_equivariant_correspondence_growth.witt_weighted_submodule_membership_condition) (card_budget_le : analytic_continuation_condition_4) (rc : galois_equivariant_correspondence_growth.uniform_lift_of_level_without_equivariance) (pow_100 : galois_equivariant_correspondence_growth.height_alternative_or_witt_coordinate_bound) (d1 : galois_equivariant_correspondence_growth.bounded_period_of_witt_coordinate_bound)
    (d2 : galois_equivariant_correspondence_growth.polynomial_lift_relation_bound) {M R : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hr : r ≤ R) (hM : M ≤ R) (g : ℕ) : g ≤ R →
    (∀ a ≤ g, galois_equivariant_correspondence_growth.Lw a M ∧ galois_equivariant_correspondence_growth.uniform_level_bound a r M R) → galois_equivariant_correspondence_growth.uniform_lift_valuation 31 (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (198 * (g + 1)) (PolynomialMatrix_4.E 71 R)) g r M fun _ _ _ => True := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg lv
  have l := (lv g le_rfl).1
  have g_of_lefschetz_and_symmetric_operators : ∀ a ≤ g, PairedRepresentationBounds a M := fun a ha => ((lv a ha).1.2.1 a (.inl rfl)).imp fun _ x => x.imp fun _ y => y.1
  have M0 : 0 < M := (g_of_lefschetz_and_symmetric_operators g le_rfl).elim fun _ x => x.elim fun _ y => y.field_tower_polynomial_criterion.1
  have arithmetic_analytic_parametrization_base_change : ∀ a ≤ g, Fintype.card (is_admissible_complex_matrix a r M) ^ 2 ≤ PolynomialMatrix_4.E 71 R := fun a ha => by
    have := ha.trans hg
    exact (PolynomialMatrix_4.con_101 (k := 70) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  have u0 := PolynomialMatrix_4.term_le_fibre_bound (198 * g) (PolynomialMatrix_4.E 71 R)
  have u1 := u0.trans (PolynomialMatrix_4.term_le_fibre_bound 99 _)
  have norm_leading_coeff_mul_le := correspondence_growth_base E h0 wt exists_integral_lift_of_integer card_budget_le l (hR.E 70) (PolynomialMatrix_4.exists_alg_hom_of_relations _ hg) (PolynomialMatrix_4.exists_alg_hom_of_relations _ hr) (PolynomialMatrix_4.exists_alg_hom_of_relations _ hM)
    (rc g M l r R hR hg hr hM (lv g le_rfl).2)
  rw [PolynomialMatrix_4.exp_iterate_add] at norm_leading_coeff_mul_le
  obtain ⟨c2, blm_100, d2⟩ := d2 g M g_of_lefschetz_and_symmetric_operators r R hR hg hr hM
  obtain ⟨cp, bp, dp⟩ := correspondence_growth_induction h0 wt E.b.2.2.2.2.2 M0 (Dvd.dvd.trans (by norm_num) l.1) ((hR.E 71).exists_ring_maps_with_nilpotent_images _)
    ((PolynomialMatrix_4.exists_alg_hom_of_relations _ hM).trans u0) ((PolynomialMatrix_4.up blm_100).trans u0) (fun a ha => (arithmetic_analytic_parametrization_base_change a ha).trans u0)
    (fun a ha => ⟨correspondence_growth_transfer (ih a ha (ha.le.trans hg) fun x y => lv x (y.trans ha.le)) le_rfl
      (PolynomialMatrix_4.refinement_mono_left (by omega) _), (g_of_lefschetz_and_symmetric_operators a ha.le).elim fun _ x => x.elim fun _ y => y.exists_independent_descent⟩) d2
  obtain ⟨valuation_det_le_of_span, map_polynomial_family_comp, norm_leading_coeff_mul_le⟩ := norm_leading_coeff_mul_le
  obtain ⟨cd, norm_sq_mul_pow_le_sum_of_squares, pow_100⟩ := pow_100 g M l r R hR hg hr hM (lv g le_rfl).2
  obtain ⟨c1, evr_100, d1⟩ := d1 g r R hR hg hr
  obtain ⟨q, normalized_inverse_data_of_eval, hq⟩ : ∃ q ≤ PolynomialMatrix_4.E 71 R, Fintype.card (is_admissible_complex_matrix g r M) ^ 2 ≤ q := ⟨_, le_rfl, arithmetic_analytic_parametrization_base_change g le_rfl⟩
  replace map_polynomial_family_comp := map_polynomial_family_comp.trans u1
  replace norm_sq_mul_pow_le_sum_of_squares := (PolynomialMatrix_4.up norm_sq_mul_pow_le_sum_of_squares).trans u1
  replace evr_100 := (PolynomialMatrix_4.up evr_100).trans u1
  replace normalized_inverse_data_of_eval := normalized_inverse_data_of_eval.trans u1
  have p1 := ((labeled_family_agreement.const q).add labeled_family_agreement.tendsto_of_flat_valuation_transfer).mul labeled_family_agreement.analytic_at_matrix_of
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := ((((p1.pow valuation_det_le_of_span).add (p1.pow cd)).add (((p1.pow cd).add labeled_family_agreement.analytic_at_matrix_of).pow cp)).add
    (p1.add (((p1.pow cd).add labeled_family_agreement.exists_rescaled_parameter_bounds).pow c1))).differential_elimination_bound (PolynomialMatrix_4.le_refinement_of_growth_bound (((hR.E 71).exists_ring_maps_with_nilpotent_images (198 * g)).exists_ring_maps_with_nilpotent_images 99) (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  rw [PolynomialMatrix_4.map_polynomial_map, PolynomialMatrix_4.map_polynomial_map, show 99 + 99 + 198 * g = 198 * (g + 1) by ring] at eval_eq_zero_of_aeval_eq_zero_of_indep
  clear map_polynomial_family_comp norm_sq_mul_pow_le_sum_of_squares evr_100 normalized_inverse_data_of_eval bp blm_100 u1 u0 arithmetic_analytic_parametrization_base_change
  refine ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, fun A A2 => ?_⟩
  replace eval_eq_zero_of_aeval_eq_zero_of_indep := fun x y B => PolynomialMatrix_4.add_le_of_power_bounds (j := 27 + 2) (x := x) (A := A) (y := y) (B := B) ((hR.E 71).exists_ring_maps_with_nilpotent_images _) (PolynomialMatrix_4.term_le_fibre_bound _ _) eval_eq_zero_of_aeval_eq_zero_of_indep
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have root_pairing_trichotomy_2 : 2 ≤ ((q : ℝ) + 1) * A := A2.trans (le_mul_of_one_le_left (zero_le_two.trans A2) (le_add_of_nonneg_left q0))
  have singleton_height_bound_iff : 0 ≤ (((q : ℝ) + 1) * A) ^ valuation_det_le_of_span := by positivity
  have polynomial_differentiation_condition_1 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have is_adjoint_weight_basis : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have polynomial_differential_condition_15 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1 := by positivity
  replace eval_eq_zero_of_aeval_eq_zero_of_indep := fun B => eval_eq_zero_of_aeval_eq_zero_of_indep (((q : ℝ) + 1) * A) _ B (by linarith) (by linarith) ((Nat.floor_le polynomial_differential_condition_15).trans (by linarith))
  obtain ⟨B, add_le_of_power_bounds, norm_leading_coeff_mul_le⟩ := norm_leading_coeff_mul_le _ root_pairing_trichotomy_2
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, eval_eq_zero_of_aeval_eq_zero_of_indep B add_le_of_power_bounds, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  clear eval_eq_zero_of_aeval_eq_zero_of_indep add_le_of_power_bounds
  have frame_residual := ht_nonneg_of_number_field y
  rcases pow_100 _ root_pairing_trichotomy_2 T' k y' hT' with w | bounded_complexity_of_uniform_implication
  · have key : ∀ Q : ValuationSubring ℂ → Prop, DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧
        witt_lift_valuation_level_condition M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ valuation_det_le_of_span) →
        DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      differential_height_of_local (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => differential_height_data_mono (differential_height_of_cover wt h w fun O _ x =>
        (em (witt_lift_valuation_level_condition M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (conjugate_coordinate_estimate h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans root_pairing_trichotomy_2)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := norm_leading_coeff_mul_le 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => differential_height_data_mono (key (fun _ => True) (differential_height_data_mono h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => bounded_lift_relation_mono h (by linarith),
      r2.imp (key _) fun h => bounded_period_mono h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (witt_coordinate_bound_mono bounded_complexity_of_uniform_implication (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => differential_height_data_mono h (fun _ x => x.1) ?_) fun h => bounded_lift_relation_mono h (by linarith),
      .inr (bounded_period_mono (d1 _ 𝔲 hu T' hT'.1 bounded_complexity_of_uniform_implication) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left frame_residual (by linarith : 0 < A) (le_add_of_nonneg_left polynomial_differentiation_condition_1)
    linarith
end is_admissible_matrix.PointedDifferentialAlgebra
end
