import P.IntermediateFieldSpecializationPrincip_M36625
import P.StageBoundMono_M44305
import P.MatrixFinsuppOfValuationGrowth_M64681
import P.HomogeneousSystemOfIntegralExtension_M19001
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.ConjugateIntegralOrder
open finite_scale_index PeriodDomainRepresentation
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht homogeneous_of_coordinate_eq coordinate_estimates_map arithmetic_lie_lift)
open PolynomialMethods (is_dependent_over_set A ContainsSpecialLinear_1 mem_succ_of_bounded_iteration)
open is_admissible_matrix (labeled_family_agreement)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} {B : PeriodDomainRepresentation g}

theorem conjugate_order_of_coordinate_estimates {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {x' : κ' → ℂ} (h : x' ≠ 0) {d t}
    (a : differentiable_function_integral_estimate.ConjugateIntegralOrder (definable_coordinate_bounds fun i : κ × κ' => x i.1 * x' i.2) d t) : differentiable_function_integral_estimate.ConjugateIntegralOrder (definable_coordinate_bounds x) d t := by
  obtain ⟨j, t0⟩ := Function.ne_iff.1 h
  obtain ⟨k, _, y, hd, hy, hh⟩ := a
  exact ⟨k, _, fun i => y ((i.1, j), (i.2, j)), hd, fun i => (hy _).trans (mul_div_mul_right _ _ t0),
    le_trans (div_le_div_of_nonneg_right ((Finset.sum_map Finset.univ ⟨fun i : κ × κ => ((i.1, j), (i.2, j)), fun a b e =>
      Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)⟩ fun i => Height.logHeight₁ (y i)).ge.trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Height.zero_le_logHeight₁ _)) (Nat.cast_nonneg _)) hh⟩
theorem sup_coordinate_progression_bound (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (S : DerivationEmbeddingInvariance) (hu : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {p : B.P r} {T N N₁} (pm : p ∈ B.X r) (CompatibleLevelOperators : T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) p.1)
    (sz : is_admissible_matrix.PolynomialExpressionBound (is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ⊔ arithmetic_lie_lift ⊥ T) N) (power_growth_estimate_of_le_pow : B.E.bounded_witt_lifts (B.E.witt_lift_neighborhood (B.image_kernel_factorizations p)) N₁) : BoundedCoefficientFamily M (map_aeval_eq_zero_of_ker_le M 𝔲 p) (N + N₁) := by
  have e1 : B.image_kernel_factorizations (T, p.2) = B.image_kernel_factorizations p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.module_condition_1 g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le CompatibleLevelOperators
    exact congrArg (fun τ => fib_100.thi_100 B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.idempotent_glue_mul])
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (((local_approximation_bound.polynomial_atlas_of_valuation b.lv b.count_le_succ_height_mul_pi b.polynomial_continuity_2 b.lie_compatible_arithmetic_action b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.Ari_100.def_100 (S.C B.E)) rfl).2 _ (map_mem_base_domain pm)).2.2 _).1 power_growth_estimate_of_le_pow
  obtain ⟨tez_100, twm_100⟩ := normalizer_sup_subset a.l hu pm.1 CompatibleLevelOperators (is_admissible_matrix.galois_equivariant_correspondence_growth.witt_lift_le_arithmetic_lift a.l is_admissible_matrix.galois_equivariant_correspondence_growth.orthogonal_splitting_bot CompatibleLevelOperators.1).1 le_rfl
  have analytic_tensor_entry := ((b.polynomial_continuity_2 _ _ _ (finite_family_element.small_range_sequence_spec (b.count_le_succ_height_mul_pi _ _ _ (finite_family_element.small_range_sequence_spec u1)).2.2.2.2.1)).2.1 U (finite_family_element.small_range_sequence_spec u1)
    fun y m => ⟨m.1, finite_family_element.derivation_residue_set_mono_1 (sInf_le u1.2) m.2⟩).2 mem_subfield_of_algebraic_sequence.le
  refine ⟨(_, U), (T, p.2), ⟨tez_100, e1 ▸ u1⟩, ⟨is_admissible_matrix.homogeneous_bound_prod_pow sz (by omega), N₁, by omega, triple_sub_one_mul_eq_zero⟩, ?_⟩
  simp only [map_aeval_eq_zero_of_ker_le, analytic_sequence_of_auxiliary_hypotheses, witt_lie_lift, twm_100, analytic_tensor_entry, e1]
theorem exists_bounded_degree_containing_field (fl : PolynomialMethods.K.power_series_valuation_hypothesis) {R : ℕ} (b : ContainsSpecialLinear_1 R) (k : Equ_100) [NumberField k] : ∃ (K : Equ_100) (_ : NumberField K), k ≤ K ∧
    (∀ z, is_dependent_over_set R z → z ∈ K) ∧ finrank ℚ K ≤ finrank ℚ k * A 1 R := by
  obtain ⟨-, -, ζ, -, polynomial_index_of_pair, specialize_integer_variables, -, derivation_eq_on_transcendence_basis⟩ := fl R {z | is_dependent_over_set R z} b fun _ u => u
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : ℂ | is_dependent_over_set R z}) :=
    specialize_integer_variables ▸ IntermediateField.adjoin.finiteDimensional polynomial_index_of_pair.tower_top
  haveI := is_admissible_matrix.PointedDifferentialAlgebra.exists_extension_matrix_data (IntermediateField.adjoin ℚ {z : ℂ | is_dependent_over_set R z})
  exact ⟨k ⊔ _, is_admissible_matrix.PointedDifferentialAlgebra.exists_extension_matrix_data _, le_sup_left, fun z u => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ {z : ℂ | is_dependent_over_set R z} u),
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ derivation_eq_on_transcendence_basis.1)⟩
theorem exists_power_dominating_sum {b c e : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 b) (h : e ≤ b) (h' : c ≤ A 1 b) : ∃ n ≤ A 20 b, ∀ X : ℝ, 2 ≤ X →
    0 ≤ X ^ e + b * (X * c) ^ b ∧ X ^ e + b * (X * c) ^ b ≤ X ^ n :=
  have : b ≤ b := le_rfl
  ((labeled_family_agreement.analytic_at_matrix_of.pow e).add ((labeled_family_agreement.const b).mul ((labeled_family_agreement.analytic_at_matrix_of.mul (labeled_family_agreement.const c)).pow b))).differential_elimination_bound (by
    repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination)

theorem arithmetic_relation_of_height_hypotheses (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) (fl : PolynomialMethods.K.power_series_valuation_hypothesis) (X : is_admissible_matrix.complex_span_of_rational_vectors.Ext) (exists_congruent_lift_of_small_coordinates : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (lc : differentiable_function_integral_estimate.L.torus_lie_lift_expression_bound) : ArithmeticAlgebra.point_direction_relation ArithmeticAlgebra.field_automorphism_action_lift ArithmeticAlgebra.arithmetic_analytic_bound_of_theta_frame := by
  intro F S base_bound_of_witness mk g M lv i f R h p pm d t ar
  replace pm : p ∈ i.B.X i.r := pm
  have transfer_invariant_valuation_predicate := base_bound_of_witness.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have h_loc_15100 : 65536 ≤ R := h.2.1.1
  have bind_map_algebra_map : ContainsSpecialLinear_1 (F R) := h_loc_15100.trans (ArithmeticAlgebra.lt_growth_function transfer_invariant_valuation_predicate R).le
  have exi_119 : PolynomialMethods.Ari_100 3 R := ⟨three_pos, dvd_rfl, by omega⟩
  have n1 := i.𝒟.model.ne _ pm.1
  have power_growth_estimate_of_le_pow := ((S.C i.B.D).base M lv.1
    ((Nat.dvd_factorial three_pos (le_trans (by omega) (PolynomialMatrix_4.le_expansion 8 (g + 65536)))).trans lv.2)).1.model.ne _ pm.2
  obtain ⟨N, n, T, CompatibleLevelOperators, sz⟩ := differentiable_function_integral_estimate.L.matrix_finsupp_of_valuation_growth a.G a.l a.b X a.h0 exists_congruent_lift_of_small_coordinates lc g M
    ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono (by norm_num) _)).trans lv.2⟩ _ _ i.𝒟 R h.1 p.1 pm.1 d t (conjugate_order_of_coordinate_estimates power_growth_estimate_of_le_pow ar)
  obtain ⟨k, _, y, hd, hy, hh⟩ := ar
  obtain ⟨K, _, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_bounded_degree_containing_field fl bind_map_algebra_map k
  obtain ⟨h1, h2⟩ := coordinate_estimates_pair n1 power_growth_estimate_of_le_pow (P := (· ∈ k)) fun j => Set.mem_of_eq_of_mem (hy j).symm (y j).2
  obtain ⟨N₁, c1, c2⟩ := base_bound_of_witness.complex_of_rooted_direction_system _ _ 3 R h.2.2.2.1 (base_bound_of_witness.not_countable_image_ball _) exi_119 _ _ (map_mem_base_domain pm) (degree_bound_of_coordinates_mem K fun j => mem_adjoin_of_fixed a.G K fun σ s => by
    have q : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, definable_coordinate_bounds v i ∈ k) → HomogeneousEliminationData (fun i => σ (v i)) v := fun n u =>
      homogeneous_of_coordinate_eq (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (shifted_commutator_sandwich_eq_zero (u i))).symm.trans (map_div₀ σ _ _))
    obtain ⟨u, hu⟩ := mk g M lv i f R h σ (fun z u => s z (mul_106 z u)) p p ⟨pm, pm, homogeneous_elimination_prod_1 σ (q n1 h1) (q power_growth_estimate_of_le_pow h2)⟩
    exact (congrFun (coordinate_estimates_map (((S.C i.B.E).ex 3 σ three_pos dvd_rfl (s _ (mul_106 _ (base_bound_of_witness.nm.nm _ 3 R h.2.2.2.1 exi_119).ζ))).2 _ _ _ hu
      ((S.C i.B.E).wf _ _ _ _ hu).2.2.1)) j).symm)
  refine ⟨N + N₁, ?_, sup_coordinate_progression_bound a b S i.𝒟.symm pm CompatibleLevelOperators sz c2⟩
  obtain ⟨m, m1, dot_product_singleton_words⟩ := exists_power_dominating_sum bind_map_algebra_map ((ArithmeticAlgebra.exponential_bound_le_ackermann (k := 45) (by omega) (by omega)).trans
    ((ArithmeticAlgebra.stage_bound_mono_1 (m := 1) (n := 9) (by omega) R).trans (transfer_invariant_valuation_predicate.le R))) le_rfl
  have t0 : 0 ≤ t := (is_admissible_matrix.galois_equivariant_correspondence_growth.ht_nonneg_of_number_field y).trans hh
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have curve_point_vanishing_of_fiber_hypotheses : (N₁ : ℝ) ≤ F R * (d * A 1 (F R)) ^ F R := by
    exact_mod_cast c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (Nat.mul_le_mul_right _ hd)) _))
  have deformed_anticommutator : (2 : ℝ) ≤ d + t + 2 := le_add_of_nonneg_left (add_nonneg d0 t0)
  rw [Nat.cast_add]
  exact (add_le_add n (curve_point_vanishing_of_fiber_hypotheses.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right t0).trans (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)))).trans ((dot_product_singleton_words _ deformed_anticommutator).2.trans (pow_le_pow_right₀ (one_le_two.trans deformed_anticommutator) (m1.trans (PolynomialMethods.NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound transfer_invariant_valuation_predicate (by decide)))))
end ArithmeticMatrix.ConjugateIntegralOrder
