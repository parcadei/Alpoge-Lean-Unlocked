import P.GeneralTypeFiniteSupCondition_M36181
import P.Cone_M02956
import P.EventuallyLeOfSubmoduleLe_M42568
import P.NormKroneckerEqMul_M18682

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.PolynomialExpansion_5
open finite_scale_index Matrix finite_scale_index.L MvPolynomial PolynomialMethods.K PolynomialMethods.NumberFieldPolynomials_5 PolynomialMethods.PolynomialGrowth PolynomialMethods.AdjointGeneratingTriple.MultivariateSubstitution
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal FiniteRelationWitnesses HomogeneousEliminationData exists_derivation_over_algebraic_extension toR real_matrix_of_int number_field_evaluation_estimate exi_130)
open AdjointGeneratingTriple (EventuallyRingHom FilteredCoefficientConditions bounded_automorphy_mono_3)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff field_tower_polynomial_criterion)
attribute [local irreducible] PolynomialMethods.A
variable {g R : ℕ} {D : IsHypersurfacePresentation}
theorem scaled_matrix_product_expansion (associated_subspace_eq_span_orbit : finite_index_condition) {ρ π} (s : fib_100.hypersurface_coordinate_condition (g := g) D ρ π) (definable_vector_combination : ContainsSpecialLinear_1 R) (nR : D.n ≤ R) (directional_data_of_sequence : g ≤ R) (h1 : ∀ i, IteratedIdealBounds R (ρ (Pi.single i 1)))
    {τ} (m : τ ∈ exi_130 g) (c : FilteredCoefficientConditions D R (π τ)) : relation_witness_compatible τ (A 30 R) := by
  obtain ⟨⟨hy, cm⟩, al⟩ := c
  choose K shifted_commutator_sandwich_eq_zero using fun i => (s.2.2.1 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, e]⟩
  have mul_106 : ∀ i p q, |K i p q| ≤ R := fun i p q => by simpa [shifted_commutator_sandwich_eq_zero, exists_derivation_over_algebraic_extension] using (exists_bounded_annihilator_rat (h1 i p q)).2
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : A 12 R ≤ A 12 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (power_series_order_ideal g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact NumberFieldPolynomials_5.ad definable_vector_combination (polynomial_sum_range_bound directional_data_of_sequence) (polynomial_sum_range_bound directional_data_of_sequence)
  let U : Set (upper_half_plane_relation g ℤ) := {M | (∃ x ∈ D.subobject_of_weighted_submodule (π τ), exists_derivation_over_algebraic_extension M = ρ x) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have adjoint_commutator_estimate : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, e⟩, -⟩ M' ⟨⟨x', u', e'⟩, -⟩
    refine SiegelGeometry.finite_place_chordal_distance_properties.T.integral_matrix_transform_injective ?_
    rw [SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul, SiegelGeometry.finite_place_chordal_distance_properties.T.germ_value_mul, e, e', ← sub_eq_zero, ← s.2.2.2.1, mem_matrix_centralizer_iff.1 (fib_100.descends_to_subfield.mem_centralizer_iff_forall_mul_comm.1 cm u') x u, map_zero]
  have sp : SiegelGeometry.complex_of_rooted_direction_system τ ∈ Submodule.span ℝ ((fun M : upper_half_plane_relation g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : upper_half_plane_relation g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    rw [s.2.2.2.2.2 τ m]
    refine W.smul_mem _ ((mul_vec_mem_of_generators (W := W.comap (Fintype.linearCombination ℝ fun i => toR (ρ (Pi.single i 1))))).2 (fun x u => ?_)
      (small_range_sequence_of_det hy).2.2)
    have := fib_100.bounded_integral_flat_relation.algebraic_independent_of_adjoin_eq_top (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (ρ (Pi.single i 1))))
      (associated_subspace_eq_span_orbit D R _ definable_vector_combination nR al cm) (fun a u l => e ▸ Submodule.subset_span ⟨of fun p q => ∑ i, a i * K i p q, ⟨⟨_, u, by
        rw [pi_eq_sum_univ' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a), map_sum]
        ext p q
        simp only [map_smul, shifted_commutator_sandwich_eq_zero]
        simp [exists_derivation_over_algebraic_extension, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply]⟩, fun p q => (eventually_le_of_submodule_le fun i => abs_mul_le_nat_mul (l i) (mul_106 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination))⟩,
          Matrix.ext fun p q => by simp [Fintype.linearCombination_apply, Matrix.sum_apply, shifted_commutator_sandwich_eq_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, toR, exists_derivation_over_algebraic_extension, Rat.smul_def]⟩) u
    rw [Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [cartier_operator_of_perfect_field, Rat.cast_smul_eq_qsmul]
    exact this
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  exact ⟨m, U, fun M u => ⟨adjoint_commutator_estimate M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (SiegelGeometry.finite_place_chordal_distance_properties.T.real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int (adjoint_commutator_estimate M' u' M u)).trans (SiegelGeometry.finite_place_chordal_distance_properties.T.real_matrix_of_int_mul_3 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((eventually_le_of_submodule_le fun p => coordinate_span_le (coordinate_span_le (coordinate_span_le j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination)))⟩, sp⟩
theorem homogeneous_eval_mem_graded_piece_1 {κ : Type} {Λ k j} {s : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, (s · i) ∈ automorphic_forms_3 Λ k) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    (fun y => eval (s y) P) ∈ automorphic_forms_3 Λ (k * j) := ⟨RationalBoxApproximation.mv_polynomial_eval_mem (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((is_admissible_matrix.homogeneous_ideal_vanishes_smul p _ (s y)).trans (by rw [pow_mul]))⟩
theorem bounded_automorphy_transfer {σ τ : Type} [Fintype σ] [Fintype τ] {m : ℕ} (B : ContainsSpecialLinear_1 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l₁ : m ≤ R)
    (l' : Fintype.card (τ × (Fin m → σ)) ≤ R) {Z : (τ × (Fin m → σ) → ℂ) → Prop} (z : bounded_automorphy_condition R Z) :
    bounded_automorphy_condition (A 1 (A 1 (A 1 R))) fun p : (σ → ℂ) × (τ → ℂ) => Z fun i => p.2 i.1 * ∏ l, p.1 (i.2 l) := by
  have n := product_space_complexity_bound.le.trans l
  have q : GeneratedDegreeBound ℂ (A 1 (A 1 R)) fun (p : (σ → ℂ) × (τ → ℂ)) (i : τ × (Fin m → σ)) => p.2 i.1 * ∏ l, p.1 (i.2 l) := fun i => by
    refine ⟨X (Sum.inr (i.1.1, ())) * ∏ l, X (Sum.inl (i.1.2 l, ())), AckermannBounds_1.closed_projective_embedding_mono (AckermannBounds_1.zero_free_polydisc_mul_1 (polynomial_sum_range_bound n) (AckermannBounds_1.zero_free_polydisc_variable (P.exists_rescaled_parameter_bounds (exi_138 B)) _)
      (AckermannBounds_1.closed_projective_embedding_mono (AckermannBounds_1.polynomial_bounds_prod n ((Finset.card_fin m).trans_le l₁) fun _ _ => AckermannBounds_1.zero_free_polydisc_variable (P.exists_rescaled_parameter_bounds B) _) (AckermannBounds_1.special_linear_small_rank B)) (P.exists_rescaled_parameter_bounds (exi_138 B)))
        (AckermannBounds_1.special_linear_small_rank (exi_138 B)), fun p => ?_⟩
    simp only [ev, map_mul, map_prod, eval_X]
    rfl
  exact bounded_automorphy_mono_3 (P.expression_bound_comp (polynomial_sum_range_bound (polynomial_sum_range_bound n)) (polynomial_sum_range_bound (polynomial_sum_range_bound (ceil_div_identities.le.trans l'))) (P.exists_rescaled_parameter_bounds (exi_138 (exi_138 B))) q (bounded_automorphy_mono_3 z (polynomial_sum_range_bound (polynomial_sum_range_bound le_rfl)))) (AckermannBounds_1.special_linear_small_rank (exi_138 (exi_138 B)))
theorem exists_exponential_counting_parameters {F : ℕ → ℕ} (pol_113 : GradedFractionGenerators F) (definable_vector_combination : ContainsSpecialLinear_1 R) {σ : Type} [Fintype σ] {k i w r m : ℕ} (_ : k ≤ R) (_ : i ≤ R) (_ : w ≤ R)
    (c : Fintype.card σ ≤ R) (_ : r ≤ R) (_ : m ≤ R) : ∃ d, 1 + (k * i + w * (i * 1)) = d ∧ d ≤ F R ∧ (w + k) * d ≤ F R ∧
      Fintype.card σ + Fintype.card (Fin r) ≤ F R ∧ Fintype.card (Fin r × (Fin m → σ)) ≤ F R := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  generalize Fintype.card σ = c at *
  refine ⟨_, rfl, le_trans ?_ (pol_113.le R), le_trans ?_ (pol_113.le R), le_trans ?_ (pol_113.le R), le_trans ?_ (pol_113.le R)⟩ <;>
  repeat' first | exact polynomial_sum_range_bound ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination
theorem analytic_differential_of_polynomial_method (go : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (lv : finite_scale_index.F.CanonicalHeights_1) (ho : RationalBoxApproximation.analytic_differential_condition_7) (nu : RationalBoxApproximation.finite_fiber_closure) (cl : AdjointGeneratingTriple.polynomial_method_condition) : ArithmeticAlgebra.H.analytic_condition_of_derivative_continuity := by
  intro finite_index_property_of_heights _ _ associated_subspace_eq_span_orbit _ growth_field_condition_of_matrix_groups height_axioms_of_dependence_1 F S pol_113 nm exists_ring_realization_of_stabilizer val g D ρ π s M R h_loc_10482 projection_relations_vanish directional_data_of_sequence sd h1
  obtain ⟨⟨g_of_lefschetz_and_symmetric_operators, -⟩, hT⟩ := (go g M (h_loc_10482.mono (by decide) le_rfl)).pure
  have exists_uniform_length_of_degree_growth : Ari_100 M R := ⟨h_loc_10482.1, h_loc_10482.dvd_of_eval_norm_le (by norm_num) (PolynomialMatrix_4.exists_alg_hom_of_relations 8 (by omega)), g_of_lefschetz_and_symmetric_operators.le.1.trans projection_relations_vanish⟩
  obtain ⟨Λ, k, m, H, t, h_arg_6249, km, ht, H0, exists_diagonalizing_matrix⟩ := finite_index_property_of_heights g D ρ π s M _ R g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion exists_uniform_length_of_degree_growth.2.1 sd.1 directional_data_of_sequence exists_uniform_length_of_degree_growth.2.2 sd.2.1.1
  obtain ⟨rr, ⟨w, tez_100, ⟨𝒯, b, -⟩, wei_121, pair_eq_code_of_equality, -, full⟩, -⟩ := nm.nm D M R sd exists_uniform_length_of_degree_growth
  obtain ⟨e, e1, exists_rational_intertwiner_of_weight_vanishing⟩ := growth_field_condition_of_matrix_groups g M _ g_of_lefschetz_and_symmetric_operators hT
  replace val : AdjointGeneratingTriple.Val F D R ((S.C D).θ M) := val D M R sd exists_uniform_length_of_degree_growth
  generalize (S.C D).θ M = θ at *
  have Q := (exists_ring_realization_of_stabilizer D R sd).1
  have exi_119 := (field_tower_polynomial_criterion (D := D) exists_uniform_length_of_degree_growth.1 exists_uniform_length_of_degree_growth.2.1).1
  have group_action_of_lie_data : Λ.relIndex (D.norm_kronecker_eq_mul M) ≠ 0 := fun e => h_arg_6249.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right exi_119 e)
  have u := indicator_transform_le_smul pol_113
  have ist_101 := estimate_of_bounded_index pol_113 ((Subgroup.relIndex_le_of_le_right exi_119 h_arg_6249.2.1.ne').trans h_arg_6249.2.2)
  have shifted_commutator_sandwich_eq_zero := estimate_of_bounded_index pol_113 (le_self_add.trans km)
  have m1 := estimate_of_bounded_index pol_113 (le_add_self.trans km)
  have c1 : Fintype.card (FiniteRelationWitnesses g M) ≤ F R := (show _ = M ^ (2 * g) by simp [two_mul]).trans_le (g_of_lefschetz_and_symmetric_operators.le.2.trans (projection_relations_vanish.trans (u R)))
  obtain ⟨d, hd, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_exponential_counting_parameters pol_113 (sd.1.trans (u R)) shifted_commutator_sandwich_eq_zero ist_101 tez_100 c1 rr m1
  have mem_subfield_of_algebraic_sequence : F (F R) ≤ F^[4] R := (u _).trans (u _)
  have u0 : R ≤ F (F R) := (u _).trans (u _)
  have definable_vector_combination : ContainsSpecialLinear_1 (F^[4] R) := sd.1.trans (u0.trans mem_subfield_of_algebraic_sequence)
  have n0 : ∀ y ∈ D.X, (fun I : Fin m → FiniteRelationWitnesses g M => H y * ∏ l, number_field_evaluation_estimate M (t y) (I l)) ≠ 0 := fun y o z => by
    obtain ⟨j, P, eventually_eq_of_equal_invariants, p, n, -⟩ := exists_diagonalizing_matrix.homogeneous_dehomogenization_bound y o
    exact n (by simpa [z, eventually_eq_of_equal_invariants.ne'] using is_admissible_matrix.homogeneous_ideal_vanishes_smul p 0 0)
  have f1 : ∀ i : _ × (Fin m → FiniteRelationWitnesses g M), (fun y => θ y i.1 * (H y * ∏ l, number_field_evaluation_estimate M (t y) (i.2 l))) ∈ automorphic_forms_3 Λ (w + k) := fun i =>
    ⟨mul_mem (s := RationalBoxApproximation.dyadic_quadratic_valuation_bound D) (pair_eq_code_of_equality _).1 (exists_diagonalizing_matrix.exists_valuation_comparison_family.2.2.2.2 _).1, fun γ o y v => (congrArg₂ (· * ·) ((pair_eq_code_of_equality _).2 γ (exists_diagonalizing_matrix.exists_valuation_comparison_family.2.2.2.1.1 o) y v)
      ((exists_diagonalizing_matrix.exists_valuation_comparison_family.2.2.2.2 _).2 γ o y v)).trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩
  refine ⟨_, bounded_automorphy_mono_3 (bounded_automorphy_transfer (exi_138 (exi_138 definable_vector_combination)) (polynomial_sum_range_bound (polynomial_sum_range_bound (c2.trans mem_subfield_of_algebraic_sequence))) (polynomial_sum_range_bound (polynomial_sum_range_bound (m1.trans ((u _).trans mem_subfield_of_algebraic_sequence)))) (polynomial_sum_range_bound (polynomial_sum_range_bound (curve_point_vanishing_of_fiber_hypotheses.trans mem_subfield_of_algebraic_sequence)))
    (cl _ _ {y | FilteredCoefficientConditions D (F (F (F R))) y} (fun y i => θ y i.1 * (H y * ∏ l, number_field_evaluation_estimate M (t y) (i.2 l))) d (A 37 (F^[4] R)) (exi_138 definable_vector_combination) (polynomial_sum_range_bound (curve_point_vanishing_of_fiber_hypotheses.trans mem_subfield_of_algebraic_sequence))
      (polynomial_sum_range_bound (analytic_complexity_bound.trans mem_subfield_of_algebraic_sequence)) fun y c => ?_)) (differential_elimination_bound pol_113 (i := 4) (j := 41) (by rw [iterate_bound_add, iterate_bound_add, iterate_bound_add, iterate_bound_add])), ?_⟩
  · refine iterate_bound_add (j := 1) (k := 36) ▸ eventually_ring_hom_prod_mul (exi_138 definable_vector_combination) ((val _ (u0.trans (u _)) y c).mono (polynomial_sum_range_bound le_rfl)) ⟨n0 y c.1.1, ?_⟩
    obtain ⟨τ, o, rfl⟩ := s.2.2.2.2.1.2.2 c.1.1
    have z := u0.trans mem_subfield_of_algebraic_sequence
    obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, -, a, a0, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_rational_intertwiner_of_weight_vanishing _ _ (scaled_matrix_product_expansion associated_subspace_eq_span_orbit s definable_vector_combination (sd.2.1.1.trans z) (directional_data_of_sequence.trans z) (fun i => sq_le_sq_add_error (h1 i) z) o (c.mono (u _)))
    have v := exists_uniform_valuation_bound_of_is_algebraic (j := 31) definable_vector_combination (NumberFieldPolynomials_5.ad (j := 30) (b := 2) definable_vector_combination le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) (up (e1.trans (AdjointGeneratingTriple.monotone_bound 30 (projection_relations_vanish.trans z))))
    refine ⟨a ^ m / H (π τ), div_ne_zero (pow_ne_zero _ a0) (H0 _ c.1.1), fun I => ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ c.1.1), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact AckermannBounds_1.is_dependent_over_set_mono_1 (AckermannBounds_1.dependent_finset_prod_1 ((Finset.card_fin m).trans_le (polynomial_sum_range_bound (polynomial_sum_range_bound (m1.trans ((u _).trans mem_subfield_of_algebraic_sequence))))) fun l _ => height_axioms_of_dependence_1 _ K _ (exi_138 definable_vector_combination) shifted_commutator_sandwich_eq_zero.2.1
      (mul_106.trans v) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection (I l)).1 (W.IntegralLinearIndependence.mono (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _).2 (by exact_mod_cast v))) ((AckermannBounds_1.special_linear_small_rank (exi_138 (exi_138 definable_vector_combination))).trans_eq (by rw [iterate_bound_add, iterate_bound_add]))
  rintro τ o y p _ _ ⟨a, a0, rfl⟩ ⟨c, c0, rfl⟩
  have x := s.2.2.2.2.1.1 o
  have a1 := div_ne_zero (pow_ne_zero m a0) (H0 _ x)
  have v : ∀ I : Fin m → FiniteRelationWitnesses g M, ∏ l, (a • number_field_evaluation_estimate M τ) (I l) = a ^ m / H (π τ) * (H (π τ) * ∏ l, number_field_evaluation_estimate M (t (π τ)) (I l)) := fun I => by
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ x), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]; rfl
  simp only [v]
  refine ⟨fun h => ?_, fun ⟨γ, i, _, q, e⟩ j l P hP z => ?_⟩
  · obtain ⟨γ, i, r, tendsto_inv_pow_at_top_zero, e⟩ := adjoin_generator_comparison lv ho nu group_action_of_lie_data wei_121 one_pos n0 full (fun _ _ => ⟨1, fun _ _ => one_ne_zero, fun P q => by
      simpa using homogeneous_eval_mem_graded_piece_1 exists_diagonalizing_matrix.exists_valuation_comparison_family.2.2.2.2 q⟩) p (smul_ne_zero c0 (b.model.ne y p)) (smul_ne_zero a1 (n0 _ x))
        fun P q z => h _ hd.le P q fun y c => z y c.1.1
    obtain ⟨δ, j, _, rfl, e'⟩ := exists_diagonalizing_matrix.sep _ x _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv i p) ⟨r⁻¹ * _, mul_ne_zero (inv_ne_zero tendsto_inv_pow_at_top_zero) a1, by
      rw [mul_smul, e, inv_smul_smul₀ tendsto_inv_pow_at_top_zero]⟩
    obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ := (b.sep y p _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv i p)).2 ⟨γ, i, rfl⟩
    obtain ⟨r', r1, e''⟩ := (b.sep _ x _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv i p)).2 ⟨δ, j, e'⟩
    exact ((b.sep _ x y p).1 ⟨r⁻¹ * r', mul_ne_zero (inv_ne_zero tendsto_inv_pow_at_top_zero) r1, by rw [mul_smul, ← e'', e, inv_smul_smul₀ tendsto_inv_pow_at_top_zero]⟩).imp
      fun γ i => ⟨i.1, _, rfl, i.2⟩
  obtain ⟨r, -, e⟩ := (b.sep _ x y p).2 ⟨γ, i, q ▸ e⟩
  refine (congrArg (eval · P) (funext fun i => ?_)).trans ((is_admissible_matrix.homogeneous_ideal_vanishes_smul hP (c * r * (a ^ m / H (π τ))) _).trans (mul_eq_zero_of_right _
    (Q.torsion_vanishing_of_degree_bound _ u0 Λ _ ((Nat.mul_le_mul_left _ l).trans valuation_bound_of_zero_free_polydisc) _ (AdjointGeneratingTriple.signed_level_realization_mono h_arg_6249 ((estimate_of_bounded_index pol_113 le_rfl).trans (u _))) (filtered_section_one_iff.2 (homogeneous_eval_mem_graded_piece_1 f1 hP)) z _ x)))
  simp only [e, Pi.smul_apply, smul_eq_mul]
  ring
end PolynomialMethods.PolynomialExpansion_5
