import P.NormKroneckerEqMul_M42580
import P.AdmissibilityOfSiegelCoordinates_M37134
import P.ExistsBoundedHomogeneousReduction_M91584
import P.SumEqSingleOfEqNeutral_M32620
import P.NormKroneckerEqMul_M18682
import P.NaturalScalarFamilyCondition_M31695

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.subfield_descent
open SiegelGeometry Matrix MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le refinement_succ_eq_mul growth_succ_1 exp_iterate_add bound_mono_right exp_bound_mono le_expansion exists_alg_hom_of_relations valuation_comparison_of_relations)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem refinement_le_ack (k x : ℕ) : exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, refinement_succ_eq_mul, pow_add]
    have h1 : 2 ^ exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ exists_ring_maps_with_nilpotent_images k x = z at h1 ⊢
    omega
theorem iterate_le_ackermann_2 (x k : ℕ) : E k x ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 x).le
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, growth_succ_1]
    refine (refinement_le_ack _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega
theorem exists_exponential_counting_parameters {R c x M D μ ω : ℕ} {H : ℝ} (h0 : 0 ≤ H) (maximal_valuation_difference : 1 ≤ R) (hμ : μ ≤ R) (hM : M ≤ R)
    (hω : (ω : ℝ) ≤ (D + μ * H + 2) ^ c) (hx : 2 * ((R + 1) * c) + 2 * R ≤ x) :
    (ω : ℝ) ≤ (D + H + 2) ^ x ∧ ((ω * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x ∧ ((M ^ 2 * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x := by
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have y2 : (2 : ℝ) ≤ D + H + 2 := by linarith
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast maximal_valuation_difference
  have m1 : (μ : ℝ) ≤ R := by exact_mod_cast hμ
  have dot_product_singleton_words : (M : ℝ) ≤ R := by exact_mod_cast hM
  have a : D + μ * H + 2 ≤ R * (D + H + 2) := by nlinarith [mul_le_mul_of_nonneg_right m1 h0]
  have a0 : 0 ≤ D + μ * H + 2 := by positivity
  generalize D + H + 2 = y at *
  have b : (R : ℝ) ≤ y ^ R := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two y2 R)
  have mixed_anticommutator_eq_scaled_delta : (1 : ℝ) ≤ y := by linarith
  have w : (ω : ℝ) ≤ y ^ ((R + 1) * c) := by
    rw [pow_mul, pow_succ]
    exact hω.trans (pow_le_pow_left₀ a0 (a.trans (mul_le_mul_of_nonneg_right b (by linarith))) c)
  refine ⟨w.trans (pow_le_pow_right₀ mixed_anticommutator_eq_scaled_delta (by omega)), ?_, ?_⟩ <;> push_cast
  · refine (mul_le_mul w w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ mixed_anticommutator_eq_scaled_delta (by omega)
  · refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (dot_product_singleton_words.trans b) 2) w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ mixed_anticommutator_eq_scaled_delta (by omega)
theorem dimension_and_monomial_count_le {x g r M δ n : ℕ} (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (h1 : g ≤ x) (h2 : r ≤ x) (h3 : M ≤ x) (h4 : δ ≤ x)
    (h : n ≤ (r * r + 1) * M ^ (g + g)) : n ≤ E 1 x ∧ (δ + 1) ^ n ≤ E 1 x ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ E 1 x := by
  have c1 : Le 3 x (r * r + 1) := Le.add (j := 2) (Le.mul (j := 1) (Le.measure_singleton_eq_zero h2) (Le.measure_singleton_eq_zero h2)) Le.exists_exponential_counting_parameters
  have c2 : Le 3 x (M ^ (g + g)) := Le.pow (j := 1) (Le.measure_singleton_eq_zero h3) (Le.add (j := 0) (Le.measure_singleton_eq_zero h1) (Le.measure_singleton_eq_zero h1))
  have cn : Le 4 x n := Le.hei_100 h (Le.mul c1 c2)
  have cp : Le 6 x ((δ + 1) ^ n) := Le.pow (j := 4) (Le.add (j := 3) (Le.measure_singleton_eq_zero h4) Le.exists_exponential_counting_parameters) cn
  have cartier_operator_of_perfect_field : Le 7 x ((δ + 1) ^ n * (δ + 1) ^ n) := Le.mul cp cp
  exact ⟨valuation_comparison_of_relations uniform_arithmetic_bounds (Le.mono cn), valuation_comparison_of_relations uniform_arithmetic_bounds (Le.mono cp), valuation_comparison_of_relations uniform_arithmetic_bounds (Le.mono cartier_operator_of_perfect_field)⟩
theorem eval_two_scale_of_homogeneous {R c : ℕ} (eval_eq_zero_of_aeval_eq_zero_of_indep : ContainsSpecialLinear_1 c) (h : R ≤ c) : 2 * ((R + 1) * c) + 2 * R ≤ E 1 c := by
  have c1 : Le 3 c (2 * ((R + 1) * c)) :=
    Le.mul (j := 2) Le.exists_exponential_counting_parameters (Le.mul (j := 1) (Le.add (j := 0) (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero le_rfl))
  have c2 : Le 3 c (2 * R) := Le.mul (j := 2) Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero h)
  exact valuation_comparison_of_relations eval_eq_zero_of_aeval_eq_zero_of_indep (Le.mono (Le.add c1 c2))
theorem eval_weighted_homogeneous_scale {g r M δ n : ℕ} (bM : ContainsSpecialLinear_1 M) (h : n ≤ (r * r + 1) * M ^ (g + g)) : ∃ R, ContainsSpecialLinear_1 R ∧ M + g + r + δ ≤ R ∧
    E 95 M ≤ R ∧ n ≤ R ∧ (δ + 1) ^ n ≤ R ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ R ∧
    2 * ((R + 1) * E (600 * ((g + r) ^ 2 + 3)) R) + 2 * R ≤ exists_polynomial_gl_curve_of_nilpotent g r M δ := by
  have e : M + g + r + δ + 2 * (1 + 600 * ((g + r) ^ 2 + 3) + 95) ≤ M + δ + 1500 * (g + r + 2) ^ 2 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = M + g + r + δ := ⟨_, rfl⟩
  rw [← hx] at e ⊢
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 x := bM.mono (by omega)
  obtain ⟨a, b, c⟩ := dimension_and_monomial_count_le uniform_arithmetic_bounds (δ := δ) (by omega) (by omega) (by omega) (by omega) h
  have u : E 1 x ≤ E 95 x := exp_bound_mono (by norm_num) x
  refine ⟨E 95 x, uniform_arithmetic_bounds.E 95, le_expansion 95 x, bound_mono_right 95 (by omega), a.trans u, b.trans u, c.trans u,
    (eval_two_scale_of_homogeneous ((uniform_arithmetic_bounds.E 95).E _) (le_expansion _ _)).trans ?_⟩
  rw [exp_iterate_add, exp_iterate_add]
  exact (iterate_le_ackermann_2 _ _).trans (ack_le_ack le_rfl e)
theorem domain_pair_congr {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.Closed_1 X 𝓕 = F.Closed_1 X 𝓕') (is_subalgebra_orbit_image : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image = F.domain_pair_condition X 𝓕' is_subalgebra_orbit_image := by
  have a : F.matrix_domain_condition X 𝓕 = F.matrix_domain_condition X 𝓕' := by unfold F.matrix_domain_condition; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.exists_convex_interpolation_data; rw [a]
  exact ⟨b, by unfold F.domain_pair_condition F.local_derivation_defect; rw [a, b]⟩
theorem recover_coordinates_by_evaluation {g r : ℕ} (M : ℕ) (T : WittCoordinateLift (g + r)) : hermitian_pairing_eq_twice_norm_sq M T = is_admissible_matrix.co M (is_admissible_matrix.subfield_descent.scaled_from_cols_weight_le (M : ℚ)⁻¹ T) := by
  have : ∀ i : Fin (g + r), is_admissible_matrix.subfield_descent.max_le_norm_shift_add g (M : ℚ)⁻¹ i = Fin.addCases (fun _ => 1) (fun _ => (M : ℂ)⁻¹) i := fun i => by
    induction i using Fin.addCases <;> simp [is_admissible_matrix.subfield_descent.max_le_norm_shift_add]
  simp only [hermitian_pairing_eq_twice_norm_sq, is_admissible_matrix.subfield_descent.scaled_from_cols_weight_le, this]
theorem card_admissible_matrix_le (g r M : ℕ) : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)
theorem exists_vanishing_polynomial {A ι : Type} {x : A → ι → ℂ} {𝒲 : Set (Set A)} (f : 𝒲.Finite) {ω : ℕ} (c : 𝒲.ncard ≤ ω)
    (h : ∀ W ∈ 𝒲, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ ω P ∧ ∀ p ∈ W, eval (x p) P = 0) :
    ∃ (e : ℕ) (P : MvPolynomial ι ℂ), e ≤ ω * ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ p ∈ ⋃₀ 𝒲, eval (x p) P = 0 := by
  have := f.fintype
  choose P p1 p2 projection_eq_of_bracket_eq_zero using fun W : 𝒲 => h W W.2
  choose k shifted_commutator_sandwich_eq_zero mul_106 using fun W => (p2 W).1
  refine ⟨∑ W, k W, ∏ W, P W, (Finset.sum_le_card_nsmul _ _ ω fun W _ => shifted_commutator_sandwich_eq_zero W).trans (Nat.mul_le_mul_right _ ?_),
    Finset.prod_ne_zero_iff.2 fun W _ => p1 W, IsHomogeneous.prod _ _ _ fun W _ => mul_106 W, fun p ⟨W, a, b⟩ => ?_⟩
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨W, a⟩) (projection_eq_of_bracket_eq_zero _ p b)

def special_locus_height_condition : Prop := ∀ g M, Ari_100 6 g M → ∀ r 𝔲 (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲),
  F.Spec (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) D.θ D.is_subalgebra_orbit_image D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily (ex (1 / (2 * M ^ 2)))
end differentiable_function_integral_estimate.subfield_descent
namespace is_admissible_matrix.subfield_descent
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate differentiable_function_integral_estimate.subfield_descent
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le exp_iterate_add bound_mono_right exp_bound_mono le_expansion exists_alg_hom_of_relations valuation_comparison_of_relations)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem theta_level_transform_bound (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {g r M ω : ℕ} (hM : 0 < M) (Γ : Subgroup (GermExpressionBound (g + r))) {𝔥 : Lie (g + r)}
    {T : WittCoordinateLift (g + r)} (a : SmallRangeSequence 𝔥 T) (z : PolynomialExpressionBound 𝔥 ω) {x : ℝ} (hx : ((M ^ 2 * ω : ℕ) : ℝ) ≤ x) :
    subgroup_growth_condition_1 Γ x (exists_bounded_galois_extension (witt_lift_equivalence Γ) (scaled_from_cols_weight_le (M : ℚ) '' analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) := by
  have H : WeightedAutomorphyFactor := ⟨G.f.matrix_nondegenerate, G.f.binary_map_property_1, l.scalar_field_condition, l.group_field_condition, l.continuous_group_condition, l.analytic_matrix_condition_20⟩
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨δ, p, z⟩ := z
  obtain ⟨𝔨, c⟩ := exists_rational_local_matrix_data G δ 𝔥
  obtain ⟨-, a1, tez_100, -⟩ := (transfer_lie_bounds G l p c).2.2 T a.1
  obtain ⟨γ₀, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant (admissible_inv l p)
  obtain ⟨γ, e, -⟩ := H.lift M d
  obtain ⟨x1, deformed_anticommutator, -, -, cubic_parameter_bound⟩ := (l.matrix_module_condition_1 g r r ((M : ℚ) • 1)).1 _ (a1 a).1
  obtain ⟨delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds, -⟩ := cubic_parameter_bound 𝔨 ((a1 a).exists_spanning_field_generators l)
  have a2 : SmallRangeSequence (exi_101 ((M : ℚ) • 1 : IteratedIdealBounds r ℚ) 𝔨) _ := ((l.module_condition_1 g r).2.2 _ x1).1.up
    (deformed_anticommutator.le.trans (LieSubalgebra.lieSpan_mono fun _ ⟨c, a', v, S, s, t⟩ => ⟨c, a', v, S, (a1 a).transform_subobject_le_lie l s, t⟩)) delta_le_initial_mul_pow_two.2.1
  refine ⟨γ, exi_101 ((M : ℚ) • 1 : IteratedIdealBounds r ℚ) 𝔨, e.admissible_on_group, congrArg _ ?_, fun A hA => Submodule.span_mono ?_
    (bounded_integral_matrix_representatives l.scalar_field_condition l.matrix_module_condition_1 (ω := ω) hM (a1 a).2.1 (fun B hB => ?_) A hA)⟩
  · rw [← (((l.module_condition_1 g r).2.2 _ x1).2.2.1 _ a2).2, ← differential_criterion_of_chordal_bounds, ← tez_100, Set.image_image, Set.image_image]
    refine Set.image_congr fun y hy => ?_
    have m := matrix_action_mem_of_maps_le G l p hy.1
    have := H.matrix_relation_of_modular_compatibility hM d e (H.scalar_pullback_properties (M : ℚ) m).1
    rw [scale_inverse_cancel (inv_mul_cancel₀ n), inverse_action_action G l p hy.1] at this
    rw [← (H.scalar_pullback_properties (M : ℚ) m).2.2.2.1]
    exact (congrArg (scaled_from_cols_weight_le (M : ℚ)) this.symm).trans (scale_inverse_cancel (mul_inv_cancel₀ n) _)
  · rintro B ⟨evr_100, Z, blm_100, def_100⟩
    exact ⟨evr_100, Z, blm_100, fun i j => le_trans (by exact_mod_cast def_100 i j) hx⟩
  · have u : IsUnit (exists_derivation_over_algebraic_extension δ.1).det := period_coordinate_list.is_unit_det_of_group_condition ((l.group_field_condition g r).2.2.1 δ p).1
    have hA := z ((c _).2 (by rwa [period_coordinate_list.conjugation_inverse_cancel u]))
    rw [← period_coordinate_list.conjugation_inverse_cancel u B]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight ℚ (exists_derivation_over_algebraic_extension δ.1)⁻¹).comp
      (LinearMap.mulLeft ℚ (exists_derivation_over_algebraic_extension δ.1)))).1 (Submodule.span_le.2 ?_ hA)
    rintro A ⟨y, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩
    exact Submodule.mem_comap.2 <| Submodule.subset_span ⟨(c A).1 y, Z, by rw [determinant_product_equations_of_fintype, inverse_matrix_mul_self]; rfl, map_zeta_ratio_inv_action⟩

theorem theta_coordinate_height_estimate (z : square_corner_polynomial_hypothesis_1) {g r M : ℕ} (lv : Ari_100 9 g M) (D : dist_le_of_observable_family_close g r M ⊥) (e : Fin D.n ≃ is_admissible_complex_matrix g r M)
    (d1 : ∀ i, (D.α i).degree = 1) (d2 : ∀ T i, D.θ T i = co M T (e i)) {δ Dg : ℕ} {HeightAxioms : ℝ} (h0 : 0 ≤ HeightAxioms)
    {K : IntermediateField ℚ ℂ} [NumberField K] {𝒢 : Set (MvPolynomial (is_admissible_complex_matrix g r M) K)} (shifted_commutator_sandwich_eq_zero : Module.finrank ℚ K ≤ Dg)
    (mul_106 : ∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ HeightAxioms * Module.finrank ℚ K)
    {Z : Set (WittCoordinateLift (g + r))} (eZ : Z = {T ∈ theta_coordinate_value_pow_four_transform g r | ∀ P ∈ 𝒢, aeval (co M T) P = 0}) : ∃ ω : ℕ,
    ((ω : ℝ) ≤ (Dg + HeightAxioms + 2) ^ exists_polynomial_gl_curve_of_nilpotent g r M δ ∧ ((ω * ω : ℕ) : ℝ) ≤ (Dg + HeightAxioms + 2) ^ exists_polynomial_gl_curve_of_nilpotent g r M δ ∧
      ((M ^ 2 * ω : ℕ) : ℝ) ≤ (Dg + HeightAxioms + 2) ^ exists_polynomial_gl_curve_of_nilpotent g r M δ) ∧ {W | F.domain_pair_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family D.is_subalgebra_orbit_image Z W}.Finite ∧
    {W | F.domain_pair_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family D.is_subalgebra_orbit_image Z W}.ncard ≤ ω ∧ ∀ W, F.domain_pair_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family D.is_subalgebra_orbit_image Z W →
      theta_family_bound (co M) (F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family W) ω W ∧ ∃ S, IsLeast {S | D.is_subalgebra_orbit_image S ∧ W ⊆ S} S ∧ D.BoundedCoefficientFamily S ω := by
  classical
  have hM := lv.1
  obtain ⟨R, h_loc_15100, xR, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, hx⟩ := eval_weighted_homogeneous_scale (δ := δ) lv.indexed_integral_expression
    (((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).le.trans (card_admissible_matrix_le g r M))
  have maximal_valuation_difference : 1 ≤ R := by omega
  obtain ⟨μ, m1, a, 𝒢', dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := exists_bounded_homogeneous_reduction e 𝒢 (fun P h => (mul_106 P h).1) (R := R) (by omega) map_ring_bifiltration_exp_mul_exp
  obtain ⟨ω, wei_121, tez_100, twm_100, analytic_tensor_entry⟩ := z g M lv r ⊥ D R ⟨⟨f1, by omega⟩, f2, fun i => (d1 i).le.trans maximal_valuation_difference, bot_le⟩ μ (m1.trans lie_bracket_matrix_intertwine)
    𝒢' dot_product_singleton_words (fun i => algebraMap K ℂ (a i)) Dg (μ * HeightAxioms) ⟨K, inferInstance, a, shifted_commutator_sandwich_eq_zero, fun _ => rfl, by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      rw [galois_equivariant_correspondence_growth.ht, div_le_iff₀ this, mul_assoc]
      refine (Finset.sum_le_card_nsmul _ _ (HeightAxioms * Module.finrank ℚ K) fun i _ => ?_).trans (by simp)
      obtain ⟨P, p1, m, p2⟩ := ad_cube_apply_eq_ad_apply i
      rw [p2]; exact (mul_106 P p1).2 m⟩
  have nn := exists_exponential_counting_parameters (M := M) h0 maximal_valuation_difference (m1.trans lie_bracket_matrix_intertwine) (by omega) wei_121 hx
  have upper_half_plane_twist : EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢' (fun i => algebraMap K ℂ (a i)) = Z :=
    eZ ▸ Set.ext fun T => and_congr_right fun t => by rw [funext (d2 T), number_field_polynomial_data_2]
  rw [upper_half_plane_twist] at tez_100 twm_100 analytic_tensor_entry
  refine ⟨ω, nn, tez_100, twm_100, fun W o => ⟨fun c => ?_, (analytic_tensor_entry W o).2⟩⟩
  obtain ⟨P, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := (analytic_tensor_entry W o).1 (e.symm ∘ c)
  refine ⟨P, mixed_anticommutator_eq_scaled_delta, y2, fun T t => ?_⟩
  convert h_le_4472 T t; ext i; simp [d2]
theorem aeval_eq_zero_of_homogeneous_relation {κ K : Type} [Field K] [Algebra K ℂ] {P : MvPolynomial κ K} {j : ℕ} (h : P.IsHomogeneous j)
    {x y : κ → ℂ} (e : HomogeneousEliminationData x y) (z : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨s, -, rfl⟩ := e
  rw [aeval_def, ← eval_map] at z ⊢
  rw [homogeneous_ideal_vanishes_smul (h.map _), z, mul_zero]
theorem valuation_polynomial_estimate_of_field_hypotheses {g M : ℕ} (hM : 0 < M) (hd : norm_kronecker_eq_mul g ∣ M) : Ari_100 9 g M :=
  ⟨hM, (Nat.factorial_dvd_factorial ((iterate_le_ackermann_2 _ 9).trans (ack_le_ack le_rfl (by omega)))).trans hd⟩
end is_admissible_matrix.subfield_descent
