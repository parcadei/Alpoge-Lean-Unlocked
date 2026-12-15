module
public import P.NestedAevalEqMapEval_M13499
public import P.AevalAevalMapAlgebraMap_M21692
public import P.RatFuncDerivationSelf_M81223

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) {J : ℝ} (he : X.PrescribedLocalNorms J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)

structure LocalPolynomialReduction (c : s.σ.Γ) (e' : Fin (dimension_degree_bound s.σ.g d) → (X.place l hl).carrier_1)
    (G : (X.place l hl).constant_field[X][Y]) : Prop where
  coeff_mem : ∀ j i, algebraMap X.F X.L (((C.G c).coeff j).coeff i) ∈ (X.place l hl).reduction.W
  reduce_coeff_coeff : ∀ j i, (X.place l hl).reduction.constant_growth_data
    (algebraMap X.F X.exists_seq_lift_with_algebraic_extension (((C.G c).coeff j).coeff i)) = (G.coeff j).coeff i
  homogeneous_family_nonzero_chart : (X.place l hl).reduction.IntegralDifferentialBasis (algebraMap X.K X.L (C.x_coord c))
    fun j : Fin s.σ.eight_times_genus_sub_one => algebraMap X.K X.L (C.affine_y c) ^ (j : ℕ)
  isPrimitive : (X.place l hl).reduction.SeparatingIntegralElement (algebraMap X.K X.L (C.x_coord c))
  map_mem_reduction_ring : algebraMap X.K X.L (C.affine_y c) ∈ (X.place l hl).reduction.W
  reduction_map_eq : (X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (C.x_coord c)) = triple_invariant (monomial_triple e' (la c))
  residue_factorization_eq_1 : (X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (C.affine_y c)) = ternary_expression (monomial_triple e' (la c))
  reduction_eq_one : (X.place l hl).reduction.induced_real_valuation (algebraMap X.K X.L (C.regular_away_from_pole_criterion c)) = 1

include he

theorem eventual_prime_sum_estimate (c : s.σ.Γ) {e' : Fin (dimension_degree_bound s.σ.g d) → (X.place l hl).carrier_1}
    {G : (X.place l hl).constant_field[X][Y]}
    (lie_bracket_eq_zero_of_ne : ∀ a, e' a = (X.place l hl).reduction.exists_surjective_residue_map_1
      (algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4)))
    (hG : SmoothPlanePresentation (((4 : ℕ) : ℤ) • relative_derivation_at (X.place l hl).constant_field
      ((X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (X.place l hl).coord))) (monomial_triple e' (la c)) G) :
    C.LocalPolynomialReduction hl c e' G := by
  classical
  obtain rfl : e' = _ := funext lie_bracket_eq_zero_of_ne
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hlo_168 := (X.place l hl).good.point_transfer_of_ordered_family_iso
  obtain ⟨sp, commuting_matrix_polynomial_relation⟩ := hlo_168.exists_specialization_place
  have hD : rat_func_derivation X.F X.x (X.place l hl).coord ≠ 0 := ResidueFieldSpecialization.SeparatingIntegralElement.derivation_ne_zero_of_separating_element hx hz
  have h_loc_2874 : ∀ a, e a ∈ X.exists_etale_factorization_1 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have hme_113 : ∀ a, e a ∈ X.dis_101 l hl 4 := fun a => by
    rw [← he.valuation_eq_outside_set l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have h_le_6316 : ∀ a, algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.NormalizedSectionMembership X.F X.x (X.place l hl).coord 4 (e a) from hme_113 a).mem
  have h_mem_104 : ∀ i, monomial_triple e (la c) i ∈ X.exists_etale_factorization_1 4 := fun i => by
    simp only [monomial_triple, labelled_family_value]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (h_loc_2874 a) _
  set w : Fin 3 → X.K := fun i => monomial_triple e (la c) i / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4 with hw
  have h_loc_10311 : ∀ i, algebraMap X.K X.L (w i) =
      labelled_family_value (fun a => algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4)) (la c i) := fun i => by
    simp only [hw, monomial_triple, labelled_family_value, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_ne_zero_245 : ∀ i, algebraMap X.K X.L (w i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_loc_10311]; exact (ResidueFieldSpecialization.labelled_family_value_specialization h_le_6316 _).1
  have hsL : ∀ i, algebraMap X.K X.L (w i) ∈
      galois_double_theta_translate (((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (X.place l hl).coord)) := fun i => by
    have h := (ResidueFieldSpecialization.independent_ratio_mem_iff (k := X.exists_seq_lift_with_algebraic_extension) (L := X.L) hx
      (ResidueFieldSpecialization.SeparatingIntegralElement.transcendental_of_separating X.F hz) (n := 4)).2 (h_mem_104 i)
    exact h
  have hres : (fun i => (X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (w i))) =
      monomial_triple (fun a => (X.place l hl).reduction.exists_surjective_residue_map_1
        (algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4))) (la c) := funext fun i => by
    rw [h_loc_10311, (ResidueFieldSpecialization.labelled_family_value_specialization h_le_6316 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • relative_derivation_at (X.place l hl).constant_field
        ((X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, commuting_matrix_polynomial_relation.specialize_principal_divisor hlo_168 hz]
  have hc : SmoothPlanePresentation ((((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (w i))) G := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, h_loc_16179, hfr, h_loc_1835, hprim, wed_100⟩ := commuting_matrix_polynomial_relation.smooth_plane_presentation_reduction X.F hsL h_ne_zero_245 hc
  obtain ⟨-, -, hxr, hyr, -⟩ := commuting_matrix_polynomial_relation.specialization_triple_invariant hsL h_ne_zero_245 hc.toAnalyticGroupCoordinatesAtOne
  have hx1 : w 1 / w 0 = C.x_coord c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hy1 : w 2 / w 0 = C.affine_y c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hxL : triple_invariant (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.x_coord c) := by
    rw [← hx1, map_div₀]; rfl
  have hyL : ternary_expression (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.affine_y c) := by
    rw [← hy1, map_div₀]; rfl
  have h_loc_15256 := hG₀.energy_gap_le_perturbed_norm_sq
  rw [hxL, hyL] at h_loc_15256
  have h_loc_20699 := (show SmoothPlanePresentation _ _ _ from C.smooth_coordinates_of_affine_open c).energy_gap_le_perturbed_norm_sq
  rw [show triple_invariant (fun i => algebraMap X.K X.L (monomial_triple e (la c) i)) = algebraMap X.K X.L (C.x_coord c) from
      (map_div₀ _ _ _).symm,
    show ternary_expression (fun i => algebraMap X.K X.L (monomial_triple e (la c) i)) = algebraMap X.K X.L (C.affine_y c) from
      (map_div₀ _ _ _).symm] at h_loc_20699
  obtain rfl : G₀ = C.G c :=
    map_injective _ (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective) (h_loc_15256.plane_interpolation_bound h_loc_20699)
  have exists_weighted_homogeneous_monic_relation : (C.G c).natDegree = s.σ.eight_times_genus_sub_one := (C.smooth_coordinates_of_affine_open c).nat_degree_eq s.σ.two_le
  rw [exists_weighted_homogeneous_monic_relation, hx1, hy1] at hfr
  rw [hx1, hy1] at wed_100
  rw [hxL, hres] at hxr
  rw [hyL, hres] at hyr
  exact ⟨fun j i => (h_loc_16179 j i).1, fun j i => (h_loc_16179 j i).2, hfr, hx1 ▸ hprim, hy1 ▸ h_loc_1835, hxr, hyr, wed_100⟩

private theorem exists_local_polynomial_reduction :
    ∃ (e' : Fin (dimension_degree_bound s.σ.g d) → (X.place l hl).carrier_1) (G : (X.place l hl).constant_field[X][Y]),
      C.LocalPolynomialReduction hl (C.pair l).1 e' G := by
  obtain ⟨e', G, -, lie_bracket_eq_zero_of_ne, hG, -, -⟩ := C.exists_integral_tuple_of_valuation_bound l hl
  exact ⟨e', G, C.eventual_prime_sum_estimate he hl _ lie_bracket_eq_zero_of_ne hG⟩

theorem left_integral_valuation_presentation : (C.valuation_comparison_of_linear_forms (.inl (C.pair l).1)).IntegralValuationPresentation l
    ((X.place l hl).reduction.W.comap (algebraMap X.K X.L)) (C.affine_y (C.pair l).1) (C.G (C.pair l).1) := by
  obtain ⟨e', G, hr⟩ := C.exists_local_polynomial_reduction he hl
  have mat_106 : PlaneFunctionFieldPresentation (C.x_coord (C.pair l).1) (C.affine_y (C.pair l).1) (C.G (C.pair l).1) :=
    (C.smooth_coordinates_of_affine_open _).coordinate_data_of_field_condition
  have exists_weighted_homogeneous_monic_relation : (C.G (C.pair l).1).natDegree = s.σ.eight_times_genus_sub_one := (C.smooth_coordinates_of_affine_open _).nat_degree_eq s.σ.two_le
  have hfd : (C.valuation_comparison_of_linear_forms (.inl (C.pair l).1)).residue_degree_eq_finrank_of_surjective = s.σ.eight_times_genus_sub_one := mat_106.natDegree_eq.symm.trans exists_weighted_homogeneous_monic_relation
  refine ⟨mat_106, fun a ha => ?_, hr.isPrimitive.mem, hr.map_mem_reduction_ring, fun A hA hW j => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver a).2 ha
  · intro i
    have hA' : A.degree < s.σ.eight_times_genus_sub_one :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hfd ▸ hA)
    exact ((X.place l hl).liesOver _).1 ((hr.homogeneous_family_nonzero_chart.eval_mem_iff_coeffs_mem hA').1 hW j i)
  · rw [ValuationSubring.mem_comap, map_inv₀, ResidueFieldSpecialization.mem_iff_valuation_le_one, map_inv₀]
    change ((X.place l hl).reduction.induced_real_valuation (algebraMap X.K X.L (C.regular_away_from_pole_criterion (C.pair l).1)))⁻¹ ≤ 1
    rw [hr.reduction_eq_one, inv_one]

omit he in
private theorem plane_condition_aeval {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.plane_parametrization_condition y) (P : F[X][Y]) : η.plane_parametrization_condition (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact IsIntegral.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (IsIntegral.pow hy n)
    have h : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (Algebra.adjoin F {η.T}) K ⟨_, h⟩))

include hl in
theorem pair_coordinate_mem_place_subring :
    C.frame_pole_value (.inl (C.pair l).1) ∈ (C.valuation_comparison_of_linear_forms (.inl (C.pair l).1)).finite_place_subring l := by
  obtain ⟨e', G, hr⟩ := C.exists_local_polynomial_reduction he hl
  have hg := C.left_integral_valuation_presentation he hl
  refine hg.mem_finite_place_subring_iff (IsIntegral.pow (plane_condition_aeval (Frame.plane_parametrization_of_mem_place_subring hg.mem_finite_place_subring)
    _) _) ?_
  refine pow_mem ?_ _
  rw [ValuationSubring.mem_comap, ResidueFieldSpecialization.mem_iff_valuation_le_one]
  exact hr.reduction_eq_one.le

theorem scaled_chart_eq_coordinate (hT : FramePoleHypotheses) (k : ℕ) : (C.presentation_relation hT).exists_ball_differentiable_scaled_chart (X.exists_etale_factorization_1 k) k l = X.dis_101 l hl k := by
  obtain ⟨e', G, hr⟩ := C.exists_local_polynomial_reduction he hl
  have hc : (C.presentation_relation hT).number_field_extension_identity l = {.inl (C.pair l).1} := by simp [presentation_relation, hl]
  have hd := (C.normalized_derivation_mul_eq_one (.inl (C.pair l).1)).2
  have ha : rat_func_derivation X.F (C.x_coord (C.pair l).1) X.x = (rat_func_derivation X.F X.x (C.x_coord (C.pair l).1))⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  have wed_100 : (X.place l hl).reduction.induced_real_valuation
      (algebraMap X.K X.L (C.regular_away_from_pole_criterion (C.pair l).1 ^ (s.σ.eight_times_genus_sub_one * k))) = 1 := by
    rw [map_pow, map_pow, hr.reduction_eq_one, one_pow]
  ext u
  have hμ : (C.valuation_comparison_of_linear_forms (.inl (C.pair l).1)).triv k u =
      u / rat_func_derivation X.F X.x (C.x_coord (C.pair l).1) ^ k * C.regular_away_from_pole_criterion (C.pair l).1 ^ (s.σ.eight_times_genus_sub_one * k) := by
    change u * (C.frame_pole_value (.inl (C.pair l).1) * rat_func_derivation X.F (C.x_coord (C.pair l).1) X.x) ^ k = _
    rw [ha, frame_pole_value, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  rw [LocalFrameFamily.mem_chart_iff_triv_mem hc (C.left_integral_valuation_presentation he hl) (C.genus_height_bound_3 hT k)]
  change u ∈ X.exists_etale_factorization_1 k ∧ algebraMap X.K X.L ((C.valuation_comparison_of_linear_forms (.inl (C.pair l).1)).triv k u) ∈ (X.place l hl).reduction.W ↔
    (X.place l hl).reduction.NormalizedSectionMembership X.F X.x (X.place l hl).coord k u
  rw [ResidueFieldSpecialization.normalized_section_membership_congr X.transcendental (X.place l hl).isPrimitive hr.isPrimitive, hμ, ResidueFieldSpecialization.mem_iff_valuation_le_one, map_mul, map_mul, wed_100, mul_one,
    ← ResidueFieldSpecialization.mem_iff_valuation_le_one]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
