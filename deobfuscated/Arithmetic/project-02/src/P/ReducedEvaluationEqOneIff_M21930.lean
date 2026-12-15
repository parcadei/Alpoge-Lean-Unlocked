module
public import P.ExistsChartForParameterFiber_M39855
public import P.ValuationExponentPow_M25117
public import P.LocalProfileEqReduction_M71243

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial w_arith.scalar_extension_condition_1.prime_poly_ring
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K]
  [CharP K p] [CommRing A] [Algebra (prime_poly_ring p k) A] {σ : ValuativeRankOneBounds} {x : σ.ChartCoefficientIndex → prime_poly_ring p k}
  {M : LocalReductionData p k K A} {z : A}
  {β : PolynomialDegreeParameters σ} {y : β.RootVariable → prime_poly_ring p k}

open ValuativeRankOneBounds PolynomialDegreeParameters

namespace ValuativeRankOneBounds.AdaptedPolynomialRoot

omit [IsAlgClosed k] [Mie_100 k K] [CharP K p] in
theorem reduction_in_adapted_coordinates (M : LocalReductionData p k K A) (y : β.RootVariable → prime_poly_ring p k) :
    M.red (aeval M.coord (finite_family_polynomial y)) = aeval M.exists_valuation_adapted_coordinates (finite_family_polynomial (witt_to_projective_point y)) := by
  rw [M.residue_aeval_eq_aeval_map, ← finite_family_polynomial_map]

omit [Fact p.Prime] [IsAlgClosed k] [Mie_100 k K] [CharP K p] in
private theorem valuation_aeval_map_le_one {P : PadicComplexValuation k K} {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (valuation_algebra_map_le_one_3 P a) (pow_le_one' ht n)

variable (h : AdaptedPolynomialRoot x M z) (hy : PolynomialIdentityWitness y x)
include h

omit [CharP K p] in
private theorem reduce_chart_evaluation {c : σ.Γ} {P : PadicComplexValuation k K} (hc : (h.exists_chart_for_parameter_fiber c).Num_100 P) (s : σ.FilteredRationalSection) :
    P.1 (σ.section_value M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) s) =
      P.1 (M.red (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c s))) *
        WithZero.exp (((σ.wt s : ℤ) • relative_derivation_at k M.exists_valuation_adapted_coordinates) P) := by
  rw [h.finite_condition_of_core.value c s, h.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.affine_valuation_estimate ((h.integral_iff_local_conditions c P).1 hc),
    M.red_aeval_aeval, h.reduction_chart_x, h.reduction_chart_y, project_auxiliary_polynomial_transform]

omit [CharP K p] in
private theorem reduced_evaluation_eq_one_iff {c : σ.Γ} {P : PadicComplexValuation k K} (hc : (h.exists_chart_for_parameter_fiber c).Num_100 P) (s : σ.FilteredRationalSection) :
    P.1 (M.red (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c s))) = 1 ↔
      derivation_regular_at ((σ.wt s : ℤ) • relative_derivation_at k M.exists_valuation_adapted_coordinates)
        (σ.section_value M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) s) P := by
  rw [derivation_regular_at, h.reduce_chart_evaluation hc s]
  constructor
  · intro e
    rw [e, one_mul]
  · intro e
    exact (mul_eq_right₀ WithZero.exp_ne_zero).1 e

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] h in
private theorem witt_section_coefficient (c : σ.Γ) (j : Fin 3) :
    σ.section_value M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) (σ.s c j) =
      σ.chart_coordinate M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) c j := by
  change σ.bivariate_polynomial_value _ _ _ (σ.wt (σ.s c j)) _ = σ.bivariate_polynomial_value _ _ _ 4 _
  rw [σ.weight_eq_four]

omit [CharP K p] in
private theorem relative_derivation_regular {c : σ.Γ} {P : PadicComplexValuation k K} (hc : (h.exists_chart_for_parameter_fiber c).Num_100 P) (j : Fin 3) :
    P.1 (M.red (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 j)))) = 1 ↔
      derivation_regular_at (((4 : ℕ) : ℤ) • relative_derivation_at k M.exists_valuation_adapted_coordinates)
        (σ.chart_coordinate M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) σ.subfield_degree_condition_holds_1 j)
        P := by
  rw [h.reduced_evaluation_eq_one_iff hc, σ.weight_eq_four, witt_section_coefficient]

theorem coeff_mem_of_mem_span {P : PadicComplexValuation k K} (hP : P.1 M.exists_valuation_adapted_coordinates ≤ 1) : M.coord ∈ M.valuation_subalgebra (chart_coordinate_value x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.weighted_finset_estimate P
  have hA := h.finite_condition_of_core.toPolynomialReconstructionConditions
  have hex := ((hA.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).toAnalyticGroupCoordinatesAtOne.invariant_integral_iff_regular P).1
    (by rw [← x_coord, hA.inherited_polynomial_eq]; exact hP)
  have hmul := h.chart_coordinate_cross_identity c σ.subfield_degree_condition_holds_1
  rw [h.chart_coordinates_eq_1.1] at hmul
  exact LocalReductionData.mem_valuation_subalgebra_of_mul_unit (hc.binary_eval_mem_valuation_ring _) ((h.relative_derivation_regular hc 0).2 hex)
    (hc.binary_eval_mem_valuation_ring _) hmul

include hy

omit [CharP K p] in
theorem polynomial_coefficient_relation : β.DistinctSpecializationData M.exists_valuation_adapted_coordinates
    (σ.section_value M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)))
    (finite_family_polynomial (witt_to_projective_point y)) (fin_indexed_coefficient (witt_to_projective_point y)) :=
  (hy.map prime_polynomial_eval).polynomial_coefficient_relation h.finite_condition_of_core

theorem valuation_derivation_sub_scalar (i : Fin β.r) {P : PadicComplexValuation k K}
    (hP : P.1 (M.red (aeval M.coord (finite_family_polynomial y)) - algebraMap k K (prime_polynomial_eval (fin_indexed_coefficient y i))) < 1) :
    M.valuation_subring_derivation_condition (chart_coordinate_value x M.coord z) P
      (aeval M.coord (finite_family_polynomial y) - algebraMap (prime_poly_ring p k) A (fin_indexed_coefficient y i)) := by
  rw [reduction_in_adapted_coordinates] at hP
  obtain ⟨e, -, -, h_le_6318, h_le_6488, htop, hbot⟩ := (h.polynomial_coefficient_relation hy).derivation_estimate_of_squarefree P i hP
  obtain ⟨c, hc⟩ := h.weighted_finset_estimate P
  obtain ⟨κ, hκ, wed_100⟩ := h.exists_upper_triangular_factor c
  have hfac : (aeval M.coord (finite_family_polynomial y) - algebraMap (prime_poly_ring p k) A (fin_indexed_coefficient y i)) *
      aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (β.bot i e)) =
      aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (β.top i e)) *
        aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c β.eta) ^ (e.val + 1) := by
    obtain ⟨q, hq⟩ := hy.identities.factor i e
    have e0 := congrArg (aevalAeval M.coord z) hq
    rw [map_sub, map_mul (aevalAeval M.coord z) (padic_auxiliary_polynomial_1 x), h.aeval_eq_zero, zero_mul, sub_eq_zero] at e0
    simp only [map_mul, map_pow, wed_100, aevalAeval_C, map_sub, aeval_C, β.eq_zero_of_weight_gt_bound] at e0
    refine (hκ.pow (σ.wt (β.bot i e))).mul_right_cancel ?_
    rw [β.eq_zero_of_weight_gt_bound]
    linear_combination e0
  have hw := h.reduce_chart_evaluation hc β.eta
  have h_diff : M.red (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c β.eta)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hw
    exact h_le_6318 ((Valuation.zero_iff _).1 hw)
  have map_zeta_ratio : P.valuation_pow_degree_le_of_total_degree_le (M.red (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c β.eta))) ≤ 1 := by
    rw [P.valuation_eq_exp_neg_valuation_exponent h_le_6318, P.valuation_eq_exp_neg_valuation_exponent h_diff, ← WithZero.exp_add] at hw
    have := WithZero.exp_injective hw
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  exact LocalReductionData.valuation_derivation_of_nonzero_reduction hfac (hc.binary_eval_mem_valuation_ring _) ((h.reduced_evaluation_eq_one_iff hc _).2 hbot)
    (hc.binary_eval_mem_valuation_ring _) ((h.reduced_evaluation_eq_one_iff hc _).2 htop) (hc.binary_eval_mem_valuation_ring _) h_diff map_zeta_ratio

omit hy in
theorem valuation_derivation_family_eval (y : β.RootVariable → prime_poly_ring p k) {P : PadicComplexValuation k K} (hP : 1 < P.1 M.exists_valuation_adapted_coordinates) :
    M.valuation_subring_derivation_condition (chart_coordinate_value x M.coord z) P (aeval M.coord (finite_family_polynomial y)) := by
  have hA := h.finite_condition_of_core.toPolynomialReconstructionConditions
  obtain ⟨c, hc⟩ := h.weighted_finset_estimate P
  have hmul : M.coord * aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 0)) =
      aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 1)) := by
    have hm := h.chart_coordinate_cross_identity c σ.subfield_degree_condition_holds_1
    rwa [h.chart_coordinates_eq_1.1] at hm
  have hex := ((hA.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).toAnalyticGroupCoordinatesAtOne.free P).resolve_left fun e => (not_le.2 hP) (by
    rw [← hA.inherited_polynomial_eq]
    exact ((hA.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).toAnalyticGroupCoordinatesAtOne.invariant_integral_iff_regular P).2 e)
  have h1 := (h.relative_derivation_regular hc 1).2 hex
  have hN1 : IsUnit (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 1))) :=
    M.is_unit_of_red_ne_zero _ fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have huw : M.coord * (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 0)) *
      Ring.inverse (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 1)))) = 1 := by
    rw [← mul_assoc, hmul, Ring.mul_inverse_cancel _ hN1]
  have hw := LocalReductionData.mem_valuation_subalgebra_of_mul_unit (hc.binary_eval_mem_valuation_ring _) h1 (hc.binary_eval_mem_valuation_ring _)
    (u := aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 0)) *
      Ring.inverse (aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s σ.subfield_degree_condition_holds_1 1))))
    (by rw [mul_assoc, Ring.inverse_mul_cancel _ hN1, mul_one])
  have hrw := eq_inv_of_mul_eq_one_right (by rw [← map_mul, huw, map_one] : M.red M.coord * M.red _ = 1)
  have h_ne_zero_246 : M.exists_valuation_adapted_coordinates ≠ 0 := fun e => by simp [e] at hP
  refine LocalReductionData.valuation_derivation_aeval_monic huw hw ?_ (LocalReductionData.valuation_derivation_of_reduction hw ?_ ?_) (finite_family_polynomial_monic y)
  · rw [hrw, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hP
  · rw [hrw]
    exact inv_ne_zero h_ne_zero_246
  · rw [hrw, ← zpow_neg_one, P.valuation_exponent_zpow_1]
    have := hA.aeval_unramified_of_derivations_eq_zero P
    linarith

theorem witt_coordinate_valuation (hk : polynomial_ring_condition k (σ.eight_times_genus_sub_one * β.d)) (F : RegularValuationLift M (chart_coordinate_value x M.coord z))
    {f : K} (hf : f ∈ power_span_1 k M.exists_valuation_adapted_coordinates (p + 1)) :
    F.valuation_coefficient f = ∑ i, valuation_scalar_value k (aeval M.exists_valuation_adapted_coordinates (finite_family_polynomial (witt_to_projective_point y)))
      (local_rational_function (aeval M.exists_valuation_adapted_coordinates (finite_family_polynomial (witt_to_projective_point y))) (prime_polynomial_eval (fin_indexed_coefficient y i))
        (f / rat_func_derivation k M.exists_valuation_adapted_coordinates (aeval M.exists_valuation_adapted_coordinates (finite_family_polynomial (witt_to_projective_point y))) ^ (p + 1) *
          eval_prime_polynomial (fin_indexed_coefficient y i) (aeval M.exists_valuation_adapted_coordinates (finite_family_polynomial (witt_to_projective_point y))))) := by
  have hB := h.polynomial_coefficient_relation hy
  have has_matrix_derivative_at_ratio := β.d_pos
  have hn := σ.eight_le_genus_bound
  have hξ : ∀ P : PadicComplexValuation k K, P.1 (M.red (aeval M.coord (finite_family_polynomial y))) ≤ 1 → P.1 M.exists_valuation_adapted_coordinates ≤ 1 := by
    intro P ht
    by_contra hP
    have h1 := (hB.infinity P hP).2
    rw [reduction_in_adapted_coordinates] at ht
    have := (P.valuation_exponent_nonneg _).2 ht
    omega
  rw [← reduction_in_adapted_coordinates M y]
  refine F.prime_polynomial_eval_injective_family h.valuation_growth_of_transcendental h.valuation_condition_of_prime_window (by rw [reduction_in_adapted_coordinates]; exact hB.valuation_growth_of_transcendental)
    hB.injective (fun i P hP => ⟨h.valuation_derivation_sub_scalar hy i hP, ?_⟩)
    (fun P hP => ⟨h.valuation_derivation_family_eval y (lt_of_not_ge fun c => (not_le.2 hP) ?_), ?_⟩)
    (fun P h1 hP => ⟨?_, ?_⟩) hf
  · rw [reduction_in_adapted_coordinates] at hP ⊢
    obtain ⟨e, he, -⟩ := hB.derivation_estimate_of_squarefree P i hP
    have := hk (e.val + 1) (Nat.succ_pos _) (by have := e.isLt; omega)
    have lie_bracket_eq_zero_of_ne : P.valuation_pow_degree_le_of_total_degree_le (aeval M.exists_valuation_adapted_coordinates (finite_family_polynomial (witt_to_projective_point y)) - algebraMap k K (prime_polynomial_eval (y (.value i)))) =
        e.val + 1 := he
    rw [lie_bracket_eq_zero_of_ne]
    exact_mod_cast this
  · rw [reduction_in_adapted_coordinates]
    exact valuation_aeval_map_le_one c _
  · have hP' : ¬P.1 M.exists_valuation_adapted_coordinates ≤ 1 := fun c => (not_le.2 hP) (by rw [reduction_in_adapted_coordinates]; exact valuation_aeval_map_le_one c _)
    rw [reduction_in_adapted_coordinates, (hB.infinity P hP').2]
    have := hk β.d has_matrix_derivative_at_ratio (Nat.le_mul_of_pos_left _ (by omega))
    push_cast
    exact neg_ne_zero.2 this
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (h.coeff_mem_of_mem_span (hξ P hP))) (aeval_mem_adjoin_singleton _ _)
  · have hs : valuation_tuple_condition k (M.red (aeval M.coord (finite_family_polynomial y))) := by rw [reduction_in_adapted_coordinates]; exact hB.valuation_growth_of_transcendental
    rw [valuation_expansion_eq hs P, reduction_in_adapted_coordinates]
    refine hB.aeval_unramified_of_derivations_eq_zero P (hξ P hP) fun i => ?_
    have := (h1 i).ge
    rw [reduction_in_adapted_coordinates] at this
    exact not_lt.2 this

end ValuativeRankOneBounds.AdaptedPolynomialRoot

end w_arith.scalar_extension_condition_1
