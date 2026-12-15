import P.LiftableKernelTuple_M48309
import P.ValuationIntegralityCriterion_M19584

noncomputable section

open Polynomial Function
open scoped Classical

namespace w_arith.AbsoluteValueData

open w_arith.V.SchemeSetting_1

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e n : ℕ}

def polynomial_coeff_derivation (D : Derivation k K K) (f : K[X]) : K[X] := f.sum fun i a => monomial i (D a)
def weight_pairing_of_twisted_conjugacy [NeZero n] (Z : FiniteCoordinateOrbit K e n) (D : Fin e → Derivation k K K) : K :=
  polynomial_family_scalar Z.f (fun i => polynomial_coeff_derivation (D i) Z.f) / (Z.encard_ge_of_short_vector - 1)
def derivation_coordinate_condition (z : Fin e → K) (D : Fin e → Derivation k K K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0
structure RelatedMatrixImages (k : Type) [Field k] [Algebra k K] (Z : FiniteCoordinateOrbit K e n) : Prop where
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  gen : IntermediateField.adjoin k (Set.range Z.x) = ⊤
  dim : HasTrdeg_1 k K e
def Over (Z : FiniteCoordinateOrbit K e n) (Z' : SeparatedCriticalValues (AlgebraicClosure K) e n) : Prop :=
  Z'.f = Z.f.map (algebraMap K _) ∧ ∀ a, Z'.x a = algebraMap K _ (Z.x a)
def uniform_derivation_property (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e) : Prop :=
  (∀ i, z i ∈ O) ∧ z i₀ ≠ 0 ∧ O.valuation (z i₀) < 1 ∧ (∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation y = O.valuation (z i₀) ^ m) ∧
    ∀ P : MvPolynomial {i // i ≠ i₀} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => z i.1) P) = 1
end

def indexed_field_extension_principle (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e : ℕ), 1 ≤ e → HasTrdeg_1 k K e →
    (⊤ : IntermediateField k K).FG → P k K e

def CenteredValuation : Prop := indexed_field_extension_principle fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial_1 k e O →
  ∃ (z : Fin e → K) (i₀ : Fin e), uniform_derivation_property k O z i₀
def weighted_witt_matrix_condition : Prop := indexed_field_extension_principle fun k K _ _ _ e => ∀ (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e),
  uniform_derivation_property k O z i₀ → ∃ D : Fin e → Derivation k K K, derivation_coordinate_condition z D ∧ (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    ∀ δ : Derivation k K K, δ = ∑ i, δ (z i) • D i
def Frame : Prop := indexed_field_extension_principle fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial_1 k e O →
  ∃ (v : AbsoluteValue (AlgebraicClosure K) ℝ) (q : ℝ) (z : Fin e → K) (i₀ : Fin e) (D : Fin e → Derivation k K K)
    (D' : Fin e → Derivation k (AlgebraicClosure K) (AlgebraicClosure K)), SublatticeShiftAndTailConditions v ∧ 0 < q ∧ q < 1 ∧
    (∀ y : K, y ∈ O ↔ v (algebraMap K _ y) ≤ 1) ∧ v (algebraMap K _ (z i₀)) = q ∧
    (∀ y : K, y ≠ 0 → ∃ m : ℤ, v (algebraMap K _ y) = q ^ m) ∧ (∀ i, z i ∈ O) ∧ derivation_coordinate_condition z D ∧
    (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    (∀ i y, D' i (algebraMap K _ y) = algebraMap K _ ((if i = i₀ then z i₀ else 1) * D i y)) ∧
    ∀ i h, v (D' i h) ≤ v h
def number_field_absolute_value_condition : Prop := indexed_field_extension_principle fun k K _ _ _ e => ∀ (ι : Type) (y : ι → K) (m : ℕ) (H : K)
  (Ω : (Fin e → Derivation k K K) → K), IntermediateField.adjoin k (Set.range y) = ⊤ → H ≠ 0 →
  (∀ (A : Matrix (Fin e) (Fin e) K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D) →
  (∀ z D, derivation_coordinate_condition z D → Ω D ≠ 0) →
  (∀ O : ValuationSubring K, IsDivisorial_1 k e O → ∃ z D, (∀ i, z i ∈ O) ∧ derivation_coordinate_condition z D ∧ Ω D ^ m * H ∈ O ∧
    ∀ a, Ω D ^ m * H * y a ∈ O) → IsGeneralType_1 k K e

def finite_orbit_principle (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n], FiniteCoordinateOrbit K e n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (Z : FiniteCoordinateOrbit K e n),
    RelatedMatrixImages k Z → P k K e n Z

def ResidueDerivationData : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (f : K[X]), 1 ≤ e →
  e + 2 ≤ n → LiftableKernelTuple k (e + 1) n f → ∃ Z : FiniteCoordinateOrbit K e n, RelatedMatrixImages k Z
def derivation_polynomial_family_scalar_ne_zero : Prop := finite_orbit_principle fun k K _ _ _ e _ _ Z => ∀ (z : Fin e → K) (D : Fin e → Derivation k K K), derivation_coordinate_condition z D →
  polynomial_family_scalar Z.f (fun i => polynomial_coeff_derivation (D i) Z.f) ≠ 0
def finite_orbit_short_vector_condition : Prop := finite_orbit_principle fun _ _ _ _ _ _ _ _ Z => Z.encard_ge_of_short_vector ≠ 1
def DifferentialCoordinateSystem : Prop := finite_orbit_principle fun _ _ _ _ _ _ _ _ Z => ∃ Z', Over Z Z'
def local_derivation_defect_bounds : Prop := finite_orbit_principle fun k K _ _ _ e n _ Z => ∀ S, 2 ≤ e → e + 3 ≤ n → zmod_finset_condition e n S →
  ∀ O : ValuationSubring K, IsDivisorial_1 k e O → ∃ (z : Fin e → K) (D : Fin e → Derivation k K K),
    (∀ i, z i ∈ O) ∧ derivation_coordinate_condition z D ∧ weight_pairing_of_twisted_conjugacy Z D ^ (weighted_norm_mul_le e n * (weighted_norm_mul_le e n + 1)) * Z.exists_scaled_comparison_maps S ^ (weighted_norm_mul_le e n + 1) ∈ O ∧
    ∀ a, weight_pairing_of_twisted_conjugacy Z D ^ (weighted_norm_mul_le e n * (weighted_norm_mul_le e n + 1)) * Z.exists_scaled_comparison_maps S ^ (weighted_norm_mul_le e n + 1) * Z.x a ∈ O

def exists_image_submodule_same_finrank : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ d → 0 < n → f.natDegree = d → IsPeriodicPt (fun z => f.eval z) n 0 → f.eval 0 = 1 →
  IntermediateField.adjoin k (Set.range f.coeff) = ⊤ → ∀ s : Fin d → K, ¬ AlgebraicIndependent k s
def absolute_height_comparison_2 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∀ u : Fin (d - 1) → Fin (d + 1), ∃ Ψ : MvPolynomial (Fin (d - 1)) F, Ψ ≠ 0 ∧ ∀ f : F[X], f.natDegree = d →
    minimalPeriod (fun z => f.eval z) 0 = n → f.eval 0 = 1 → MvPolynomial.eval (fun i => f.coeff (u i)) Ψ = 0
def local_absolute_value_bound_6 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

structure ModelLiftingPrinciples : Prop where
  exists_injective_partition_area_formula : rank_one_valuation_condition
  complex_measure_of_differentials : rank_one_valuation_condition → absolute_value_measure_condition_3
  eq_of_coefficient_map_eq : absolute_value_measure_condition_3 → rational_exponent_condition
  pow_dvd_of_mem_sup_span : ValuationIntegralityCriterion
  steps : ValuationIntegralityCriterion → ArithmeticHypotheses
  valuation_box_criterion : ValuationIntegralityCriterion → LaurentExponentData → finite_frobenius_lift_radii
  classes : ValuationIntegralityCriterion → LaurentExponentData
  dual : Dual
  weighted_minor_eq_det_mul_prod_or_zero : Dual → measure_growth_condition_1
  edge : WittPolynomialWitness
  trace : uniform_ideal_estimate
  lift : ValuationIntegralityCriterion → Lift
  back : ValuationIntegralityCriterion → WittPolynomialWitness → uniform_ideal_estimate → Lift → exists_function_field_with_good_reduction_bound
  box_measure_of_lift : rational_exponent_condition → ValuationIntegralityCriterion → LaurentExponentData → Dual → WittPolynomialWitness → uniform_ideal_estimate → Lift → absolute_value_bound_condition_20
  below : ValuationIntegralityCriterion → LaurentExponentData → Dual → WittPolynomialWitness → uniform_ideal_estimate → Lift → rooted_direction_relation
  isometric : finite_frobenius_lift_radii → measure_growth_condition_1 → WittPolynomialWitness → exists_function_field_with_good_reduction_bound → absolute_value_bound_condition_20 → rooted_direction_relation → measure_comparison_condition
  minor : absolute_value_measure_condition_1
  covolume : Dual → uniform_ideal_estimate → measure_comparison_condition → absolute_value_measure_condition_1 → local_measure_condition
  residue_coordinates_of_matrix : local_measure_condition → global_measure_condition
  smooth : rational_exponent_condition → absolute_value_measure_condition_1 → Smooth_1
  count : Count_1
  weighted_sequence_vanishing_bounds : ValuationIntegralityCriterion → Count_1 → absolute_value_measure_condition_2
  cases : ValuationIntegralityCriterion → ArithmeticHypotheses → LaurentExponentData → absolute_value_measure_condition_2 → absolute_value_measure_condition
  theta : ValuationIntegralityCriterion → ArithmeticHypotheses → absolute_value_measure_condition_2 → absolute_value_measure_condition → reindexed_weighted_element
  extra : ValuationIntegralityCriterion → ArithmeticHypotheses → absolute_value_measure_condition_2 → Variants_1
  regular : ValuationIntegralityCriterion → ArithmeticHypotheses → absolute_value_measure_condition_2 → absolute_value_measure_condition → reindexed_weighted_element → Variants_1 → Regular_1
  exists_box_parameters : measure_estimate_condition_2
  discrete : CenteredValuation
  the_104 : weighted_witt_matrix_condition
  frame : CenteredValuation → weighted_witt_matrix_condition → Frame
  le_of_half_gap_bound : number_field_absolute_value_condition
  exists_normal_closure_valuations : ResidueDerivationData
  finite_index_condition_65 : derivation_polynomial_family_scalar_ne_zero
  card_ne_one_of_smooth : Smooth_1 → derivation_polynomial_family_scalar_ne_zero → finite_orbit_short_vector_condition
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : DifferentialCoordinateSystem
  submodule_exp_condition : ValuationIntegralityCriterion → global_measure_condition → Smooth_1 → Regular_1 → Frame → derivation_polynomial_family_scalar_ne_zero → finite_orbit_short_vector_condition → DifferentialCoordinateSystem → local_derivation_defect_bounds
  extension_bound_of_monotone : measure_estimate_condition_2 → number_field_absolute_value_condition → ResidueDerivationData → derivation_polynomial_family_scalar_ne_zero → finite_orbit_short_vector_condition → DifferentialCoordinateSystem → local_derivation_defect_bounds → GeneralType_1
  dimension : exists_image_submodule_same_finrank
  exists_auxiliary_polynomial : bombieri_lang_conjecture_6 → GeneralType_1 → exists_image_submodule_same_finrank → absolute_height_comparison_2
  polynomial_reduction_1 : absolute_height_comparison_2 → local_absolute_value_bound_6
  intermediate_polynomial_condition_2 : AbcStatement_1.arithmetic_polynomial_condition_7 → local_absolute_value_bound_6 → intermediate_field_hypothesis_5
  exists_bounded_rational_representation : is_adapted_family
  exists_of_small_exception : Exists
  dense : point_set_condition

theorem ModelLiftingPrinciples.consequences_of_model_lifting (h : ModelLiftingPrinciples) : GeneralType_1 ∧ is_adapted_family ∧ Exists := by
  have hr := h.eq_of_coefficient_map_eq (h.complex_measure_of_differentials h.exists_injective_partition_area_formula)
  have hg := h.pow_dvd_of_mem_sup_span
  have hs := h.steps hg
  have hc := h.classes hg
  have hl := h.lift hg
  have hi := h.isometric (h.valuation_box_criterion hg hc) (h.weighted_minor_eq_det_mul_prod_or_zero h.dual) h.edge (h.back hg h.edge h.trace hl)
    (h.box_measure_of_lift hr hg hc h.dual h.edge h.trace hl) (h.below hg hc h.dual h.edge h.trace hl)
  have ht := h.residue_coordinates_of_matrix (h.covolume h.dual h.trace hi h.minor)
  have hm := h.smooth hr h.minor
  have hra := h.weighted_sequence_vanishing_bounds hg h.count
  have hca := h.cases hg hs hc hra
  have twisted_real_part_cosine_bound := h.regular hg hs hra hca (h.theta hg hs hra hca) (h.extra hg hs hra)
  have eva_108 := h.card_ne_one_of_smooth hm h.finite_index_condition_65
  exact ⟨h.extension_bound_of_monotone h.exists_box_parameters h.le_of_half_gap_bound h.exists_normal_closure_valuations h.finite_index_condition_65 eva_108 h.tangent_finrank_eq_trdeg_of_adjoin_eq_top
    (h.submodule_exp_condition hg ht hm twisted_real_part_cosine_bound (h.frame h.discrete h.the_104) h.finite_index_condition_65 eva_108 h.tangent_finrank_eq_trdeg_of_adjoin_eq_top), h.exists_bounded_rational_representation, h.exists_of_small_exception⟩

theorem ModelLiftingPrinciples.arithmetic_eq_is_arithmetic_subgroup (h : ModelLiftingPrinciples) (hB : bombieri_lang_conjecture_6) (hM : AbcStatement_1.arithmetic_polynomial_condition_7) :
    intermediate_field_hypothesis_5 ∧ point_set_condition :=
  ⟨h.intermediate_polynomial_condition_2 hM (h.polynomial_reduction_1 (h.exists_auxiliary_polynomial hB h.consequences_of_model_lifting.1 h.dimension)), h.dense⟩

end w_arith.AbsoluteValueData
