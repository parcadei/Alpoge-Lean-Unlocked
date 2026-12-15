module

public import P.WeierstrassConditionHolds_M56077
public import P.OneLeBound_M70726
public import P.ExistsBoundForFinitePlaces_M63256
public import P.PrimrecPow_M30248
public import P.CurveHeightLeJDiscriminant_M60330
public import P.CardBoundedPolynomialsLe_M92166
public import P.PolynomialHeightNonneg_M50009
public import P.EmbeddingNormLeMulHeight_M10851
public import P.OneLeOneAddLogDiscr_M71002
public import P.AbsFloorPrimePowerMulLe_M89038
public import P.FinitePlaceOrderNatCastNonneg_M36288
public import P.WeierstrassModelCriterion_M00038
public import P.ValuationLeOfDifferentialComparison_M62896
public import P.ValuationEqOneOrOfCoprime_M14760
public import P.DedekindCurveHeightEstimate_M42720
public import P.DedekindCurveAuxiliaryBound_M57479
public import P.MinimalDiscriminantBound_M03325
public import P.EllipticLocalReduction_M22318
public import P.GloballyMinimalOfCoprime_M00250
public import P.DedekindCurveSpecialization_M95562

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1

theorem serre_uniformity_of_sharp_szpiro (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3) (hs : sharp_szpiro_conjecture) :
    torsion_basis_product_formula :=
  have hg := weierstrass_condition_holds_1 hf
  have hn := serre_uniformity_bound_holds hf
  weierstrass_prime_lattice_property weierstrass_reduction_condition_holds_5
    (weierstrass_integrality_property is_algebraic_of_finite_stable_set) prime_residue_arithmetic
    (weierstrass_prime_meromorphic_property
      (period_uniformization_of_szpiro_and_auxiliaries hu (meromorphic_uniformization_condition_holds hg hn weierstrass_meromorphic_condition_holds_1)
        complex_period_estimate hs)
      (weierstrass_meromorphic_independence hu hg hn meromorphic_linear_independence))

theorem weierstrass_reduction_of_sharp_szpiro (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3)
    (hs : sharp_szpiro_conjecture) : torsion_reduction_principle :=
  have ht := serre_uniformity_of_sharp_szpiro hu hf hs
  have hb := dedekind_curve_reduction_criterion hu
    (meromorphic_uniformization_condition_holds (weierstrass_condition_holds_1 hf) (serre_uniformity_bound_holds hf)
      weierstrass_meromorphic_condition_holds_1)
    (dedekind_curve_uniformity_bound finite_index_criterion_4) hs
  elliptic_local_reduction dedekind_curve_hypothesis_holds number_field_integrality_26 ht
    invariant_line_or_contains_sl_of_dvd_card _
    (curve_bound_of_prime_estimate
      (weierstrass_field_reduction weierstrass_reduction_condition_holds_5 weierstrass_prime_property) number_field_curve_bound
      (weierstrass_model_criterion_1 weierstrass_reduction_condition_holds_5 _ hb)
      (dedekind_curve_local_estimate dedekind_field_bound_holds))
    (curve_bound_of_height_one_estimate
      (elliptic_local_bound weierstrass_reduction_condition_holds_5 height_one_prime_bound_2 elliptic_galois_bound
        torsion_invariant_order_alternatives ht)
      (weierstrass_arithmetic_condition_26 dedekind_field_bound_holds))

theorem paired_height_one_estimates (hr : torsion_reduction_principle) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d, szpiro_height_bound_1 d (1 / 3600) (A d 3599)) :
    j_height_bound_of_nonsurjective_mod_prime (affine_weierstrass_degree_bound A) ∧ uniform_model_height_condition (ackermann_intermediate_field_bound A) ∧
      conductor_bound_condition (degree_genus_bound A) ∧
      multiplicity_bound_condition_1 (weierstrass_complexity_bound A) :=
  have hb := dedekind_curve_global_estimate hr weierstrass_arithmetic_bound_3 A hA
  have hh := dedekind_curve_auxiliary_bound A hb
  have he := height_one_bound_of_weierstrass_height (integral_weierstrass_condition dedekind_field_bound_holds) hh
  ⟨hb, hh, he, height_one_bound_of_polynomial_complexity field_criterion_1 he⟩

theorem local_condition_of_j_bounds (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3) (hs : sharp_szpiro_conjecture)
    (hz : szpiro_height_bound_of_etale_solution) (hl : local_conductor_szpiro_inequality) (hp : szpiro_height_bound) (hj : szpiro_discriminant_bound_1) :
    weierstrass_and_conductor_bounds_condition := fun A hA =>
  paired_height_one_estimates (weierstrass_reduction_of_sharp_szpiro hu hf hs) A
    (specialized_curve_bound_of_uniform_estimate hz hl hp hj hA)

theorem weierstrass_bound_of_local_condition (h : weierstrass_and_conductor_bounds_condition) : weierstrass_reduction_and_threshold_of_bound :=
  fun A hA =>
    have hs := dedekind_curve_height_estimate
      (dedekind_weierstrass_criterion_14 minimal_discriminant_bound) _ (h A hA).1
    ⟨hs, dedekind_curve_specialization _ hs⟩

theorem weierstrass_estimate_of_sharp_szpiro (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3)
    (hs : sharp_szpiro_conjecture) (hz : szpiro_height_bound_of_etale_solution) (hl : local_conductor_szpiro_inequality) (hp : szpiro_height_bound)
    (hj : szpiro_discriminant_bound_1) : weierstrass_reduction_and_threshold_of_bound :=
  weierstrass_bound_of_local_condition (local_condition_of_j_bounds hu hf hs hz hl hp hj)

theorem curve_bound_of_szpiro_and_auxiliary (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3)
    (hs : sharp_szpiro_conjecture) (hi : szpiro_pairing_condition) (hh : uniform_error_of_szpiro_bound) (hm : finite_place_order_hypothesis)
    (hg : szpiro_bound_of_conjecture_and_uniform_error) : elliptic_prime_condition_2 := fun K hK =>
  weierstrass_count_bound weierstrass_prime_bound_4 (weierstrass_reduction_of_sharp_szpiro hu hf hs) (K 82)
    (one_le_bound_1 hK 82) (curve_estimate_of_uniform_bound hi hh hm hg hK)

end Corollaries_1.WeierstrassArithmetic_3
