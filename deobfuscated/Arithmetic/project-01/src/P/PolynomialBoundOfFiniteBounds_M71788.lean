import P.SharpConductorHypotheses_M17918
import P.ExistsMaximalIdealOfValuation_M89655
import P.HomogeneousSystemOfIntegralExtension_M79864

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.C
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 ProjectiveVarieties_1.E
attribute [local irreducible] bounded_polynomial_map_family is_prime_on_bounded_degree_products polynomial_family_degree_condition arithmetic_tuple_condition polynomial_family_value_condition point_lies_in_open GeneratedFunctionAlgebra exists_character_of_lie_compatibility exists_uniform_residue_bound complex_coordinate_families_condition IsTerm DefinableFormula IsHypersurfacePresentation SelfAdjointLieProjection DifferentialLieComparison

theorem polynomial_bound_of_finite_bounds : PolynomialExtensionAxioms → multivariate_polynomial_condition_100 → definable_arithmetic_tuple_condition → polynomial_relation_condition_70 → modular_divisibility_predicate_condition exists_arithmetic_tuple_for_polynomial_family := by
  intro o gt ce bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : NormalLevelSubgroup := o.toEffectiveLevelHypotheses.toNormalLevelSubgroup
  have y := analytic_relation_fraction K hN
  have s1 : GeometricallyPrimeLinearPresentation Γ fun z => (D z).s + 1 := prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1)
  have n1 : GeometricallyPrimeLinearPresentation Γ fun z => (D z).n + 1 := prime_linear_presentation_add K hn (algebraic_relation_of_cofinite_specializations 1)
  have hc : GeometricallyPrimeLinearPresentation Γ fun z => (D z).N - ((D z).n + 1) := prime_linear_presentation_sub K hN n1
  have symplectic_pairing_from_rows := analytic_relation_fraction K s1
  have aeval_sum_eq_zero_iff := analytic_relation_fraction K hT
  have a1 := ana_103 K (padic_inv_norm_le_of_dvd K (algebraic_relation_of_cofinite_specializations 1) ha) (padic_inv_norm_le_of_dvd K n1 hN)
  have sz := (o.auxiliary_polynomial_condition_5.1 Γ _ aeval_sum_eq_zero_iff).1 (fun z => (D z).y) hy
  have m := eq_of_pairing_eq_on_submodule K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b int_109 hb => (o.auxiliary_polynomial_condition_5.1 (Γ.reindex_sigma_of_admissible fun z => Fin ((D z).s + 1)) _ (self_adjoint_lie_projection_reindex K m y)).2 Z (fun z => (D z.1).G z.2) b int_109 hG hb
  have a2 := definable_forall_sigma K symplectic_pairing_from_rows (q (fun _ => Set.univ) (fun z => (D z.1).d) (analytic_polynomial_hypothesis_1.rational_box_approximation_univ_1 K _) (mul_le_small_rpow K m hd :)).2.2.1
  have a3 := analytic_mv_polynomial_condition_2.definable_bounded_forall K hk (Φ := fun z e => bounded_polynomial_map_family ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e lie_bracket_eq_zero_of_ne =>
    (o.multivariate_polynomial_condition_23 Δ _ (self_adjoint_lie_projection_reindex K c symplectic_pairing_from_rows) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (mul_le_small_rpow K c hN :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (mul_le_small_rpow K c hc :) (mul_le_small_rpow K c hd :) lie_bracket_eq_zero_of_ne).1
  have g := gt Γ _ symplectic_pairing_from_rows (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have le_one_sub_inv_mul := (g k hn hd ha hk).1
  have iterate_two_pow_le_ack := (g (fun z => (D z).e) hn hd ha he).2
  have iterate_ack_le_higher_ack := definable_forall_sigma K symplectic_pairing_from_rows (q (fun z => exists_uniform_residue_bound (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ exists_uniform_residue_bound (D z).y}) sz :) (mul_le_small_rpow K m he :)).2.1
  have sg := (o.polynomial_family_condition_6.2 Γ _ symplectic_pairing_from_rows (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have residue_parameter_endomorphism := self_adjoint_lie_projection_sum K symplectic_pairing_from_rows (pri_110 K (projection_option_family K symplectic_pairing_from_rows hc) (projection_option_family K y hc))
  have a7 := definable_formula_forall_of_reindex K y (Φ := fun z l => point_lies_in_open (exists_uniform_residue_bound (D z).y) (D z).e (exists_character_of_lie_compatibility ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.polynomial_family_condition_6.1 Δ _ (self_adjoint_lie_projection_reindex K c y)
    have x := p.1 l hl
    exact o.auxiliary_polynomial_condition_5.2.1 Δ _ (self_adjoint_lie_projection_reindex K c residue_parameter_endomorphism) (fun b => (D (σ b)).N) (fun b => exists_character_of_lie_compatibility ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (mul_le_small_rpow K c hN :)
      (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K c (G := fun z => exists_character_of_lie_compatibility ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => exists_uniform_residue_bound (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ exists_uniform_residue_bound (D z).y}) sz :) (mul_le_small_rpow K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (mul_le_small_rpow K c he :))
  have iterate_ack_six_le_ack_eight := definable_bounded_exists K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, arithmetic_tuple_condition (E z) (k z) (D z).y τ ∧ polynomial_family_value_condition (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => definable_exists_coordinates K (analytic_relation_fraction K hp) (Φ := fun b τ => arithmetic_tuple_condition (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      polynomial_family_value_condition (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := exists_computable_bound K c c'
      have v := coordinate_condition_comp K u (x := fun z => (D z).y) hy
      have p' := mul_le_small_rpow K c' hp
      exact ana_103 K (ce Θ _ (self_adjoint_lie_projection_reindex K u aeval_sum_eq_zero_iff) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (mul_le_small_rpow K u hE :)
        (mul_le_small_rpow K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (mul_le_small_rpow K u hs :) (mul_le_small_rpow K u hN :) (mul_le_small_rpow K u hn :) (mul_le_small_rpow K u hd :)
        (mul_le_small_rpow K u ha :) (mul_le_small_rpow K u hb :) (mul_le_small_rpow K u he :) (mul_le_small_rpow K u hT :) (mul_le_small_rpow K u hk :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K u (G := fun z => (D z).G) hG :) v
        (coordinate_condition_comp K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact symplectic_similitude_restriction (res_100 K a1 (res_100 K a2 (res_100 K a3 (res_100 K le_one_sub_inv_mul (res_100 K iterate_two_pow_le_ack (res_100 K (ana_103 K iterate_ack_le_higher_ack a7) iterate_ack_six_le_ack_eight)))))) fun _ => Iff.rfl
end ProjectiveVarieties_1.C
