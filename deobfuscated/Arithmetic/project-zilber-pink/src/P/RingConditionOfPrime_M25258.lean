import P.ExistsBoundedHomogeneousMatrix_M82815
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.BoundedCoeffFamilyTransfer_M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_base
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation MvPolynomial
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : RingExtensionWithParameters p W m}
variable (w : FourierJacobiConditions p W)
include w
end
variable {p : ℕ} {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : OrthogonalParitySystem e (3 * M)}
  {κ : transform_compatible D.n (EventuallyRingHom p)}
def prime_polynomial_degree_condition_4 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, comm_ring_condition p O →
  (differential_lie_comparison_reindex p O).IsMaximal → subspace_weight e N a a' κ j x x' Γ → IntegralFieldRealization e a' j x'
theorem ring_condition_of_prime (w : automorphic_norm_condition_1) (f670928 : mv_polynomial_integrality_condition_1) (cl : irreducibility_polynomial_measure_condition) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (nb : valuation_polynomial_hypothesis_2) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) : prime_polynomial_degree_condition_4 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer nb <| bounded_coeff_family_transfer definable_coordinate_bounds <|
    prime_reduction_of_matrix_case fun D _ p _ e _ h3 _ ⟨E₀, definable_coordinate_bounds⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have exists_nonarchimedean_approximation := exists_nonarchimedean_approximation w e.toLoc
  obtain ⟨B, _, i, y, evr_100, blm_100, def_100, par_102⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ prod_vars_is_homogeneous ⟨a'.aeval_mem_span_of_quotient_span, a'.tendsto_of_completion_fixed⟩ (etale_reduction_of_etale_coordinates a'.exists_unique_adic_variable_lift)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => exists_nonarchimedean_approximation.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : weighted_degree e := ⟨B, i.comp C, fun l => i (X l), evr_100, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨map_zeta_ratio_inv_action, rfl⟩, -⟩ := par_102 O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun map_zeta_ratio_inv_action _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := exists_unit_of_maximal_ideal exists_nonarchimedean_approximation eval_sum_smul_basis U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using analytic_matrix_lift_unique exists_nonarchimedean_approximation f670928 cl a'.exists_unique_adic_variable_lift (hom_ext_of_coordinate_eq w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun def_100 (X l)) z pa q Empty.elim
    (fun coordinate_values _ => ∃ ξ Γ', parity_transform (a := a) N a' κ ξ coordinate_values Γ') 1 (fun f k => by
      have := prime_pow_dvd_value definable_coordinate_bounds c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ coordinate_values Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k coordinate_values _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v exists_nonarchimedean_approximation.2.1.2 (is_unit_of_not_dvd exists_nonarchimedean_approximation.2.1 exists_nonarchimedean_approximation.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.sec_103 v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.sec_103 z') g).symm)
def polynomial_relation_condition_71 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 27)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => padic_specialization_property e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ κ₂ ∈ exists_subgroup_matrix_decomposition D p 3,
  ∀ (U : weighted_degree e) x x₂ Γ, IsQuasiperiodicLift a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.FilteredRationalSection, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → parity_transform N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    subspace_weight e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem polynomial_condition_of_valuation_bound (exists_valuation_comparison_family : valuation_polynomial_compatibility) (on : multivariate_valuation_bound_1) : polynomial_relation_condition_71 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer exists_valuation_comparison_family <| bounded_coeff_family_transfer on <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ on _ exists_valuation_comparison_family M scaled_observable_family a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (exists_valuation_comparison_family M scaled_observable_family a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_inclusion s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, def_101, -, -, -, cubic_threshold_le⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_translated_indicator_decomposition (fun _ => cartier_operator_and_inv k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [power_series_evaluation_unique h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (level_equiv_of_indicator_decomposition l k₁ t))
    ⟨level_equiv_of_indicator_decomposition l k₂ t₂, M, scaled_observable_family, a, m, a₂, m₂, U, x, x₂, _, F₂.symplectic_similitude_restriction (is_symm_congr s2), z, s, indicator_decomposition_change_index (is_symm_congr s2) t₂⟩
    M scaled_observable_family a₁ m₁ M scaled_observable_family a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [action_iff_mul_action, height_action_comp def_101 cubic_threshold_le] at v₂
  refine subspace_weight_id ⟨inv_height_bound_iff_mul_mem γ, _, translated_threshold_lie_estimate cd hb' k, exists_intertwining_congruence_element k, ?_, E₁, E₂, height_action_comp def_101 cubic_threshold_le ▸ v₁, v₂, ?_⟩
  · have := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 k₁.2.2) (conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ) (is_symm_congr t2)) (local_matrix_map_mul (p := p) (inv_height_bound_iff_mul_mem γ) α ▸ s2))
    rwa [mul_assoc, mul_inv_of_mem_fiber h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : OrthogonalTripotentDecomposition e => x * intermediate_field_of_polynomial_hypotheses α⁻¹) w₂
    simp only [matrix_lift_mul_2, Matrix.mul_assoc, pullback_factor_mul_inv t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end finite_scale_index.period_coordinate_list.polynomial_base
