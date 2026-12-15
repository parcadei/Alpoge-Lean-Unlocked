import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ExistsUniformValuationBoundOfIsAlgebra_M47427
import P.PolynomialExpressionBoundMapOfMonomial_M42555
import P.EvalSmulOfHomogeneousTernary_M50732
import P.ExistsNonzeroMaximalMinor_M68165
import P.TrdegOfIndependentCoordinatePolynomial_M73764
import P.ExistsLatticeReprOfMem_M83603
set_option autoImplicit false

open MvPolynomial ComplexArithmetic.K NumberFieldEmbeddings_1 NumberFieldEmbeddings_1.plane_point_data CanonicalHeights_1.P.PolynomialDifferential in
theorem CanonicalHeights_1.P.dedekind_condition_of_paired_locus : CanonicalHeights_1.derivation_cut_out_in_weight_bound := by
  intro g e W c ε θ dyadic_quadratic_valuation_bound T _ x τ ρ P y frame_residual H
  have sg := dyadic_quadratic_valuation_bound.sg
  have ev : Even 4 := ⟨2, rfl⟩
  obtain ⟨Λ, -, integer_matrix_certificate_spec⟩ := DualLieFrames.T.projective_lattice_embedding_weierstrass sg
  obtain ⟨π, hπ⟩ := sg.exists_continuous_linear_equiv_uniformization
  have complex_coordinate_components : ∀ v, exi_109 4 W (((4 : ℕ) : ℝ) • v) = exi_110 4 W v := fun v => _root_.funext (generic_point_eq_orbit_eval sg _)
  have valuation_nat_cast_eq_one_of_ne_zero : ∀ v, exi_110 4 W v ≠ 0 := fun v => complex_coordinate_components v ▸ normalized_point_ne_zero sg ev four_ne_zero _
  have tendsto_inv_pow_at_top_zero : ∀ v, ∃ s : ℂ, s ≠ 0 ∧ exi_110 4 W v = s • weierstrass_root_parameters 4 W (π v) := fun v =>
    ⟨_, left_ne_zero_of_smul ((sg.four_tuple_congr 4 v).symm.trans_ne (valuation_nat_cast_eq_one_of_ne_zero v)), (sg.four_tuple_congr 4 v).trans (by rw [hπ])⟩
  have r1 : ∀ z, ∃ (a : _) (s : ℂ), s ≠ 0 ∧ exi_109 4 W a = s • weierstrass_root_parameters 4 W z := fun z => by
    obtain ⟨v, rfl⟩ := π.surjective z
    obtain ⟨s, a, b⟩ := tendsto_inv_pow_at_top_zero v
    exact ⟨_, s, a, (complex_coordinate_components v).trans b⟩
  have r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ exi_109 4 W a = s • weierstrass_root_parameters 4 W z := fun a => by
    obtain ⟨s, p, q⟩ := tendsto_inv_pow_at_top_zero (((4 : ℕ) : ℝ)⁻¹ • a)
    rw [← complex_coordinate_components, smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero)] at q
    exact ⟨_, s, p, q⟩
  have cp : complex_coordinate_condition_1 (exi_109 4 W) := coordinate_condition_of_period_support sg ev id
  obtain ⟨F, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_homogeneous_of_bounded_polynomial integer_matrix_certificate_spec.diff integer_matrix_certificate_spec.ne integer_matrix_certificate_spec.scalar_eq_zero_of_tangent_relation r1 r2
  obtain ⟨f, free⟩ := homogeneous_tangent_relation F cp shifted_commutator_sandwich_eq_zero fun a => exists_nonzero_maximal_minor (mul_106 a)
  have dep : ∀ L : (FiniteRelationWitnesses (Fin g) 4 → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ, ∃ Q : MvPolynomial (Option (Option (Fin g))) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (polynomial_level_bound g 4) ∧ ∀ a, eval (L (exi_109 4 W a)) Q = 0 := fun L => by
    obtain ⟨R, h1, h2⟩ := exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * 4 ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    have s : ∀ k, Wei_100 4 W 1 fun a => L (exi_109 4 W a) k := fun k => by
      obtain ⟨S, a, b⟩ := polynomial_expression_bound_map_of_monomials L k
      simp only [b]
      exact Wei_100.eval (w := 1) (weighted_frame_generic_point sg ev) a
    exact exists_vanishing_of_eval_dependent (fun a => L (exi_109 4 W a)) h1 h2 fun i =>
      lie_102 g (Wei_100.elliptic_relation_descent sg ev four_ne_zero (by positivity) (fun u => Wei_100.eval (w := 1) s (h1 u)) i)
  have n0 : e ∘ y ≠ 0 := fun z => frame_residual (_root_.funext fun i => (map_eq_zero e).1 (congrFun z i))
  obtain ⟨z, a, ha⟩ := integer_matrix_certificate_spec.ofl_100 n0 fun R d hR exists_computable_phase_bound => by_contra fun n => by
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := homogeneous_vanishing_criterion_2 (p := exi_109 4 W) 0 (pol_102 fun H => cp Bool H) free dep (y := e ∘ y) hR (fun a => by
      obtain ⟨z, s, -, q⟩ := r2 a
      have u : eval (weierstrass_root_parameters 4 W z) R = 0 := exists_computable_phase_bound z
      rw [q, eval_eq_sum_of_degree_cover hR, u, mul_zero]) n
    obtain ⟨r, hr⟩ := exists_fourier_family _ Q bracket_quadratic_form_le
    refine eva_104 ?_
    rw [hr, CanonicalHeights_1.P.PolynomialDifferential.exists_ring_model_of_product_independence]
    refine van_200 e r (fun t => CanonicalHeights_1.compare_compatible_matrix_images _ (x t)) (CanonicalHeights_1.compare_compatible_matrix_images _ y) H fun t => ?_
    obtain ⟨v, wed_100⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨s, hs⟩ := P.val t v wed_100.symm
    have u := definable_formula_exists_arrays (((4 : ℕ) : ℝ) • v)
    rw [complex_coordinate_components, hs, eval_eq_sum_of_degree_cover bracket_quadratic_form_le] at u
    have w := (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (hs.symm.trans_ne (valuation_nat_cast_eq_one_of_ne_zero v))))
    rw [hr, CanonicalHeights_1.P.PolynomialDifferential.exists_ring_model_of_product_independence] at w
    exact w
  obtain ⟨v, rfl⟩ := π.surjective z
  obtain ⟨s, s0, hs⟩ := tendsto_inv_pow_at_top_zero v
  have a0 : a ≠ 0 := left_ne_zero_of_smul (ha.symm.trans_ne n0)
  have q : exi_110 4 W v = (s / a) • (e ∘ y) := by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hs]
  obtain ⟨t, ht⟩ := P.all v _ y q
  obtain ⟨b, hb⟩ := P.val t v ht
  exact ⟨t, CanonicalHeights_1.P.FiniteProductContinuity.bounded_generated_family_transfer e (div_ne_zero s0 a0) (left_ne_zero_of_smul (hb.symm.trans_ne (valuation_nat_cast_eq_one_of_ne_zero v))) (congrFun (q.symm.trans hb))⟩
