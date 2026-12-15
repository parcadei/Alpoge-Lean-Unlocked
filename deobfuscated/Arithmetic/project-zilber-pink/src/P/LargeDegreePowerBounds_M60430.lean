import P.SquareCornerBounds_M00159
import P.PolynomialExpressionBoundMapOfMonomial_M36673
import P.MatrixMulActionEqCompApply_M87801
import P.ExistsExponentialCountingParameters_M95184
import P.CoefficientNormEstimate_M19542
import P.ExistsCommonPolynomialDenominator_M63649
import P.OneMatrixAction_M96409
import P.BinaryPolynomialRelations_M87296
import P.ReducedPeriodMatrixMonotone_M57080

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B
open Matrix Complex finite_scale_index MvPolynomial
open SiegelGeometry (WittCoordinateLift FiniteRelationWitnesses exi_130 number_field_evaluation_estimate trace_span_of_paired_scalars Sig_100 exists_bounded_eliminant_of_invariant_family den coefficient_norm_estimate nondegenerate_matrix_conditions_hold binary_map_spec)
open differential_continuity_condition.matrix_norm_bound_1 (det_im_arithmetic_action normalized_inverse_of_reduced_period exp_neg_mul_pow_bounded homogeneous_theta_variable)
open polynomial_differentiation_condition_1 (EvenAutomorphicFunctionConditions analytic_polynomial_bound_3)
open finite_scale_index.analytic_on_complex_ball (local_parameter sum_100)
variable {g M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem large_degree_power_bounds (l : Sig_100 g M 𝒯) : ∃ C₁ C₂ C₃ δ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < δ ∧ ∀ τ ∈ exi_130 g,
    1 ≤ C₁ * (‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det) ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det ≤ C₃ * (1 + t) ^ g ∧
      ∀ T ∈ 𝒯, ‖exists_bounded_eliminant_of_invariant_family M T τ‖ ≤ C₂ * Real.exp (-(δ * t)) * ‖number_field_evaluation_estimate M τ‖ ^ 4 ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, constantZero_1, hB⟩ := normalized_inverse_of_reduced_period (g := g) SiegelGeometry.binary_polynomial_relations hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨B / δ ^ 4, |D| / δ ^ 4 ^ g, |D| ^ 4 * B, δ, by positivity, by positivity, by positivity, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (SiegelGeometry.lie_comparison_witness g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, evr_100, blm_100⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have e : ‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det = ‖number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 γ.1 τ)‖ ^ 4 * ((SiegelGeometry.arithmeticAction_1 γ.1 τ).map im).det := by
    rw [← (det_im_arithmetic_action (differential_continuity_condition.AdmissibleSubobjectAction.upper_half_plane_action_of_period_eq coefficient_norm_estimate) γ t).2.2, pow_mul ‖number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 γ.1 τ)‖ 2 2, (binary_map_spec g M 𝒯 l).2.2.2.2.2.2.1 γ τ t]
    ring
  refine ⟨?_, _, t0, ?_, fun T hT => ?_⟩
  · rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
    exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans (le_mul_of_one_le_right (by positivity) evr_100)
  · rw [e, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) blm_100 r.1.2.det_pos.le (by positivity)
  · obtain ⟨π, ζ, z, tt, local_congruence_of_intertwining⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := local_congruence_of_intertwining τ t
    have map_zeta_ratio_inv_action : ∀ i, ‖number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 γ.1 τ) (π i)‖ = ‖s‖ * ‖number_field_evaluation_estimate M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have determinant_product_equations_of_fintype := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, map_zeta_ratio_inv_action, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at determinant_product_equations_of_fintype
    have unit_equation_ratio_height_le : δ ≤ ‖s‖ * ‖number_field_evaluation_estimate M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (map_zeta_ratio_inv_action i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    rw [exists_bounded_eliminant_of_invariant_family, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le unit_equation_ratio_height_le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (determinant_product_equations_of_fintype.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)) (by positivity)
theorem cone_extension_bound (l : Sig_100 g M 𝒯) {T} (hT : T ∈ 𝒯) {k : ℕ} {P : MvPolynomial (FiniteRelationWitnesses g M) ℂ} (h : P.IsHomogeneous k) :
    ∃ K : ℝ, ∀ τ ∈ exi_130 g, ‖eval (number_field_evaluation_estimate M τ) ((∏ i ∈ T, X i) * P)‖ ^ 4 * (τ.map im).det ^ (4 ^ g + k) ≤ K := by
  obtain ⟨_, C₂, C₃, δ, -, p2, projection_eq_of_bracket_eq_zero, δ0, s⟩ := large_degree_power_bounds l
  obtain ⟨C, hC⟩ := ((binary_map_spec g M 𝒯 l).2.2.2.2.2.2.2 k P h).bdd
  obtain ⟨K, hK⟩ := exp_neg_mul_pow_bounded δ0 (g * (4 ^ g + k))
  refine ⟨(C₂ * C) ^ 4 * C₃ ^ (4 ^ g + k) * K, fun τ u => ?_⟩
  obtain ⟨-, t, t0, a1, a2⟩ := s τ u
  have d := u.2.det_pos
  have e0 := Real.exp_pos (-(δ * t))
  have e1 : Real.exp (-(δ * t)) ^ 4 ≤ Real.exp (-(δ * t)) :=
    pow_le_of_le_one e0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) four_ne_zero
  rw [map_mul, show eval (number_field_evaluation_estimate M τ) (∏ i ∈ T, X i) = exists_bounded_eliminant_of_invariant_family M T τ by simp [exists_bounded_eliminant_of_invariant_family], norm_mul]
  calc _ ≤ (C₂ * Real.exp (-(δ * t)) * ‖number_field_evaluation_estimate M τ‖ ^ 4 ^ g * (C * ‖number_field_evaluation_estimate M τ‖ ^ k)) ^ 4 * (τ.map im).det ^ (4 ^ g + k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (a2 T hT) (hC τ u) (norm_nonneg _) (by positivity)) 4) (by positivity)
    _ = (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) ^ 4 * (‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det) ^ (4 ^ g + k)) := by
        generalize 4 ^ g = q
        ring
    _ ≤ (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) * (C₃ * (1 + t) ^ g) ^ (4 ^ g + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 (pow_le_pow_left₀ (by positivity) a1 _) (by positivity) e0.le) (by positivity)
    _ ≤ _ := by
        rw [mul_pow C₃, ← pow_mul, mul_left_comm (Real.exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK t t0) (by positivity)

variable {D : IsHypersurfacePresentation} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {p b : ℕ} {𝒥 : complex_coordinate_condition D.n ℝ → ℂ} (exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions D 1 τ p 1 𝒥) (m : ∀ y ∈ D.X, τ y ∈ exi_130 g)
theorem eventual_integrality_after_extension {y : complex_coordinate_condition D.n ℝ} (u : y ∈ D.X) : y ∈ W.ThetaLevelHypotheses D (W.bifiltration_and_deriv_compatibility_of_over 1) :=
  ⟨u, (congrArg (· *ᵥ y) (Matrix.map_one _ Rat.cast_zero Rat.cast_one)).trans (one_mulVec y)⟩
include exists_rational_intertwiner_of_weight_vanishing m
theorem exists_norm_sq_det_identity : ∃ C > 0, ∀ y ∈ D.X, 𝒥 y ≠ 0 ∧ ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p = C * ((τ y).map im).det :=
  exists_rational_intertwiner_of_weight_vanishing.isi_100.imp fun C h => ⟨h.1, fun y u =>
    have e := (h.2 y (eventual_integrality_after_extension u)).trans (congrArg _ (pow_one _))
    ⟨fun z => (mul_pos h.1 (m y u).2.det_pos).ne (by rw [← e, z]; simp), e⟩⟩
theorem differentiable_germ_of_witt_condition {u : WittCoordinateLift g → ℂ} (h : SiegelGeometry.witt_function_condition u) : D.DifferentiablePointGerm fun y => u (τ y) := by
  choose f a e using exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.2
  choose φ c d using a
  have k : ∀ y ∈ D.X, (of fun i j => φ i j (D.co D.y₀ y)) = τ y := fun y v => Matrix.ext fun i j =>
    ((e i j y (eventual_integrality_after_extension v)).trans (d i j y v)).symm
  exact ⟨_, h.comp (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (c i)) (Set.forall_mem_image.2 fun y v =>
    (congrArg (· ∈ exi_130 g) (k y v)).mpr (m y v)), fun y v => congrArg u (k y v).symm⟩
theorem evaluation_estimate_of_even_weight (l : Sig_100 g M 𝒯) (h3 : 3 ∣ M) (antilinear_part_eq : Even b) (combine_algebra_blocks : analytic_polynomial_bound_3 g M b) {γ δ} (v : δ ∈ trace_span_of_paired_scalars g M) (t : ComplexPeriodPresentation τ γ δ) {y} (u : y ∈ D.X) {s : ℂ}
    (e : number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 δ.1 (τ y)) = s • number_field_evaluation_estimate M (τ y)) : s ^ (2 * b) * 𝒥 (arithmeticAction_1 γ y) ^ b = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ (p * b) * 𝒥 y ^ b := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  have d : ((3 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h3.mul_left 2)
  have c : polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ * 1 = 1 * polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ := (mul_one _).trans (one_mul _).symm
  rw [combine_algebra_blocks δ s _ (m y u) v e, pow_mul, ← mul_pow (_ ^ p)]
  rcases bs.symplectic_phase_eq δ v with h | h
  · rw [← exists_rational_intertwiner_of_weight_vanishing.eqv γ t.1 δ (fun i j => d.trans (h i j)) c (fun y u => t.2 y u.1) y (eventual_integrality_after_extension u), pow_one, mul_pow, mul_comm]
  · have n : ∀ σ, den (-δ.1) σ = -den δ.1 σ := fun σ => by
      rw [den, den, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]; rfl
    rw [← exists_rational_intertwiner_of_weight_vanishing.eqv γ t.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => d.trans ((h i j).neg_right.trans (dvd_of_eq (by
      simp only [Matrix.sub_apply, Matrix.neg_apply]; ring)))) c (fun y u => (t.2 y u.1).trans (by
        rw [SiegelGeometry.arithmeticAction_1, SiegelGeometry.arithmeticAction_1, n, inv_eq_right_inv ((neg_mul_neg _ _).trans (mul_nonsing_inv _
          ((((nondegenerate_matrix_conditions_hold g).2.1 δ).2 _ (m y u.1)).1.isUnit))), mul_neg, ← neg_mul, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]
        exact congrArg₂ (fun A B => (A * _ + B) * _) (neg_neg _).symm (neg_neg _).symm)) y (eventual_integrality_after_extension u), pow_one, n, det_neg, mul_pow, mul_pow,
      pow_right_comm, antilinear_part_eq.neg_one_pow, one_pow, one_mul, mul_comm]
omit exists_rational_intertwiner_of_weight_vanishing m

theorem bounded_basis_of_large_gap (lv : F.CanonicalHeights_1) {Λ} (h : CompatibleLieEmbedding τ M Λ) : Λ ≤ D.norm_kronecker_eq_mul 1 := fun γ u =>
  ((h.1 γ).1 u).elim fun _ v => RationalBoxApproximation.mem_unit_bound_of_transformation lv (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv v.2.1)

theorem is_algebraic_of_trdeg_eq (lv : F.CanonicalHeights_1) : polynomial_system_hypothesis := by
  rintro polynomial_bound_of_canonical_heights D g _ c τ M 𝒯 Λ p b 𝒥 affine_lie_morphism_of_torsion_fixed l h3 la - exi_122 antilinear_part_eq combine_algebra_blocks exists_rational_intertwiner_of_weight_vanishing ω _ ⟨𝒢, hG, rfl⟩
  have m := fun y u => (affine_lie_morphism_of_torsion_fixed y u).1.1
  obtain ⟨C, C0, hC⟩ := exists_norm_sq_det_identity exists_rational_intertwiner_of_weight_vanishing m
  obtain ⟨st, -, -, -, -, -, -, prepend_two_weights⟩ := binary_map_spec g M 𝒯 l
  have key : ∀ P ∈ 𝒢, ∀ T ∈ 𝒯, ∃ f, (∃ k ≤ p * b * (ω + 4 ^ g), IsForm_1 D.L D.y₀ Λ k f) ∧
      {x ∈ D.X | eval (number_field_evaluation_estimate M (τ x)) ((∏ i ∈ T, X i) * P) = 0} = projective_line_zero_count D f := fun P hP T hT => by
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (hG P hP).1
    obtain ⟨K, hK⟩ := cone_extension_bound l hT mul_106
    have a := prepend_two_weights _ _ ((homogeneous_theta_variable l hT).mul mul_106)
    refine ((polynomial_bound_of_canonical_heights D Λ (bounded_basis_of_large_gap lv la) (p * b * (4 ^ g + k)) _).2 ?_).imp fun f h => ⟨⟨_, Nat.mul_le_mul_left _ (by omega), h.1⟩, h.2⟩
    generalize (∏ i ∈ T, X i) * P = Q, 4 ^ g + k = n at a hK ⊢
    refine ⟨fun x => eval (number_field_evaluation_estimate M (τ x)) Q ^ (2 * b) * 𝒥 x ^ (b * n), (RationalBoxApproximation.integral_of_derivation_valuation_bounds D).mul_mem ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem (differentiable_germ_of_witt_condition exists_rational_intertwiner_of_weight_vanishing m a.integral_of_derivation_valuation_bounds) _)
      ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.1 _), fun γ v y u => ?_, ⟨(C ^ n * K) ^ b, fun y u => ?_⟩, Set.ext fun y => and_congr_right fun u => by
        simp only [mul_eq_zero, pow_ne_zero _ (hC y u).1, or_false, pow_eq_zero_iff (mul_ne_zero two_ne_zero exi_122.ne')]⟩
    · obtain ⟨δ, w, t⟩ := (la.1 γ).1 v
      obtain ⟨s, -, e⟩ := (st δ).1 w _ (m y u)
      have e1 := a.inv _ (m y u) _ (m _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv t.1 u)) s ((congrArg (number_field_evaluation_estimate M) (t.2 y u)).trans e)
      have e2 := congrArg (· ^ n) (evaluation_estimate_of_even_weight exists_rational_intertwiner_of_weight_vanishing m l h3 antilinear_part_eq combine_algebra_blocks w t u e)
      beta_reduce at e1 e2 ⊢
      rw [e1]
      linear_combination eval (number_field_evaluation_estimate M (τ y)) Q ^ (2 * b) * e2
    · have d := (m y u).2.det_pos
      refine le_of_eq_of_le (b := (C ^ n * (‖eval (number_field_evaluation_estimate M (τ y)) Q‖ ^ 4 * ((τ y).map im).det ^ n)) ^ b) ?_
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (m y u)) (by positivity)) _)
      rw [mul_left_comm, ← mul_pow C, ← (hC y u).2, norm_mul, norm_pow, norm_pow]
      ring
  choose! f f1 f2 using key
  refine ⟨Set.image2 f 𝒢 𝒯, Set.forall_mem_image2.2 f1, Set.ext fun y => and_congr_right fun u => Iff.trans ?_ Set.forall_mem_image2.symm⟩
  refine (and_iff_right (m y u)).trans (forall₂_congr fun P hP => ⟨fun e T hT => ((f2 P hP T hT).le ⟨u, by
    rw [map_mul, e, mul_zero]⟩).2, fun e => ?_⟩)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  obtain ⟨T, hT, n⟩ := bs.exists_bounded_eliminant_of_invariant_family _ (m y u)
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((f2 P hP T hT).ge ⟨u, e T hT⟩).2)).resolve_left (by simpa only [map_prod, eval_X] using n)

theorem polynomial_of_dehomogenization (lv : F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (homogeneous_system_of_integral_extension : Sym_100.etale_solution_specialization_lift) (exists_homogeneous_of_bounded_polynomial : Sym_100.dehomogenization_coeff_spec_1) : multivariate_elimination_condition_1 := by
  intro polynomial_bound_of_canonical_heights D g _ c τ M 𝒯 Λ p b 𝒥 affine_lie_morphism_of_torsion_fixed l h3 la p0 exi_122 antilinear_part_eq combine_algebra_blocks exists_rational_intertwiner_of_weight_vanishing k f₀ hf
  have m := fun y u => (affine_lie_morphism_of_torsion_fixed y u).1.1
  obtain ⟨C, C0, hC⟩ := exists_norm_sq_det_identity exists_rational_intertwiner_of_weight_vanishing m
  obtain ⟨f, f1, f2, ⟨C₀, map_ring_bifiltration_exp_mul_exp⟩, lie_bracket_matrix_intertwine⟩ := (polynomial_bound_of_canonical_heights D Λ (bounded_basis_of_large_gap lv la) k _).1 ⟨f₀, hf, rfl⟩
  obtain ⟨φ, a1, a2⟩ : D.DifferentiablePointGerm fun x => f x ^ (p * b) / 𝒥 x ^ (b * k) := (RationalBoxApproximation.integral_of_derivation_valuation_bounds D).mul_mem ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem f1 _)
    (RationalBoxApproximation.differentiable_germ_inv ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.1 _) fun y u => pow_ne_zero _ (hC y u).1)
  obtain ⟨B₀, T, d, _, -, ana_103, -, h⟩ := fr D
  obtain ⟨B, _, _, evr_100, -, -, blm_100⟩ := exists_homogeneous_of_bounded_polynomial _ _ _ _ _ c D.mem
  have e := fun y u => (h y u).2.2.2.2.2 _ (blm_100 _ _ (affine_lie_morphism_of_torsion_fixed y u)).1
  have e1 : ∀ y ∈ D.X, φ (T (B (τ y))) = f y ^ (p * b) / 𝒥 y ^ (b * k) := fun y u => (congrArg φ (e y u).1).trans (a2 y u).symm
  have on : ∀ σ ∈ SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds, ∃ y ∈ D.X, τ y = σ := fun σ u => (homogeneous_system_of_integral_extension _ _ _ _ _ c D.mem σ u).imp fun y v =>
    ⟨v.1, (coefficient_norm_estimate g).2.1 (m y v.1) u.1 ((affine_lie_morphism_of_torsion_fixed y v.1).2.trans v.2.2.symm)⟩
  refine ⟨fun σ => φ (T (B σ)), ⟨a1.comp (f := fun σ => T (B (of σ))) (fun σ u => ?_) fun σ u => ?_, fun σ u σ' u' s hs => ?_, ?_⟩,
    fun y u => ?_⟩
  · obtain ⟨y, v, w⟩ := on _ u
    exact ((ana_103 _).2 (w ▸ (e y v).2.elim fun _ z => z.2.2.trans_ne z.1)).differentiableAt.comp_differentiableWithinAt σ
      (differentiableOn_pi.2 (fun i => differentiableOn_pi.2 (evr_100 i)) σ u)
  · obtain ⟨y, v, w⟩ := on _ u
    exact ⟨y, v, (e y v).1.symm.trans (congrArg (fun σ => T (B σ)) w)⟩
  · obtain ⟨y, v, rfl⟩ := on _ u
    obtain ⟨y', v', rfl⟩ := on _ u'
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id l
    obtain ⟨δ, w, x⟩ := bs.sep _ u.1 _ u'.1 ⟨s, fun z => (binary_map_spec g M 𝒯 l).2.2.2.1 _ u'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, t⟩ := la.2 δ w y v y' v' x
    have v1 := RationalBoxApproximation.matrix_action_mem_of_maps_le lv t.1 v
    have e2 := congrArg (· ^ k) (evaluation_estimate_of_even_weight exists_rational_intertwiner_of_weight_vanishing m l h3 antilinear_part_eq combine_algebra_blocks w t v (x ▸ hs))
    beta_reduce at e2 ⊢
    rw [x, ← t.2 y v, e1 _ v1, e1 y v, f2 γ ((la.1 γ).2 ⟨δ, w, t⟩) y v, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero _ (hC _ v1).1) (pow_ne_zero _ (hC y v).1)]
    linear_combination (-f y ^ (p * b)) * e2
  · obtain ⟨C₁, _, _, _, p1, -, -, -, s⟩ := large_degree_power_bounds l
    refine ⟨√(|C₀| ^ (p * b) * (C₁ / C) ^ (b * k)), fun σ u => ?_⟩
    obtain ⟨y, v, rfl⟩ := on _ u
    have symmetric_shear_conjugation : 0 ≤ sum_100 D y := norm_nonneg _
    have n0 := norm_pos_iff.2 (hC y v).1
    beta_reduce
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by positivity), e1 y v, mul_assoc (_ ^ _)]
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (s _ u.1).1 (n := b * k))).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((map_ring_bifiltration_exp_mul_exp y v).trans (le_abs_self _)) _) (by positivity)))
    rw [show ((τ y).map im).det = ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p / C from eq_div_of_mul_eq C0.ne' ((mul_comm _ _).trans (hC y v).2.symm),
      norm_div, norm_pow, norm_pow, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · beta_reduce
    rw [e1 y u, lie_bracket_matrix_intertwine, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hC y u).1), pow_eq_zero_iff (mul_pos p0 exi_122).ne']
    exact (and_iff_right u).symm
end PolynomialMethods.B
