import P.NumberFieldCoordinateConditions_M89191
import P.CoordinateExtensionality_M29533
import P.ExistsBranchedFibersAndPullback_M45754
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.PrimeQuotientEstimate_M01167

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.PolynomialEvaluation_10
open finite_scale_index MvPolynomial K U.Pol_101

theorem finite_index_polynomial_criterion : analytic_field_condition_5 := fun n L J _ J' m M R r θ ζ a => by
  have h := quotient_relations_eq L m
  have h2 := mollify_congr L m
  obtain ⟨θ', p, q⟩ : ∃ θ', level_set_condition L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') (norm_kronecker_eq_mul L J') θ' M R ζ ∧
      evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') θ' = evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) θ := by
    rw [h, h2, kronecker_norm_invariant h]
    exact ⟨θ, (projective_image_criterion_1 L).1 a, rfl⟩
  refine ⟨θ', (projective_image_criterion_1 L).2 p, fun c k b => ?_⟩
  unfold derivation_scalar_integrality subgroup_growth_condition height_region_condition at b ⊢
  rwa [show con_100 L J' θ' = con_100 L J θ from q, h, kronecker_norm_invariant h, closed_invariant h h2, domain_pair_invariant h h2, valuation_extension_invariant h h2,
    dyadic_derivation_invariant h, subgroup_growth_eq h] at b

theorem homogeneous_eval_weight {D : IsHypersurfacePresentation} {M w j : ℕ} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, D.OrthogonalTripotentDecomposition M w (θ · i)) {P : MvPolynomial κ ℂ}
    (p : P.IsHomogeneous j) : D.OrthogonalTripotentDecomposition M (w * j) fun y => eval (θ y) P := ⟨RationalBoxApproximation.mv_polynomial_eval_mem (fun i => (h i).1) P, fun γ g y u => by
  have e : θ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map (Int.cast : ℤ → ℂ)) y ^ w • θ y := funext fun i => (h i).2 γ g y u
  simp only [e, is_admissible_matrix.homogeneous_ideal_vanishes_smul p, pow_mul]⟩
theorem positive_trace_of_monomials {B κ μ : Type} {Y : Set B} {θ : B → κ → ℂ} {Θ : B → μ → ℂ} {p : B → μ × μ → ℂ} {l : ℕ} (h : PositiveTraceInvolution Y θ Θ)
    (e : ∀ y ∈ Y, ∀ m, p y m = Θ y m.1 * Θ y m.2 ^ l) : PositiveTraceInvolution Y θ p := fun x u => by
  obtain ⟨o, t, d, P, a, b, c⟩ := h x u
  obtain ⟨j, o⟩ := Function.ne_iff.1 o
  have k : ∀ y ∈ Y, ∀ i, eval (p y) (rename (·, j) (P i)) = (Θ y j ^ l) ^ d * eval (Θ y) (P i) := fun y v i => by
    rw [eval_rename, ← is_admissible_matrix.homogeneous_ideal_vanishes_smul (a i)]
    exact congrArg (eval · _) (funext fun s => (e y v _).trans (mul_comm _ _))
  refine ⟨Function.ne_iff.2 ⟨(j, j), (e x u _).trans_ne (mul_ne_zero o (pow_ne_zero _ o))⟩, t, d, fun i => rename (·, j) (P i),
    fun i => (a i).rename_isHomogeneous, (k x u t).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) b), fun y v =>
      ⟨fun i => ?_, fun n => (c y v).2 (right_ne_zero_of_mul ((k y v t).symm.trans_ne n))⟩⟩
  rw [k y v, k y v, mul_left_comm, (c y v).1 i, mul_left_comm]
variable {R r l : ℕ} {ζ : ℂ}
theorem zero_free_polydisc_of_expression_bound {σ : Type} {P : MvPolynomial σ ℤ} (B : ContainsSpecialLinear_1 R) (h : PolynomialExpressionBound R P) : ZeroFreePolydisc R (map (algebraMap ℤ ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ _)).trans h.1, fun m => coeff_map (algebraMap ℤ ℂ) P m ▸ AckermannBounds_1.exists_int_eq_coordinate (h.2 m) (le_trans (by omega) B)⟩
theorem dependent_of_bounded_polynomial_root (B : ContainsSpecialLinear_1 R) {P : MvPolynomial Unit ℤ} (o : P ≠ 0) (h : PolynomialExpressionBound R P) (e : aeval (fun _ => ζ) P = 0) : is_dependent_over_set (A 2 R) ζ := by
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) (zero_free_polydisc_of_expression_bound B h) (Unit × ℂ) (fun a _ => a.2) _
  refine box_parametrization_principle.weighted_vanishing_transfer.1 Unit ℂ _ (NumberFieldPolynomials_5.exi_138 (j := 1) B) (bound_of_contains_special_linear B _) (bound_of_contains_special_linear B _) () ζ (·.elim)
    (projector_data_of_specialized_root (K.P.mono this.h (special_linear_bound_aux B _ (by decide))) ((eval_map _ _ _).trans e) (not_forall.1 fun k => o ?_)) ()
  exact map_injective (algebraMap ℤ ℂ) Int.cast_injective ((MvPolynomial.funext fun x => (k (x ())).trans (map_zero _).symm).trans (map_zero _).symm)
theorem bounded_polynomial_projection (B : ContainsSpecialLinear_1 R) (c : r ≤ R) (c' : l ≤ R) (z : is_dependent_over_set R ζ) {𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ)} (h : ∀ P ∈ 𝓔 ∪ 𝓧, PolynomialExpressionBound R P) :
    bounded_automorphy_condition (A 1 R) fun u : Fin r × Fin r → ℂ => ∃ (v : Option (Fin r) → ℂ) (s : ℂ), v none = ζ ∧
      ((∀ P : 𝓔, eval v (map (algebraMap ℤ ℂ) P.1) = 0) ∧ ∃ P : 𝓧, eval v (map (algebraMap ℤ ℂ) P.1) ≠ 0) ∧
        s ≠ 0 ∧ ∀ m, u m = s * (v (some m.1) * v (some m.2) ^ l) := by
  have : ScaleDominates (det_102 B) r 0 := ⟨c⟩
  have : ScaleDominates (det_102 B) l 0 := ⟨c'⟩
  have : K.BoundedProjectionData ℂ (det_102 B) ζ 1 := .reindex_bounded_family z
  have := fun P : 𝓔 => PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) (zero_free_polydisc_of_expression_bound B (h P.1 (.inl P.2)))
  have := fun P : 𝓧 => PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 B) (zero_free_polydisc_of_expression_bound B (h P.1 (.inr P.2)))
  exact bounded_relation_estimate B

theorem exi_104 (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (ch : RationalBoxApproximation.differential_continuity_condition_36) (nu : RationalBoxApproximation.finite_fiber_closure) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) : integral_form_condition := by
  rintro D M k₀ n θ r θ' R ζ M0 - ⟨⟨𝒯, b, one⟩, com_109, exists_valuation_comparison_family, -, full⟩ B h_le_427 dyadic_quadratic_valuation_bound
  classical
  have le : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 1 := fun _ u => RationalBoxApproximation.mem_unit_bound_of_transformation lv (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv u)
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, up, exi_145⟩ := RationalBoxApproximation.PadicComplexRealization.coordinate_extensionality lv fr ho le
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, h_arg_3400, f1, f2⟩ := dyadic_quadratic_valuation_bound.form
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 com_109
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 shifted_commutator_sandwich_eq_zero
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_mem_681 : ∀ i, D.OrthogonalTripotentDecomposition M (k + 1) (Θ · i) := fun i => ⟨(zero_free_polydisc_iff_ring_bifiltration D _ le).1 ⟨_, p1 i⟩, (p1 i).2.1⟩
  have map_ring_bifiltration_exp_mul_exp : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → Θ y = d F ^ (k + 1) • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have wei_121 := fun y F h => pow_ne_zero (k + 1) (d0 y F h)
  have cn : ∀ W ⊆ D.X, con_100 D.L D.y₀ θ' W = PeriodGrowthBounds W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (wei_121 y F h), by rw [map_ring_bifiltration_exp_mul_exp y F h, smul_smul, div_mul_cancel₀ _ (wei_121 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (has_deriv_at_linear_exp_action y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (wei_121 y F h), by rw [e, map_ring_bifiltration_exp_mul_exp y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ con_100 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose a a1 a2 using fun m : Fin r × Fin r => full (k + 1) _ (mul_comm (k + 1) (l + 1) ▸
    homogeneous_eval_weight h_mem_681 (add_comm 1 l ▸ (isHomogeneous_X ℂ m.1).mul (isHomogeneous_X_pow m.2 l)))
  have a3 : ∀ y ∈ D.X, ∀ m, exists_ball_eventually_regular a (θ y) m = Θ y m.1 * Θ y m.2 ^ l := fun y u m => (a2 m y u).symm.trans (by simp)
  have exists_uniform_adjoint_residual_bound : PositiveTraceInvolution D.X θ Θ := fun x u => by
    obtain ⟨T, v, o⟩ := b.model.exists_bounded_eliminant_of_invariant_family x u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T v)
    rw [Finset.prod_singleton] at o
    have : ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + 2 * (l + 1)) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
        ∀ y ∈ D.X, θ y t * (θ y i * θ y t ^ (2 * k)) * eval (Θ y) Q = eval (Θ y) P := fun i => by
      have g := homogeneous_eval_weight exists_valuation_comparison_family ((isHomogeneous_X ℂ t).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow t (2 * k))))
      rw [show (l + 1) * (1 + (1 + 2 * k)) = (k + 1) * (2 * (l + 1)) by ring] at g
      obtain ⟨f, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exi_145 _ _ g.1.1 g.2 (RationalBoxApproximation.PadicComplexRealization.filtered_independent_frame lv ch nu M0 b v (RationalBoxApproximation.mv_polynomial_eval_mem b.integral_of_derivation_valuation_bounds (X i * X t ^ (2 * k))).2 g.2 fun y => by simp)
      obtain ⟨e, P, Q, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := f2 _ f bracket_quadratic_form_le _ (mem x u)
      refine ⟨e, P, Q, s1, s2, mul_vec_eq_zero_of_det_ne_zero, fun y w => (has_deriv_at_linear_exp_action y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [map_ring_bifiltration_exp_mul_exp y F h, is_admissible_matrix.homogeneous_ideal_vanishes_smul s1, is_admissible_matrix.homogeneous_ideal_vanishes_smul s2, ← determinant_product_equations_of_pos y F h, definable_formula_exists_arrays y F h, pow_add _ e, pow_mul _ (k + 1)]
      simp only [map_mul, map_pow, eval_X]
      field_simp
    choose e P Q s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using this
    have q : ∀ y ∈ D.X, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) =
        θ y t * (θ y i * θ y t ^ (2 * k)) * ∏ j, eval (Θ y) (Q j) := fun y w i => by
      rw [map_mul, map_prod, ← determinant_product_equations_of_pos i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
    refine ⟨fun z => dyadic_quadratic_valuation_bound.ne (z ▸ mem x u), t, ∑ j, e j + 2 * (l + 1), fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
      (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o (mul_ne_zero o (pow_ne_zero _ o))) (Finset.prod_ne_zero_iff.2 fun j _ => mul_vec_eq_zero_of_det_ne_zero j)),
      fun y w => ⟨fun i => ?_, fun z => left_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
    · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
      exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
    · rw [q y w, q y w]; ring
  refine ⟨Θ, k + 1, a, h_arg_3400, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨shifted_commutator_sandwich_eq_zero, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, exists_uniform_adjoint_residual_bound⟩, positive_trace_of_monomials exists_uniform_adjoint_residual_bound a3, ?_⟩
  obtain ⟨P₀, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := dyadic_quadratic_valuation_bound.alg
  obtain ⟨𝓔, 𝓧, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := dyadic_quadratic_valuation_bound.eqn
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.expression_bound_condition_mono (bounded_polynomial_projection (l := l) (NumberFieldPolynomials_5.exi_138 (j := 2) B) (NumberFieldPolynomials_5.polynomial_sum_range_bound dyadic_quadratic_valuation_bound.card) (NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega)) (dependent_of_bounded_polynomial_root B z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype) fun P h =>
    ⟨NumberFieldPolynomials_5.polynomial_sum_range_bound (unit_equation_ratio_height_le P h).1, fun m => ((unit_equation_ratio_height_le P h).2 m).trans (Nat.cast_le.2 (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))⟩) (NumberFieldPolynomials_5.iterate_bound_add.trans_le (NumberFieldPolynomials_5.level_bound_mono (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, four_tuple_coordinates.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (four_tuple_coordinates.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (exists_ball_eventually_regular a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end PolynomialMethods.IntegralExtensionTheory.PolynomialEvaluation_10
