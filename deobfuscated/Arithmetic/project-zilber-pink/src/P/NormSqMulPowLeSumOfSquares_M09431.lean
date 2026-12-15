import P.LieFactorIsomorphism_M84930
import P.ExistsAnalyticInverseAdd_M15253

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialPresentation.ArithmeticExtensions
open finite_scale_index MvPolynomial PolynomialSpan_4 IntegralExtensionTheory.PolynomialEvaluation_10
open IntegralExtensionTheory (PeriodGrowthBounds exists_ball_eventually_regular PositiveTraceInvolution)
open RationalBoxApproximation (AdicLiftingConditions)
variable {D : IsHypersurfacePresentation} {M k r : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))}
theorem ranked_value_space_of_polynomial_relations (wt : RationalBoxApproximation.DifferentialHeightData D M θ k) (i) : AdicLiftingConditions D (D.norm_kronecker_eq_mul M) k (θ · i) := fun γ g y v => by
  have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
  rw [Nat.mul_one] at this
  exact this
theorem norm_sq_mul_pow_le_sum_of_squares (lv : finite_scale_index.F.CanonicalHeights_1) (ch : RationalBoxApproximation.differential_continuity_condition_36) (nu : RationalBoxApproximation.finite_fiber_closure) (M0 : 0 < M) (bs : D.Base M θ 𝒯) (wt : RationalBoxApproximation.DifferentialHeightData D M θ k) {p} (v : {p} ∈ 𝒯) {n : ℕ}
    {f : _ → ℂ} {E : ℝ} (h : ∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ n)) : analytic_on_complex_ball.has_normalized_inverse_data D (k * (n + 1)) f := by
  have : ∀ i, analytic_on_complex_ball.has_normalized_inverse_data D (k * (n + 1)) fun y => θ y p * θ y i ^ n := fun i => RationalBoxApproximation.PadicComplexRealization.filtered_independent_frame lv ch nu M0 bs v (RationalBoxApproximation.mv_polynomial_eval_mem bs.integral_of_derivation_valuation_bounds (X i ^ n)).2
    (fun γ g y v => by have := fun i => ranked_value_space_of_polynomial_relations wt i γ g y v; simp only [this]; ring) fun y => by simp
  choose c hc using fun i => RationalBoxApproximation.derivative_bounds_iff_list.1 (this i)
  refine RationalBoxApproximation.derivative_bounds_iff_list.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
  have : Nonempty (Fin r) := ⟨p⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
  refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
  rw [norm_mul, norm_pow]
  ring
theorem tendsto_of_flat_valuation_transfer {B ι μ : Type} [Finite ι] {Y : Set B} {ξ : B → ι → ℂ} {Θ : B → μ → ℂ} {N : ℕ} (h : ∀ x ∈ Y, Θ x ≠ 0 ∧ ξ x ≠ 0 ∧ ∃ χ : B → ℂ, χ x ≠ 0 ∧
    ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial μ ℂ), P.IsHomogeneous (e + N) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
      ∀ y ∈ Y, χ y * ξ y i * eval (Θ y) Q = eval (Θ y) P) : PositiveTraceInvolution Y ξ Θ := fun x u => by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, χ, o, h⟩ := h x u
  obtain ⟨t, b⟩ := Function.ne_iff.1 b
  choose e P Q s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using h
  have q : ∀ y ∈ Y, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) = χ y * ξ y i * ∏ j, eval (Θ y) (Q j) := fun y w i => by
    rw [map_mul, map_prod, ← determinant_product_equations_of_pos i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
  refine ⟨a, t, ∑ j, e j + N, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
    (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o b) (Finset.prod_ne_zero_iff.2 fun j _ => mul_vec_eq_zero_of_det_ne_zero j)),
    fun y w => ⟨fun i => ?_, fun z => right_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
  · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
    exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
  · rw [q y w, q y w]; ring
theorem finite_condition_of_canonical_heights (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (ch : RationalBoxApproximation.differential_continuity_condition_36) (nu : RationalBoxApproximation.finite_fiber_closure) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) : bounded_witness_of_norm_domination := by
  rintro D M k n θ 𝒯 M0 - b wt on Γ lm j m η r θ' s R ζ eventually_eq_of_equal_invariants exists_monic_division_degree_bound B projective_family_weight_2 ⟨-, integral_polynomial_instance, full⟩ ⟨E, hE⟩ dyadic_quadratic_valuation_bound
  have le : Γ ≤ D.norm_kronecker_eq_mul 1 := fun _ u => RationalBoxApproximation.mem_unit_bound_of_transformation lv (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv (lm u))
  obtain ⟨d, d0, has_deriv_at_linear_exp_action, up, exi_145⟩ := RationalBoxApproximation.PadicComplexRealization.coordinate_extensionality lv fr ho le
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, h_le_427, f1, f2⟩ := dyadic_quadratic_valuation_bound.form
  obtain ⟨c, hj⟩ := (Nat.dvd_factorial shifted_commutator_sandwich_eq_zero h_le_427).trans exists_monic_division_degree_bound
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos wt.1 (Nat.pos_of_mul_pos_left (hj ▸ eventually_eq_of_equal_invariants : 0 < k' * c)))
  have e1 : k * j = k' * (l + 1) := by rw [hj, ← hl]; ring
  have lR : l ≤ R := by have := Nat.le_mul_of_pos_left (l + 1) shifted_commutator_sandwich_eq_zero; omega
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_mem_681 : ∀ i, (Θ · i) ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D := fun i => (zero_free_polydisc_iff_ring_bifiltration D _ le).1 ⟨_, p1 i⟩
  have map_ring_bifiltration_exp_mul_exp : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → Θ y = d F ^ k' • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have wei_121 := fun y F h => pow_ne_zero k' (d0 y F h)
  have cn : ∀ W ⊆ D.X, con_100 D.L D.y₀ θ' W = PeriodGrowthBounds W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (wei_121 y F h), by rw [map_ring_bifiltration_exp_mul_exp y F h, smul_smul, div_mul_cancel₀ _ (wei_121 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (has_deriv_at_linear_exp_action y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (wei_121 y F h), by rw [e, map_ring_bifiltration_exp_mul_exp y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ con_100 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose α a2 using fun m : Fin r × Fin r => full (fun y => Θ y m.1 * Θ y m.2 ^ l) (mul_mem (h_mem_681 m.1) (pow_mem (h_mem_681 m.2) l) :) fun γ g y v => by
    have := fun i => (p1 i).2.1 γ g y v
    simp only [this, e1]; ring
  obtain ⟨a, a1, a3⟩ : ∃ a : Fin r × Fin r → MvPolynomial (Fin m) ℂ, (∀ m, (a m).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ∀ m, exists_ball_eventually_regular a (η y) m = Θ y m.1 * Θ y m.2 ^ l := ⟨fun m => ∑ i, C (α m i) * X i,
    fun m => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun y u m => Eq.trans (by simp [exists_ball_eventually_regular, dotProduct]) (a2 m y u).symm⟩
  have exists_rational_intertwiner_of_weight_vanishing : ∀ i, (θ · i) ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D := b.integral_of_derivation_valuation_bounds
  have exists_uniform_adjoint_residual_bound : ∀ (ι : Type) [Finite ι] (ξ : complex_coordinate_condition D.n ℝ → ι → ℂ) (w : ℕ) (E : ℝ), w < 3 * j → (∀ i, (ξ · i) ∈ RationalBoxApproximation.integral_of_derivation_valuation_bounds D ∧ AdicLiftingConditions D Γ (k * w) (ξ · i)) →
      (∀ y ∈ D.X, (∀ i, ‖ξ y i‖ ≤ E * ‖θ y‖ ^ w) ∧ ∀ p, {p} ∈ 𝒯 → ξ y = 0 → θ y p = 0) → PositiveTraceInvolution D.X ξ Θ := fun ι _ ξ w E lt h h' =>
    tendsto_of_flat_valuation_transfer (N := 3 * (l + 1)) fun x u => by
      obtain ⟨T, v, o⟩ := b.model.exists_bounded_eliminant_of_invariant_family x u
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (on T v)
      rw [Finset.prod_singleton] at o
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt lt
      refine ⟨fun z => dyadic_quadratic_valuation_bound.ne (z ▸ mem x u), mt ((h' x u).2 t v) o, fun y => θ y t ^ (z + 1), pow_ne_zero _ o, fun i => ?_⟩
      obtain ⟨f, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exi_145 (fun y => θ y t ^ (z + 1) * ξ y i) (k * (w + z + 1)) (mul_mem (pow_mem (exists_rational_intertwiner_of_weight_vanishing t).1 _) (h i).1 : _ ∈ RationalBoxApproximation.integral_of_derivation_valuation_bounds D)
        (fun γ g y v => by have := ranked_value_space_of_polynomial_relations wt t γ (lm g) y v; have := (h i).2 γ g y v; simp only [*]; ring) (norm_sq_mul_pow_le_sum_of_squares lv ch nu M0 b wt v (E := E) fun y v => by
          rw [norm_mul, norm_pow, pow_succ', mul_assoc, pow_add, ← mul_assoc E, mul_comm (E * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ t) _) ((h' y v).1 i) (norm_nonneg _)
            (by positivity)) (norm_nonneg _))
      rw [show k * (w + z + 1) = k' * (3 * (l + 1)) by rw [← hz, mul_left_comm, e1, mul_left_comm]] at bracket_quadratic_form_le definable_formula_exists_arrays
      obtain ⟨e, P, Q, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := f2 _ f bracket_quadratic_form_le _ (mem x u)
      refine ⟨e, P, Q, s1, s2, mul_vec_eq_zero_of_det_ne_zero, fun y w => (has_deriv_at_linear_exp_action y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [map_ring_bifiltration_exp_mul_exp y F h, is_admissible_matrix.homogeneous_ideal_vanishes_smul s1, is_admissible_matrix.homogeneous_ideal_vanishes_smul s2, ← determinant_product_equations_of_pos y F h, definable_formula_exists_arrays y F h, pow_add _ e, pow_mul _ k']
      field_simp
  have ist_101 := exists_uniform_adjoint_residual_bound _ η j E (by omega) (fun i => ⟨(integral_polynomial_instance i).1.1, (integral_polynomial_instance i).2⟩) fun y u => ⟨fun i => (norm_le_pi_norm _ i).trans (hE y u), fun p _ z => by
    obtain ⟨c, h⟩ := full (fun y => θ y p ^ j) (pow_mem (exists_rational_intertwiner_of_weight_vanishing p) j :) fun γ g y v => by
      have := ranked_value_space_of_polynomial_relations wt p γ (lm g) y v
      simp only [this]; ring
    exact pow_eq_zero_iff eventually_eq_of_equal_invariants.ne' |>.1 ((h y u).trans (z ▸ dotProduct_zero c))⟩
  refine ⟨Θ, l, a, lR, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨one_pos, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, ist_101⟩, positive_trace_of_monomials ist_101 a3, ?_, exists_uniform_adjoint_residual_bound _ _ 2 1 (by omega) ?_ fun y u => ⟨?_, fun p v z =>
      mul_self_eq_zero.1 ((congrArg (· * θ y p) (pow_one _).symm).trans (congrFun z (⟨p, v⟩, .inl p)))⟩⟩
  rotate_left
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    refine ⟨(mul_mem (pow_mem (exists_rational_intertwiner_of_weight_vanishing p).1 1) (exists_rational_intertwiner_of_weight_vanishing i).1 : _ ∈ RationalBoxApproximation.integral_of_derivation_valuation_bounds D), fun γ g y v => ?_⟩
    have := fun i => ranked_value_space_of_polynomial_relations wt i γ (lm g) y v
    simp only [mixed_monomial_coordinate, Sum.elim_inl, this]; ring
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    show ‖θ y p ^ 1 * θ y i‖ ≤ _
    rw [norm_mul, pow_one, one_mul, sq]
    gcongr <;> exact norm_le_pi_norm _ _
  obtain ⟨P₀, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := dyadic_quadratic_valuation_bound.alg
  obtain ⟨𝓔, 𝓧, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := dyadic_quadratic_valuation_bound.eqn
  replace projective_family_weight_2 : s ≤ R := by omega
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.expression_bound_condition_mono (bounded_polynomial_projection (l := l) (NumberFieldPolynomials_5.exi_138 (j := 2) B) (NumberFieldPolynomials_5.polynomial_sum_range_bound (dyadic_quadratic_valuation_bound.card.trans projective_family_weight_2)) (NumberFieldPolynomials_5.polynomial_sum_range_bound lR)
    (dependent_of_bounded_polynomial_root B z0 ⟨map_zeta_ratio_inv_action.1.trans projective_family_weight_2, fun m => (map_zeta_ratio_inv_action.2 m).trans (Nat.cast_le.2 projective_family_weight_2)⟩ determinant_product_equations_of_fintype) fun P h =>
    ⟨NumberFieldPolynomials_5.polynomial_sum_range_bound ((unit_equation_ratio_height_le P h).1.trans projective_family_weight_2), fun m => ((unit_equation_ratio_height_le P h).2 m).trans (Nat.cast_le.2 (NumberFieldPolynomials_5.polynomial_sum_range_bound projective_family_weight_2))⟩) (NumberFieldPolynomials_5.iterate_bound_add.trans_le (NumberFieldPolynomials_5.level_bound_mono (k := 9) (by omega)))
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
end PolynomialMethods.PolynomialPresentation.ArithmeticExtensions
