import P.TrdegOfIndependentCoordinatePolynomial_M61239

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector.valuation_exponent_multiple_of_eight
variable {n : ℕ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem exists_approx_of_decomposition_invariant (L : E n →L[ℝ] F) (w : E n) : L w = ∑ k, (((w k).re : ℂ) • L (Pi.single k 1) + ((w k).im : ℂ) • L (Pi.single k I)) := by
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_smul, coe_smul, ← map_smul, ← map_smul, ← map_add, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
  simp
theorem exp (L : E n →L[ℝ] F) (w : E n) :
    (1 / 2 : ℂ) • (L w + I • L (I • w)) = ∑ k, starRingEnd ℂ (w k) • (1 / 2 : ℂ) • (L (Pi.single k 1) + I • L (Pi.single k I)) := by
  rw [exists_approx_of_decomposition_invariant L w, exists_approx_of_decomposition_invariant L (I • w), Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : starRingEnd ℂ (w k) = (w k).re - (w k).im * I := Complex.ext (by simp) (by simp)
  rw [e, Pi.smul_apply, smul_eq_mul, I_mul_re, I_mul_im, ofReal_neg]
  match_scalars
  · ring
  · linear_combination ((w k).im / 2 : ℂ) * I_mul_I
theorem polynomial_expression_bound_map_of_monomials {f : E n → F} {y : E n} (h : DifferentiableAt ℝ f y) : DifferentiableAt ℂ f y ↔ ∀ w, fderiv ℝ f y (I • w) = I • fderiv ℝ f y w := by
  rw [differentiableAt_iff_restrictScalars ℝ h]
  generalize fderiv ℝ f y = L
  refine ⟨by rintro ⟨g, rfl⟩ w; exact g.map_smul I w, fun k => ⟨⟨⟨⟨L, L.map_add⟩, fun c w => ?_⟩, L.continuous⟩, rfl⟩⟩
  change L (c • w) = c • L w
  conv_lhs => rw [← re_add_im c, add_smul, mul_smul, coe_smul, coe_smul, map_add, map_smul, map_smul, k, ← coe_smul, ← coe_smul, ← mul_smul, ← add_smul, re_add_im]
theorem mat_110 (a b : F) : (1 / 2 : ℂ) • (a + I • b) = 0 ↔ b = I • a := by
  rw [smul_eq_zero_iff_right (by norm_num)]
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  · rintro rfl
    rw [smul_smul, I_mul_I, neg_smul, one_smul, add_neg_cancel]
theorem siegel_lattice_integrality {f : E n → F} {y : E n} (h : DifferentiableAt ℝ f y) : DifferentiableAt ℂ f y ↔ ∀ k, exists_simple_lie_algebra_realization k f y = 0 := by
  rw [polynomial_expression_bound_map_of_monomials h]
  refine ⟨fun a k => (mat_110 _ _).2 (by rw [← a, ← Pi.single_smul, smul_eq_mul, mul_one]), fun a w => (mat_110 _ _).1 ?_⟩
  rw [exp]
  exact Finset.sum_eq_zero fun k _ => (congrArg _ (a k)).trans (smul_zero _)
end
theorem antilinear_part_apply_1 (L : E n →L[ℝ] E n) (w : E n) : dist_le_of_approximates_linear L w = (1 / 2 : ℂ) • (L w + I • L (I • w)) := by
  have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
  rw [this, coe_smul]
  rfl
theorem complex_differentiable_iff_antilinear_zero {W : E n → E n} {y : E n} (h : DifferentiableAt ℝ W y) : (DifferentiableAt ℂ W y ↔ dist_le_of_approximates_linear (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ is_admissible_operator (fderiv ℝ W y)) ∧ ∀ w, dist_le_of_approximates_linear (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • exists_simple_lie_algebra_realization k W y :=
  ⟨(polynomial_expression_bound_map_of_monomials h).trans ⟨fun a => ContinuousLinearMap.ext fun w => (antilinear_part_apply_1 _ w).trans ((mat_110 _ _).2 (a w)), fun a w => (mat_110 _ _).1 ((antilinear_part_apply_1 _ w).symm.trans (by rw [a]; rfl))⟩,
    polynomial_expression_bound_map_of_monomials h, fun w => (antilinear_part_apply_1 _ w).trans (exp _ w)⟩
theorem exists_homogeneous_of_bounded_polynomial (φ : E n → ℂ) (y : E n) : fderiv ℝ φ y = ∑ k, (dependent_pair_germ_bound k φ y • derivation_eq_on_transcendence_basis k + exists_simple_lie_algebra_realization k φ y • exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [exists_approx_of_decomposition_invariant _ w, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : starRingEnd ℂ (w k) = (w k).re - (w k).im * I := Complex.ext (by simp) (by simp)
  change _ = dependent_pair_germ_bound k φ y * w k + exists_simple_lie_algebra_realization k φ y * starRingEnd ℂ (w k)
  rw [e]
  nth_rewrite 3 [← re_add_im (w k)]
  simp only [dependent_pair_germ_bound, exists_simple_lie_algebra_realization, smul_eq_mul]
  linear_combination ((w k).im * fderiv ℝ φ y (Pi.single k I)) * I_mul_I

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)
def evaluation_hom_condition : (E n →L[ℝ] V) →+ V := .mk' (fun T => ∑ j, G.a j ((1 / 2 : ℂ) • (T (Pi.single j 1) - I • T (Pi.single j I))) +
    ∑ j, G.b j ((1 / 2 : ℂ) • (T (Pi.single j 1) + I • T (Pi.single j I)))) fun T T' => by
  simp only [ContinuousLinearMap.add_apply, smul_add, smul_sub, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel
theorem is_homogeneous_det_1 (f : E n → V) (y : E n) : G.deriv_adjoint_exponential f y = evaluation_hom_condition G (fderiv ℝ f y) := rfl
theorem deriv_eq_sum_of_weighted_sum {ι : Type} [Fintype ι] {f : ι → E n → V} {y : E n} (h : ∀ i, ContDiffAt ℝ ∞ (f i) y) : G.deriv_adjoint_exponential (fun z => ∑ i, f i z) y = ∑ i, G.deriv_adjoint_exponential (f i) y := by
  rw [is_homogeneous_det_1, fderiv_fun_sum fun i _ => (h i).differentiableAt (by simp), map_sum]
  rfl
theorem is_algebraic_of_mem_adjoin_1 (A : V →L[ℂ] V) {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => A (f z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem affine_lie_morphism_of_torsion_fixed (g : transform_compatible n) (u : V) : G.L g u = ∑ p : Fin n × Fin n, (I * g p.1 p.2) • G.a p.1 (G.b p.2 u) := by
  simp [ExteriorOperatorData.L, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
theorem ac (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) := eq_neg_of_add_eq_zero_left (congrArg (· u) (G.eval_product_coeff_relation ξ ζ))
theorem eval_sum_smul_basis (c : Fin n → ℂ) (u : V) : G.e (∑ j, c j • derivation_eq_on_transcendence_basis j) u = ∑ j, c j • G.a j u := by simp [ExteriorOperatorData.a]

variable [FiniteDimensional ℂ V] (dl : differential_continuity_condition_3)
include dl
theorem differential_anticommutes_with_action (ξ : E n →L[ℝ] ℂ) {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ f y) : G.deriv_adjoint_exponential (fun z => G.e ξ (f z)) y = -G.e ξ (G.deriv_adjoint_exponential f y) := by
  simpa only [ξ.fderiv] using ((dl n V G f y h).2.2.2.2.2.2.2.2.2.1 ξ ξ.contDiff.contDiffAt).2
theorem signed_level_set_estimate {φ : E n → ℂ} {f : E n → V} {y : E n} (a : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    G.deriv_adjoint_exponential (fun z => φ z • f z) y = φ y • G.deriv_adjoint_exponential f y + G.e (fderiv ℝ φ y) (f y) := ((dl n V G f y h).2.2.2.2.2.2.2.2.2.1 φ a).1
theorem tendsto_of_flat_valuation_transfer {g : transform_compatible n} {θ : E n → Fin n → ℂ} {y : E n} (a : ContDiffAt ℝ ∞ θ y)
    (b : ∀ j k, exists_simple_lie_algebra_realization k (fun z => θ z j) y = g j k ∧ dependent_pair_germ_bound k (fun z => θ z j) y = dependent_pair_germ_bound j (fun z => θ z k) y) {f : E n → V} (h : ContDiffAt ℝ ∞ f y) :
    G.deriv_adjoint_exponential (fun z => G.e (∑ j, θ z j • derivation_eq_on_transcendence_basis j) (f z)) y + G.e (∑ j, θ y j • derivation_eq_on_transcendence_basis j) (G.deriv_adjoint_exponential f y) = I • G.L g (f y) := by
  have a' := contDiffAt_pi.1 a
  simp only [eval_sum_smul_basis]
  rw [deriv_eq_sum_of_weighted_sum G (f := fun j z => θ z j • G.a j (f z)) fun j => (a' j).smul (is_algebraic_of_mem_adjoin_1 _ h), ← Finset.sum_add_distrib, affine_lie_morphism_of_torsion_fixed, Finset.smul_sum, Fintype.sum_prod_type]
  have z : ∑ j, ∑ k, dependent_pair_germ_bound k (fun z => θ z j) y • G.a k (G.a j (f y)) = 0 := by
    refine (smul_eq_zero_iff_right (two_ne_zero' ℂ)).1 ?_
    rw [two_smul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by rw [(b j k).2, ExteriorOperatorData.a, ExteriorOperatorData.a, ac G (derivation_eq_on_transcendence_basis j), smul_neg, neg_add_cancel]
  rw [← zero_add (∑ j, ∑ k, _), ← z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [signed_level_set_estimate G dl (a' j) (is_algebraic_of_mem_adjoin_1 _ h), ExteriorOperatorData.a, differential_anticommutes_with_action G dl _ h, exists_homogeneous_of_bounded_polynomial, smul_neg, neg_add_cancel_comm, map_sum, ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, (b j k).1, ac G (exists_alg_equiv_of_fixed_values _), smul_smul,
    ← mul_assoc, I_mul_I, neg_one_mul, neg_smul, smul_neg]
  rfl
theorem exists_rescaled_parameter_bounds {g : E n → transform_compatible n} {y : E n} (a : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) {f : E n → V} (h : ContDiffAt ℝ ∞ f y) : G.deriv_adjoint_exponential (fun z => G.L (g z) (f z)) y =
    G.L (g y) (G.deriv_adjoint_exponential f y) + ∑ p : Fin n × Fin n, G.e (fderiv ℝ (fun z => I * g z p.1 p.2) y) (G.a p.1 (G.b p.2 (f y))) := by
  simp only [affine_lie_morphism_of_torsion_fixed]
  rw [deriv_eq_sum_of_weighted_sum G (f := fun (p : Fin n × Fin n) z => (I * g z p.1 p.2) • G.a p.1 (G.b p.2 (f z))) fun p => (contDiffAt_const.mul (a p.1 p.2)).smul (is_algebraic_of_mem_adjoin_1 _ (is_algebraic_of_mem_adjoin_1 _ h)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [signed_level_set_estimate G dl (contDiffAt_const.mul (a p.1 p.2)) (is_algebraic_of_mem_adjoin_1 _ (is_algebraic_of_mem_adjoin_1 _ h)), ExteriorOperatorData.a, differential_anticommutes_with_action G dl _ (is_algebraic_of_mem_adjoin_1 _ h), ExteriorOperatorData.b, differential_anticommutes_with_action G dl _ h, map_neg, neg_neg]
theorem wedge_derivative_formula (g : E n → transform_compatible n) (θ : E n → Fin n → ℂ) (y₀ : E n) (p : local_matrix_coordinate_condition g θ y₀) : ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.deriv_adjoint_exponential (fun z => G.e (∑ j, θ z j • derivation_eq_on_transcendence_basis j) (f z)) y + G.e (∑ j, θ y j • derivation_eq_on_transcendence_basis j) (G.deriv_adjoint_exponential f y) = I • G.L (g y) (f y) ∧
      G.deriv_adjoint_exponential (fun z => G.L (g z) (f z)) y = G.L (g y) (G.deriv_adjoint_exponential f y) := by
  filter_upwards [Eventually.eventually_nhds p] with y q
  obtain ⟨a, b⟩ := q.self_of_nhds
  have s : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y := fun j k => by
    have d : ContDiffAt ℝ ∞ (fderiv ℝ fun z => θ z j) y := (contDiffAt_pi.1 a j).fderiv_right (by simp)
    exact (((d.clm_apply contDiffAt_const).add ((d.clm_apply contDiffAt_const).const_smul I)).const_smul (1 / 2 : ℂ)).congr_of_eventuallyEq
      (q.mono fun z h => (h.2 j k).1.symm)
  refine ⟨s, fun f h => ⟨tendsto_of_flat_valuation_transfer G dl a b h, ?_⟩⟩
  have c0 : ∀ z, G.deriv_adjoint_exponential (fun _ => f y) z = 0 := fun z => by rw [is_homogeneous_det_1, fderiv_fun_const, Pi.zero_apply, map_zero]
  have t := exists_rescaled_parameter_bounds G dl s (f := fun _ => f y) contDiffAt_const
  have cont_diff_at_smul_fderiv_apply : ContDiffAt ℝ ∞ (fun z => G.e (∑ j, θ z j • derivation_eq_on_transcendence_basis j) (f y)) y := by
    simp only [eval_sum_smul_basis]
    exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 a j).smul contDiffAt_const
  obtain ⟨d1, d2, d3, -⟩ := dl n V G _ y cont_diff_at_smul_fderiv_apply
  have e : (fun z => G.L (g z) (f y)) =ᶠ[𝓝 y] fun z => -I • G.deriv_adjoint_exponential (fun z => G.e (∑ j, θ z j • derivation_eq_on_transcendence_basis j) (f y)) z := q.mono fun z u => by
    have := tendsto_of_flat_valuation_transfer G dl u.1 u.2 (f := fun _ => f y) contDiffAt_const
    rw [c0, map_zero, add_zero] at this
    simp only [this, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  rw [is_homogeneous_det_1, e.fderiv_eq, ← is_homogeneous_det_1, signed_level_set_estimate G dl (φ := fun _ => -I) (f := G.deriv_adjoint_exponential _) contDiffAt_const (d1.add d2), d3, c0, fderiv_fun_const] at t
  simp only [smul_zero, Pi.zero_apply, map_zero, ContinuousLinearMap.zero_apply, zero_add] at t
  rw [exists_rescaled_parameter_bounds G dl s h, ← t, add_zero]

end ProjectiveVarieties_1.centralizes_rational_vector.valuation_exponent_multiple_of_eight
