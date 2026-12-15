import P.PeriodGrowthBounds_M06183
import P.IsIntegralOfPrimeLocalTests_M85110

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid.Pol_101
open Matrix Complex MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H
open finite_scale_index.weight_submonoid hiding is_dependent_over_set
open finite_scale_index.weight_submonoid.P
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL analytic_condition_on_polynomials analytic_mv_polynomial_condition conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_refl conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration eval_frobenius_scaling)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open scoped IntermediateField

theorem matrix_descent_of_analytic_polynomial (kf : PolynomialMethods.weight_submonoid.cyclotomic_lifting_and_integral_generator) (g : PolynomialMethods.weight_submonoid.hypersurface_data) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (wz : analytic_mv_polynomial_condition) (pc : fib_100.joint_weight_filtration)
    (hk : fib_100.siegel_uniformization_of_galois_compatibility) : PolynomialMethods.weight_submonoid.matrix_descent_1 := fun F D C R k hI coordinate_bound_of_growth => by
  obtain ⟨sd, -, zeta, -, c, k₀, z, y, w, -, hq, -, -⟩ := hI
  obtain ⟨θ, a1, ist_101, e⟩ := (kf R sd.1).2.2.2
  have dou_100 : complex_valuation_condition C θ := ⟨ist_101, e.ge (IntermediateField.subset_adjoin ℚ {z : ℂ | PolynomialMethods.is_dependent_over_set R z} zeta)⟩
  have H := (g D C c k₀ w R z θ hq dou_100 e.ge).2.2
  have B := (C.base 3 three_pos dvd_rfl).1
  have transfer_of_algebraic_independent_images : ∀ γ x, D.automorphy_factor_pow_ne_zero_and_continuous γ x ^ k = D.automorphy_factor_pow_ne_zero_and_continuous γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((coordinate_bound_of_growth i).2 γ a x b).symm.trans ((coordinate_decomposition w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ exists_bounded_polynomial_coefficients)
    obtain ⟨I, hI⟩ : ∃ I, finite_scale_index.fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ exists_bounded_polynomial_coefficients).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, exists_rational_intertwiner_of_weight_vanishing C i₀ x ^ d * exists_rational_intertwiner_of_weight_vanishing C i x = a := fun i => by
      have f := tripotent_decomposition_mul (tripotent_decomposition_pow (coordinate_decomposition w i₀) d) (coordinate_decomposition w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← local_parameter, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), BoundedIntegralSolution.homogeneous_ideal_vanishes_smul a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((det_scaled_derivations c hc ce cn (F := exists_rational_intertwiner_of_weight_vanishing C ∘ I) exists_bounded_polynomial_coefficients
      (tripotent_decomposition_pow (coordinate_decomposition w i₀) d).1.1 fun _ => (coordinate_decomposition w _).1.1).symm.trans ((auxiliary_degree_bound_congr c (F' := fun l _ => a (I l)) (fun l => ha _)
        exists_bounded_polynomial_coefficients).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := exists_fraction_of_adjoin_eq c hc ce exists_bounded_polynomial_coefficients
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.exi_101 D.y₀)ᵀ * scaled_mul_mem_filtration D.L ℂ * 1 = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← holds_after_finite_extension.AnalyticContinuation_1.pairing_matrix_transform, ← holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (det_is_unit_1 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, e2]
  refine ⟨θ, a1, ist_101.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (fib_100.graded_matrix_ring C) (fib_100.graded_matrix_ring C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, exists_uniform_adjoint_residual_bound⟩ := C.inv _ _ _ _ m
  have c1 : fib_100.representation_sequence_condition u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : fib_100.representation_sequence_condition v := (C.wf _ _ _ _ m').2.2.2.1
  have := fib_100.map_ad_mul_transform (v := fun _ => 1) fun N p => fib_100.reverse_mul_congruent_one (exists_uniform_adjoint_residual_bound N p)
  rw [fib_100.surjective_intertwiner_comp_automorphism, fib_100.assemble_one_eq_one] at this
  obtain rfl : β = β' := fib_100.rational_matrix_cast_injective (by
    rw [← mul_one (fib_100.map_mod_principal β), ← this, ← mul_assoc, ← (fib_100.scaled_compatibility_iff_intertwines c1 c2).1 l, (fib_100.scaled_compatibility_iff_intertwines c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, conjugate_period_lattice_refl⟩
  rw [transfer_of_algebraic_independent_images, transfer_of_algebraic_independent_images, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end PolynomialMethods.weight_submonoid.Pol_101
