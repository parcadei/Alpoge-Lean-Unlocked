import P.IntegralFieldRealization_M64320
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.FiniteSpan
open finite_scale_index
open RationalBoxApproximation (AdicLiftingConditions)
open analytic_on_complex_ball (local_parameter height_estimate_of_quartic_duplication smooth_continuity_condition_2 analytic_matrix_hypothesis)
open analytic_on_complex_ball.P (matrix_action_mem_of_maps_le matrix_mul_action_eq_comp_apply local_parameter_mul valuation_subring_coordinate_criterion exists_bounded_polynomial_coefficients)

section
variable {D : IsHypersurfacePresentation} {w : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {γ δ : matrix_transformation_group D.n} (cn : smooth_continuity_condition_2)
include cn
theorem slash_action_transform (h : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) : height_estimate_of_quartic_duplication D δ w f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w * height_estimate_of_quartic_duplication D (δ * γ) w f y := by
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, matrix_mul_action_eq_comp_apply, local_parameter_mul, (valuation_subring_coordinate_criterion cn h hy).2.1, mul_pow, ← mul_div_assoc, mul_comm (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w),
    mul_div_mul_right _ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn h hy).1)]
theorem transform_mul_left_invariant {Γ : Subgroup (matrix_transformation_group D.n)} (l : AdicLiftingConditions D Γ w f) (m : δ ∈ Γ) (d : real_matrix_condition D.L D.y₀ δ) (h : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) :
    height_estimate_of_quartic_duplication D (δ * γ) w f y = height_estimate_of_quartic_duplication D γ w f y := by
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, matrix_mul_action_eq_comp_apply, local_parameter_mul, (valuation_subring_coordinate_criterion cn h hy).2.1, mul_pow, l δ m _ (matrix_action_mem_of_maps_le h hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn d (matrix_action_mem_of_maps_le h hy)).1)]
end

theorem is_unit_of_specialized_block_matrix {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem finite_bound_of_canonical_heights (cn : smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) : exists_iterate_growth_bounds := fun D M w d Γ le _ reindex_sigma_of_admissible dim sep => by
  have weighted_projectors_mul_inverse : ∀ g : D.norm_kronecker_eq_mul M, real_matrix_condition D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, dyadic_quadratic_valuation_bound, f, a, b⟩ := is_unit_of_specialized_block_matrix D.X (fun φ => φ ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.norm_kronecker_eq_mul M)
  let φ : D.norm_kronecker_eq_mul M ⧸ H ≃ Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) := Nat.equivFinOfCardPos reindex_sigma_of_admissible
  let U : D.norm_kronecker_eq_mul M → complex_coordinate_condition D.n ℝ → Fin m → ℂ := fun g y i => height_estimate_of_quartic_duplication D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.norm_kronecker_eq_mul M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := sep _ (matrix_action_mem_of_maps_le (weighted_projectors_mul_inverse g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.norm_kronecker_eq_mul M, height_estimate_of_quartic_duplication D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, height_estimate_of_quartic_duplication, q _ (matrix_action_mem_of_maps_le (weighted_projectors_mul_inverse x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := transpose_mul_form_eq_form_mul _ (g⁻¹ * g').2 n
      rw [← matrix_mul_action_eq_comp_apply, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', height_estimate_of_quartic_duplication, z, zero_div] at r
      exact div_ne_zero projection_eq_of_bracket_eq_zero (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (weighted_projectors_mul_inverse g'⁻¹) hy).1) r.symm
    · have := transform_mul_left_invariant cn (a i).2 (δ := (g⁻¹ * g').1) e (weighted_projectors_mul_inverse _) (weighted_projectors_mul_inverse g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : complex_coordinate_condition D.n ℝ → Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.norm_kronecker_eq_mul M) q, orbit_approximation D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := slash_action_transform cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (weighted_projectors_mul_inverse γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have local_congruence_of_intertwining : ∀ γ : D.norm_kronecker_eq_mul M, orbit_approximation D w u γ.1 (φ (1 : D.norm_kronecker_eq_mul M)) (φ (γ⁻¹ : D.norm_kronecker_eq_mul M)) := fun γ => by
    have := mv γ (φ (1 : D.norm_kronecker_eq_mul M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  refine ⟨m, dyadic_quadratic_valuation_bound, u, φ (1 : D.norm_kronecker_eq_mul M), ⟨fun q i => ((uniform_bound_self_adjoint_integral_matrix D).2.2 _ w _ (weighted_projectors_mul_inverse _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.norm_kronecker_eq_mul M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := local_congruence_of_intertwining ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.norm_kronecker_eq_mul M)⁻¹ : D.norm_kronecker_eq_mul M) : D.norm_kronecker_eq_mul M ⧸ H) = (1 : D.norm_kronecker_eq_mul M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (valuation_subring_coordinate_criterion cn (weighted_projectors_mul_inverse ⟨γ, hγ⟩) exists_bounded_polynomial_coefficients).1) ((local_congruence_of_intertwining ⟨γ, hγ⟩ _ exists_bounded_polynomial_coefficients).symm.trans (p _ exists_bounded_polynomial_coefficients))
    have := QuotientGroup.eq.1 (φ.injective (inj _ exists_bounded_polynomial_coefficients e))
    rwa [inv_inv, mul_one] at this
  · have := local_congruence_of_intertwining (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

end PolynomialMethods.PolynomialSpan_4.FiniteSpan
