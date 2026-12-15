import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
import P.ContDiffAndPolynomialOfLinearGenerator_M74158
import P.ExistsExponentialCountingParameters_M64142
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex Filter Topology
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply matrix_action_mem_of_maps_le valuation_subring_coordinate_criterion local_parameter_mul automorphy_factor_mem exists_bounded_polynomial_coefficients one_le_log_norm_discr_sum one_matrix_action)
open Z.Moc_103 (algebraic_adjoin_of_dimension_gap)

section h_arg_63
variable {D : IsHypersurfacePresentation} {x y z : complex_coordinate_condition D.n ℝ} {c k : ℕ} {γ : matrix_transformation_group D.n} {ι : Type}

def hypersurface_complexity_condition (c : ℕ) (D : IsHypersurfacePresentation) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c) ≤ 1 ∧
  1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c ∧ deriv_div_sub_of_eigenvectors D y x = deriv_div_sub_of_eigenvectors D x y ∧ ∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ c * quadratic_forms_eq_sum_embeddings D y v
def hypersurface_growth_condition (c : ℕ) (D : IsHypersurfacePresentation) : Prop := ∀ (ι : Type) (q : ι → complex_coordinate_condition D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ deriv_div_sub_of_eigenvectors D (q i) (q j)) → (∀ i ∈ s, R ≤ deriv_div_sub_of_eigenvectors D x (q i)) →
    ∑ i ∈ s, √(lie_representation_of_adjoint_generation D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem eigenvector_difference_self : deriv_div_sub_of_eigenvectors D x x = 0 := by simp [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings]
theorem homogeneous_point_of_field_condition (h : differential_growth_condition) : homogeneous_point_criterion_1 hypersurface_growth_condition := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq sep nonproportional_of_distinct_unit_residues => by
  classical
  rw [← Finset.sum_image (f := fun y => √(lie_representation_of_adjoint_generation D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, eigenvector_difference_self]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq fun y m => ?_
  obtain ⟨i, m768693, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, nonproportional_of_distinct_unit_residues i m768693, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem positive_definite_of_mem_domain (h : x ∈ D.X) : (D.exists_exponential_summability x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem quadratic_form_nonneg_3 (h : x ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D x v := (positive_definite_of_mem_domain h).posSemidef.dotProduct_mulVec_nonneg v
theorem deriv_quotient_nonneg (h : x ∈ D.X) : 0 ≤ deriv_div_sub_of_eigenvectors D x y := quadratic_form_nonneg_3 h _
theorem hypersurface_complexity_condition.exi_200 (N : hypersurface_complexity_condition c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : deriv_div_sub_of_eigenvectors D x z ≤ 2 * deriv_div_sub_of_eigenvectors D x y + 2 * ((1 + √(deriv_div_sub_of_eigenvectors D x y)) ^ c * deriv_div_sub_of_eigenvectors D y z) := by
  have a := quadratic_form_nonneg_3 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [deriv_div_sub_of_eigenvectors.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [deriv_div_sub_of_eigenvectors]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [quadratic_forms_eq_sum_embeddings, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem difference_eq_quadratic_form : deriv_div_sub_of_eigenvectors D x y = (y - x) ⬝ᵥ D.exists_exponential_summability x *ᵥ (y - x) := rfl
theorem inner_product_bound_nonneg (u : complex_coordinate_condition D.n ℝ) : 0 ≤ sum_100 D u := norm_nonneg _
attribute [local irreducible] lie_representation_of_adjoint_generation deriv_div_sub_of_eigenvectors analytic_on_complex_ball.sum_100 IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous
theorem hypersurface_complexity_condition.pairing_submodule_inclusion (N : hypersurface_complexity_condition c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : deriv_div_sub_of_eigenvectors D x y ≤ 1) : deriv_div_sub_of_eigenvectors D x z ≤ 2 * deriv_div_sub_of_eigenvectors D x y + 2 * (2 ^ c * deriv_div_sub_of_eigenvectors D y z) :=
  (N.exi_200 hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (deriv_quotient_nonneg hy)) zero_le_two))
theorem hypersurface_complexity_condition.finite_place_le_one_of_mem (N : hypersurface_complexity_condition c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : lie_representation_of_adjoint_generation D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (deriv_quotient_nonneg hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem hypersurface_complexity_condition.power_series_map_of_derivations (N : hypersurface_complexity_condition c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    lie_representation_of_adjoint_generation D x z ^ c ≤ (2 * (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ (c + 2) * c) ^ c * lie_representation_of_adjoint_generation D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨exi_122, -, evr_100, blm_100, -⟩ := N y hy z hz
  have t := N.exi_200 (z := z) hy hx
  have d0 := deriv_quotient_nonneg (y := z) hx
  have d1 := deriv_quotient_nonneg (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [blm_100] at evr_100
  nth_rw 1 [← Real.sq_sqrt (deriv_quotient_nonneg (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (deriv_div_sub_of_eigenvectors D y x)
  generalize √(deriv_div_sub_of_eigenvectors D y x) = s at t s0 ⊢
  have tez_100 := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + deriv_div_sub_of_eigenvectors D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + deriv_div_sub_of_eigenvectors D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t tez_100 ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * deriv_div_sub_of_eigenvectors D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * deriv_div_sub_of_eigenvectors D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ lie_representation_of_adjoint_generation D x z ^ c * (lie_representation_of_adjoint_generation D y z * (2 * (1 + s) ^ (c + 2) * (c + deriv_div_sub_of_eigenvectors D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (evr_100.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) exi_122.le))
    _ = (2 * (1 + s) ^ (c + 2) * (lie_representation_of_adjoint_generation D x z * (c + deriv_div_sub_of_eigenvectors D x z))) ^ c * lie_representation_of_adjoint_generation D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + deriv_div_sub_of_eigenvectors D x z = B
        ring
    _ ≤ _ := by gcongr
theorem norm_le_of_has_sum {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem pow_le_sqrt_pow_1 {g : ℝ} (symmetric_shear_conjugation : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ symmetric_shear_conjugation g1) two_ne_zero)

variable (cn : smooth_continuity_condition_2) (norm_le_of_mul_right_le : zilber_pink_height_conjecture)
include cn
theorem eigenvector_difference_invariant (h : real_matrix_condition D.L D.y₀ γ) : deriv_div_sub_of_eigenvectors D (arithmeticAction_1 γ x) (arithmeticAction_1 γ y) = deriv_div_sub_of_eigenvectors D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [difference_eq_quadratic_form, difference_eq_quadratic_form, arithmeticAction_1, arithmeticAction_1, ← mulVec_sub, analytic_on_complex_ball.P.form_matrix_transform a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def automorphic_kernel (k : ℕ) (p : complex_coordinate_condition D.n ℝ) (γ : matrix_transformation_group D.n) (x : complex_coordinate_condition D.n ℝ) : ℂ := √(sum_100 D p ^ k) / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D p * local_parameter D γ) x ^ k
include norm_le_of_mul_right_le
theorem arithmetic_action_sqrt_pow_identity (h : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y * local_parameter D γ) x ≠ 0 ∧
    ‖automorphic_kernel k y γ x‖ * √(sum_100 D x ^ k) = √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, arithmeticAction_1 γ z = y := ⟨_, matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (inv_mem h)) hy, fib_100.inverse_action_action γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (norm_le_of_mul_right_le D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (algebraic_adjoin_of_dimension_gap h))
  rw [ad_intertwine_mul_vec, ad_intertwine_mul_vec, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = local_parameter D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) hx).2.1 (exists_bounded_integer_kernel_generators D (arithmeticAction_1 γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @inner_product_bound_nonneg D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [fib_100.inverse_action_action, lie_representation_of_adjoint_generation, ← e, ← (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) hz).2.2, automorphic_kernel, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp


omit cn norm_le_of_mul_right_le in
theorem differentiable_point_germ_mul_2 {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm fun x => f x * g x := by
  obtain ⟨φ, a, b⟩ := hf
  obtain ⟨φ', a', b'⟩ := hg
  exact ⟨fun v => φ v * φ' v, a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩

theorem summable_sqrt_orbit_coordinates (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (N : hypersurface_complexity_condition c D) (c0 : 0 < c) {Γ : Subgroup (matrix_transformation_group D.n)} (le : Γ ≤ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X)
    {e : ℕ} (dot_product_ad_eq : c * e * 2 ≤ k) (cont_diff_at_smul_fderiv_apply : Summable fun γ : Γ => √(lie_representation_of_adjoint_generation D D.y₀ (arithmeticAction_1 γ.1⁻¹ y) ^ (e * 2)))
    {ψ : complex_coordinate_condition D.n ℝ → ℂ} (hψ : ψ ∈ D.affine_pullback_mem) {B : ℝ} (h_le_2442 : ∀ x ∈ D.X, ‖ψ x‖ ≤ B) :
    indexed_polynomial_row.is_weight_form D Γ k fun x => ∑' γ : Γ, ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x := by
  obtain ⟨ch, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := holds_after_finite_extension.AnalyticMap_3.smooth_bilinear_compact_bound (toBilin' (D.exists_exponential_summability D.y₀))
  have constantZero_1 : 0 ≤ B := (norm_nonneg _).trans (h_le_2442 _ exists_bounded_polynomial_coefficients)
  have tb : ∀ (γ : Γ), ∀ x ∈ D.X, ‖automorphic_kernel k y γ.1 x‖ ≤ √(lie_representation_of_adjoint_generation D D.y₀ (arithmeticAction_1 γ.1⁻¹ y) ^ (e * 2)) *
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k) * (1 + ‖x‖) ^ ((c + 2) * c * e + n * k) := by
    intro γ x q
    have m := matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (inv_mem (le γ.2))) hy
    obtain ⟨symmetric_shear_conjugation, g1, -, g2, -⟩ := g x q
    have tendsto_inv_pow_at_top_zero := (N x q _ m).1
    have r1 := (N _ exists_bounded_polynomial_coefficients _ m).1
    have s : 1 + √(deriv_div_sub_of_eigenvectors D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (one_le_log_norm_discr_sum x) ((Real.sqrt_le_sqrt (((difference_eq_quadratic_form.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul exists_preimage_of_mem_degree_zero.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖automorphic_kernel k y γ.1 x‖ ≤ ‖automorphic_kernel k y γ.1 x‖ * (√(sum_100 D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            symmetric_shear_conjugation.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (pow_le_sqrt_pow_1 symmetric_shear_conjugation.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * lie_representation_of_adjoint_generation D D.y₀ (arithmeticAction_1 γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (arithmetic_action_sqrt_pow_identity cn norm_le_of_mul_right_le (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one tendsto_inv_pow_at_top_zero.le (N.finite_place_le_one_of_mem q m) dot_product_ad_eq)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.power_series_map_of_derivations c0 q exists_bounded_polynomial_coefficients m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  refine ⟨(analytic_on_complex_ball.P.tsum_mem_affine_pullback ch (F := fun (γ : Γ) x => ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x) (q := (c + 2) * c * e + n * k)
    (fun γ => differentiable_point_germ_mul_2 (analytic_on_complex_ball.P.arithmetic_pullback_mem ch (algebraic_adjoin_of_dimension_gap (le γ.2)) hψ).1 (analytic_on_complex_ball.P.differentiable_germ_div_pow ((analytic_on_complex_ball.P.intertwining_condition D).algebraMap_mem _).1
      (automorphy_factor_mem cn _).1 (fun x q => (arithmetic_action_sqrt_pow_identity (k := 0) cn norm_le_of_mul_right_le (le γ.2) q hy).1) k))
    ((cont_diff_at_smul_fderiv_apply.mul_right (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)).mul_left B)
    fun γ => ⟨mul_nonneg constantZero_1 (by positivity), fun x q => ?_⟩).1, fun δ d x q => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (h_le_2442 _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (le γ.2)) q)) (tb γ x q) (norm_nonneg _) constantZero_1
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show ψ (arithmeticAction_1 γ.1 (arithmeticAction_1 δ x)) * automorphic_kernel k y γ.1 (arithmeticAction_1 δ x) =
      D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) x ^ k * (ψ (arithmeticAction_1 (γ.1 * δ) x) * automorphic_kernel k y (γ.1 * δ) x)
    rw [matrix_mul_action_eq_comp_apply, automorphic_kernel, automorphic_kernel, local_parameter_mul, ← mul_assoc (exists_bounded_integer_kernel_generators D y), (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (le d)) q).2.1, mul_pow, ← div_div,
      mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (le d)) q).1)]

end h_arg_63

theorem cubic_le_quarter_pow (K V k : ℕ) (K1 : 1 ≤ K) (half_support_integral : 1 ≤ V) (hk : 16 * 32 ^ 3 * K * V ^ 4 ≤ k) :
    (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = k / 16 := ⟨_, rfl⟩
  have a1 : 32 ^ 3 * K * V ^ 4 * 16 ≤ k := le_of_eq_of_le (by ring) hk
  have derivation_coordinate_eq_sum : 32 ^ 3 * K * V ^ 4 ≤ j := hj ▸ (Nat.le_div_iff_mul_le (by norm_num)).2 a1
  have p1 : 1 ≤ 32 ^ 3 * K * V ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have integral_matrix_hypotheses_transfer : k ≤ 32 * j := by omega
  have h4 : 4 * j ≤ k / 4 := by omega
  have nat : K * k ^ 3 * V ^ 4 ≤ j ^ 4 := calc
    K * k ^ 3 * V ^ 4 ≤ K * (32 * j) ^ 3 * V ^ 4 := by gcongr
    _ = (32 ^ 3 * K * V ^ 4) * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := by gcongr
    _ = j ^ 4 := by ring
  have vanish_of_mul_vec_eq_zero : (0 : ℝ) < V := by exact_mod_cast half_support_integral
  have h1 : (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast nat
  have exists_uniform_adjoint_residual_bound : (0 : ℝ) ≤ 1 / V := div_nonneg zero_le_one vanish_of_mul_vec_eq_zero.le
  have h2 : (j : ℝ) / V ≤ (1 + 1 / (V : ℝ)) ^ j := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / V) j
    rw [mul_one_div] at this
    linarith
  calc (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := h1
    _ ≤ ((1 + 1 / (V : ℝ)) ^ j) ^ 4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) vanish_of_mul_vec_eq_zero.le) h2 4
    _ = (1 + 1 / (V : ℝ)) ^ (4 * j) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h4

theorem mul_le_of_half_le {a g s S B : ℝ} (a0 : 0 ≤ a) (symmetric_shear_conjugation : 0 ≤ g) (s1 : 1 / 2 ≤ s) (e : a * (g * s) ≤ B * S) :
    a * g ≤ 2 * B * S := by
  nlinarith [mul_nonneg (mul_nonneg a0 symmetric_shear_conjugation) (sub_nonneg.2 s1)]

theorem one_add_pow_le_three_1 {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (h : m * t ≤ 1) : (1 + t) ^ m ≤ 3 := by
  calc (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem inv_div_pow_div_eq (PeriodUniformization : ℝ) (T c₀ c₂ : ℕ) (cross_ratios_in_subfield : (T : ℝ) = PeriodUniformization) (LocalConjugateCompatibility : 0 < PeriodUniformization) (c2 : 0 < c₂) :
    PeriodUniformization⁻¹ / 2 ^ (c₀ + 2) / c₂ = 1 / ((T * 2 ^ (c₀ + 2) * c₂ : ℕ) : ℝ) := by
  subst cross_ratios_in_subfield
  have : (0 : ℝ) < c₂ := by exact_mod_cast c2
  push_cast
  field_simp

theorem exponential_decay_bound (K V k c₀ c₂ : ℕ) (R : ℝ) (h_subset_63 : R / c₂ = 1 / (V : ℝ)) (bounded_linear_family : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂)
    (ar : (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4)) (shifted_commutator_sandwich_eq_zero : 1 ≤ k) :
    2 * (1 + (c₀ : ℝ)) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4)) ≤ 1 / (k : ℝ) ^ 3 := by
  have vanish_of_mul_vec_eq_zero : (0 : ℝ) ≤ 1 / (V : ℝ) := by positivity
  have com_109 : (0 : ℝ) < k := by exact_mod_cast shifted_commutator_sandwich_eq_zero
  rw [h_subset_63, ← mul_div_assoc, ← mul_assoc, ← bounded_linear_family, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact ar

set_option maxHeartbeats 1000000 in
theorem measure_bound_of_differential_continuity (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : measure_comparison_hypotheses := fun norm_le_of_mul_right_le nu ta derivative_transformed_section n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := homogeneous_point_of_field_condition ta n
  obtain ⟨continuous_dbar_norm_sq_sum, derivative_transformed_section⟩ := derivative_transformed_section n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  refine ⟨4 * continuous_dbar_norm_sq_sum + A + K, fun D X hn hs hX Z k y b ℓ exists_rational_intertwiner_of_weight_vanishing hk hb hl => ?_⟩
  have hy : y ∈ D.X := exists_rational_intertwiner_of_weight_vanishing.1
  have N : hypersurface_complexity_condition c₀ D := fun x a y b => let ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, _⟩ := nu D hn x a y b
    ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, ((norm_le_of_mul_right_le D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ continuous_dbar_norm_sq_sum := ⟨_, rfl⟩
  rw [← hW] at hk
  have polynomial_differentiation_condition_1 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have is_admissible_complex_vector : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have exists_subgroup_matrix_decomposition : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have pow_mul_unit_identity : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * continuous_dbar_norm_sq_sum) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left polynomial_differentiation_condition_1 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * continuous_dbar_norm_sq_sum) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * continuous_dbar_norm_sq_sum + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have h_le_4009 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_5727 : c₂ ≤ k := by omega
  have h_le_2094 : c₀ * c₂ * 2 ≤ k := by omega
  have h_le_7877 : c₀ ≤ k := by omega
  have shifted_commutator_sandwich_eq_zero : 1 ≤ k := by omega
  have trace_ad_mul_ad_eq_dot_product : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨PeriodUniformization, h_loc_8922⟩ : ∃ PeriodUniformization : ℝ, PeriodUniformization = ((X : ℝ) + Z + 2) ^ continuous_dbar_norm_sq_sum := ⟨_, rfl⟩
  have h_loc_14220 : (T : ℝ) = PeriodUniformization := by rw [h_loc_8922, hT, hW]; push_cast; ring
  have LocalConjugateCompatibility : 0 < PeriodUniformization := h_loc_14220 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have h_le_4602 : 1 ≤ PeriodUniformization := h_loc_14220 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = PeriodUniformization⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 LocalConjugateCompatibility
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ h_le_4602
  have exists_lift_of_polynomial_coeff : (1 : ℝ) ≤ k := by exact_mod_cast shifted_commutator_sandwich_eq_zero
  have mul_ad_eq_zero_of_weights : 1 ≤ (k : ℝ) * δ := by
    have : PeriodUniformization ≤ k := h_loc_14220 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ LocalConjugateCompatibility, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ mul_ad_eq_zero_of_weights (by positivity)]) _
  have block_diag_mem_symplectic_lie : ∀ γ : matrix_transformation_group D.n, γ ∈ D.norm_kronecker_eq_mul 3 → γ ≠ 1 → δ ≤ deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) := fun γ m ne => by
    have := ((derivative_transformed_section D X hn hs hX 3 Z y exists_rational_intertwiner_of_weight_vanishing).2 γ m ne (dvd_refl 3)).1
    rw [← h_loc_8922] at this
    refine le_of_mul_le_mul_left ?_ LocalConjugateCompatibility
    rw [hδ, mul_inv_cancel₀ LocalConjugateCompatibility.ne']
    exact this
  have pow_series_coeff_zero : ∀ γ γ' : D.norm_kronecker_eq_mul 3, γ ≠ γ' → δ ≤ deriv_div_sub_of_eigenvectors D (arithmeticAction_1 γ.1⁻¹ y) (arithmeticAction_1 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← eigenvector_difference_invariant cn (algebraic_adjoin_of_dimension_gap γ.2), ← matrix_mul_action_eq_comp_apply, ← matrix_mul_action_eq_comp_apply, mul_inv_cancel, one_matrix_action]
    exact block_diag_mem_symplectic_lie _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have cross_ratios_in_subfield : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.norm_kronecker_eq_mul 3)) (x : complex_coordinate_condition D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx tendsto_inv_pow_at_top_zero dot_product_ad_eq nonproportional_of_distinct_unit_residues => ta D hn (D.norm_kronecker_eq_mul 3) (fun γ => arithmeticAction_1 γ.1⁻¹ y) δ R k' s x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq
      (fun γ => ⟨matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (inv_mem γ.2)) hy, fun γ' ne => pow_series_coeff_zero γ γ' ne⟩) nonproportional_of_distinct_unit_residues
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, abv_100, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (abv_100.trans ?_))
    calc (c₀ : ℝ) * min 1 (deriv_div_sub_of_eigenvectors D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : complex_coordinate_condition D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have h_le_2442 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.affine_pullback_mem := ⟨((norm_le_of_mul_right_le D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact h_le_2442 x hx⟩
  have cont_diff_at_smul_fderiv_apply : Summable fun γ : D.norm_kronecker_eq_mul 3 => √(lie_representation_of_adjoint_generation D D.y₀ (arithmeticAction_1 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      cross_ratios_in_subfield 0 (c₂ * 2) s _ exists_bounded_polynomial_coefficients le_rfl (by omega) fun _ _ => deriv_quotient_nonneg exists_bounded_polynomial_coefficients
  have exists_uniform_factorial_threshold : ∀ x ∈ D.X, 0 < √(sum_100 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have first_factor_relation_of_product : ∀ x ∈ D.X, ∀ γ : D.norm_kronecker_eq_mul 3, ‖ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x‖ * √(sum_100 D x ^ k) ≤
      (1 + c₀) * √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (arithmetic_action_sqrt_pow_identity cn norm_le_of_mul_right_le γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (h_le_2442 _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap γ.2) hx)) (Real.sqrt_nonneg _)
  have variable_degree_and_coeff_le : ∀ x ∈ D.X, Summable fun γ : D.norm_kronecker_eq_mul 3 => ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      cross_ratios_in_subfield 0 k s x hx le_rfl h_le_5727 fun _ _ => deriv_quotient_nonneg hx).mul_left (1 + (c₀ : ℝ))).div_const (√(sum_100 D x ^ k)))
      fun γ => (le_div_iff₀ (exists_uniform_factorial_threshold x hx)).2 (first_factor_relation_of_product x hx γ)
  refine ⟨fun x => ∑' γ : D.norm_kronecker_eq_mul 3, ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x,
    summable_sqrt_orbit_coordinates cn norm_le_of_mul_right_le matrix_reduction_of_auxiliary_bounds N p0 le_rfl hy (e := c₂) h_le_2094 cont_diff_at_smul_fderiv_apply hψ h_le_2442, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (variable_degree_and_coeff_le x hx).hasSum.mul_right (√(sum_100 D x ^ k) : ℂ)
    have := norm_le_of_has_sum hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact first_factor_relation_of_product x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (cross_ratios_in_subfield 0 k s x hx le_rfl h_le_5727 fun _ _ => deriv_quotient_nonneg hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * continuous_dbar_norm_sq_sum + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * continuous_dbar_norm_sq_sum + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have h_le_7350 : deriv_div_sub_of_eigenvectors D y x ≤ 1 / k ^ 2 := difference_eq_quadratic_form.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have transfer_of_algebraic_independent_images : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have scaled_product_le_scaled_sq : 4 * PeriodUniformization ≤ (k : ℝ) := by rw [← h_loc_14220]; exact_mod_cast trace_ad_mul_ad_eq_dot_product
      rw [hδ, show PeriodUniformization⁻¹ / 4 = 1 / (4 * PeriodUniformization) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h_le_7937 : deriv_div_sub_of_eigenvectors D y x ≤ 1 := h_le_7350.trans (transfer_of_algebraic_independent_images.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have local_pair_relation : 0 ≤ R := hR ▸ by positivity
    have nonproportional_of_distinct_unit_residues : ∀ γ : D.norm_kronecker_eq_mul 3, γ ≠ 1 → R ≤ deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ.1⁻¹ y) := fun γ ne => by
      have a := block_diag_mem_symplectic_lie _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ.1⁻¹ y) ≤ 2 * deriv_div_sub_of_eigenvectors D y x + 2 * (2 ^ c₀ * deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ.1⁻¹ y)) := N.pairing_submodule_inclusion hy hx h_le_7937
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ k / (√(sum_100 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have complex_block_matrix := ((norm_le_of_mul_right_le D y hy).2.2.1 x hx).2.1
    have s0 : (√(sum_100 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (exists_uniform_factorial_threshold y hy).ne'
    have h1 : automorphic_kernel k y 1 x * G = 1 := by
      rw [hG, automorphic_kernel, show local_parameter D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have adjoin_image_eq_top_of_base_change : ‖G‖ * √(lie_representation_of_adjoint_generation D x y ^ k) = √(sum_100 D x ^ k) := by
      have t1 := (arithmetic_action_sqrt_pow_identity (k := k) cn norm_le_of_mul_right_le (one_mem (D.norm_kronecker_eq_mul 3)) hx hy).2
      rw [inv_one, analytic_on_complex_ball.P.one_matrix_action] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ lie_representation_of_adjoint_generation D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have bracket_quadratic_form_le : 0 ≤ deriv_div_sub_of_eigenvectors D y x := deriv_quotient_nonneg hy
      have definable_formula_exists_arrays : (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have eva_104 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_7877) (by positivity)
      have e1 : (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) ≤ 3 := definable_formula_exists_arrays.trans (one_add_pow_le_three_1 (by positivity) eva_104)
      have tendsto_inv_pow_at_top_zero : 0 ≤ lie_representation_of_adjoint_generation D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ lie_representation_of_adjoint_generation D x y ^ k * (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have spe_100 : lie_representation_of_adjoint_generation D x y ^ k * (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) ≤ lie_representation_of_adjoint_generation D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 tendsto_inv_pow_at_top_zero
      linarith
    have sr : 1 / 2 ≤ √(lie_representation_of_adjoint_generation D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.norm_kronecker_eq_mul 3, ‖ψ (arithmeticAction_1 γ.1 x) * automorphic_kernel k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact mul_le_of_half_le (norm_nonneg _) (norm_nonneg _) sr (by rw [adjoin_image_eq_top_of_base_change]; exact first_factor_relation_of_product x hx γ)
    have h := (variable_degree_and_coeff_le x hx).hasSum.mul_right G
    have t1 : ψ (arithmeticAction_1 (1 : D.norm_kronecker_eq_mul 3).1 x) * automorphic_kernel k y (1 : D.norm_kronecker_eq_mul 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, one_matrix_action, mul_assoc, h1, mul_one]
    have key := norm_le_of_has_sum (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.norm_kronecker_eq_mul 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((cross_ratios_in_subfield R k (s.erase 1) x hx local_pair_relation h_le_5727 fun γ m => nonproportional_of_distinct_unit_residues γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have half_support_integral : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := cubic_le_quarter_pow K V k K1 half_support_integral (le_of_eq_of_le (by rw [hA, hV]; ring) pow_mul_unit_identity)
    have h_loc_18704 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact inv_div_pow_div_eq PeriodUniformization T c₀ c₂ h_loc_14220 LocalConjugateCompatibility p2
    have bounded_linear_family : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact exponential_decay_bound K V k c₀ c₂ R h_loc_18704 bounded_linear_family ar shifted_commutator_sandwich_eq_zero

end finite_scale_index.polynomial_differentiation_condition_1
