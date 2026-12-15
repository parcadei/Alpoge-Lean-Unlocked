import P.ContDiffAndPolynomialOfLinearGenerator_M74158
import P.LieRepresentationOfAdjointGeneration_M35830
import P.ExistsExponentialCountingParameters_M64142
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Filter Topology finite_scale_index.polynomial_differentiation_condition_1
open finite_scale_index.analytic_on_complex_ball (local_parameter exists_bounded_integer_kernel_generators sum_100 smooth_continuity_condition_2)
open finite_scale_index.analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply matrix_action_mem_of_maps_le valuation_subring_coordinate_criterion local_parameter_mul automorphy_factor_mem exists_bounded_polynomial_coefficients one_le_log_norm_discr_sum)
open Z.Moc_103 (algebraic_adjoin_of_dimension_gap)
variable {D : IsHypersurfacePresentation} {x y z : complex_coordinate_condition D.n ℝ} {c k : ℕ} {γ : matrix_transformation_group D.n} {ι : Type}

def NormalizedWeightCoordinates (c : ℕ) (D : IsHypersurfacePresentation) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c) ≤ 1 ∧
  1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c ∧ deriv_div_sub_of_eigenvectors D y x = deriv_div_sub_of_eigenvectors D x y ∧ ∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ c * quadratic_forms_eq_sum_embeddings D y v
def LocalModelCompatibility (c : ℕ) (D : IsHypersurfacePresentation) : Prop := ∀ (ι : Type) (q : ι → complex_coordinate_condition D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ deriv_div_sub_of_eigenvectors D (q i) (q j)) → (∀ i ∈ s, R ≤ deriv_div_sub_of_eigenvectors D x (q i)) →
    ∑ i ∈ s, √(lie_representation_of_adjoint_generation D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem deriv_div_sub_self : deriv_div_sub_of_eigenvectors D x x = 0 := by simp [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings]
theorem tendsto_coeff_sum_smul (h : differential_growth_condition) : homogeneous_point_criterion_1 LocalModelCompatibility := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq sep nonproportional_of_distinct_unit_residues => by
  classical
  rw [← Finset.sum_image (f := fun y => √(lie_representation_of_adjoint_generation D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, deriv_div_sub_self]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq fun y m => ?_
  obtain ⟨i, m768693, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, nonproportional_of_distinct_unit_residues i m768693, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem exponential_form_pos_def (h : x ∈ D.X) : (D.exists_exponential_summability x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem quadratic_form_nonneg_of_mem (h : x ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D x v := (exponential_form_pos_def h).posSemidef.dotProduct_mulVec_nonneg v
theorem eigenvector_quotient_nonneg (h : x ∈ D.X) : 0 ≤ deriv_div_sub_of_eigenvectors D x y := quadratic_form_nonneg_of_mem h _
theorem NormalizedWeightCoordinates.exi_200 (N : NormalizedWeightCoordinates c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : deriv_div_sub_of_eigenvectors D x z ≤ 2 * deriv_div_sub_of_eigenvectors D x y + 2 * ((1 + √(deriv_div_sub_of_eigenvectors D x y)) ^ c * deriv_div_sub_of_eigenvectors D y z) := by
  have a := quadratic_form_nonneg_of_mem hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [deriv_div_sub_of_eigenvectors.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [deriv_div_sub_of_eigenvectors]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [quadratic_forms_eq_sum_embeddings, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem quadratic_difference_eq_dot_product : deriv_div_sub_of_eigenvectors D x y = (y - x) ⬝ᵥ D.exists_exponential_summability x *ᵥ (y - x) := rfl
theorem inner_product_bound_nonneg_1 (u : complex_coordinate_condition D.n ℝ) : 0 ≤ sum_100 D u := norm_nonneg _
attribute [local irreducible] lie_representation_of_adjoint_generation deriv_div_sub_of_eigenvectors analytic_on_complex_ball.sum_100 IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous
theorem NormalizedWeightCoordinates.pairing_submodule_inclusion (N : NormalizedWeightCoordinates c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : deriv_div_sub_of_eigenvectors D x y ≤ 1) : deriv_div_sub_of_eigenvectors D x z ≤ 2 * deriv_div_sub_of_eigenvectors D x y + 2 * (2 ^ c * deriv_div_sub_of_eigenvectors D y z) :=
  (N.exi_200 hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (eigenvector_quotient_nonneg hy)) zero_le_two))
theorem NormalizedWeightCoordinates.finite_place_le_one_of_mem (N : NormalizedWeightCoordinates c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : lie_representation_of_adjoint_generation D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (eigenvector_quotient_nonneg hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem NormalizedWeightCoordinates.power_series_map_of_derivations (N : NormalizedWeightCoordinates c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    lie_representation_of_adjoint_generation D x z ^ c ≤ (2 * (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ (c + 2) * c) ^ c * lie_representation_of_adjoint_generation D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨exi_122, -, evr_100, blm_100, -⟩ := N y hy z hz
  have t := N.exi_200 (z := z) hy hx
  have d0 := eigenvector_quotient_nonneg (y := z) hx
  have d1 := eigenvector_quotient_nonneg (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [blm_100] at evr_100
  nth_rw 1 [← Real.sq_sqrt (eigenvector_quotient_nonneg (y := x) hy)] at t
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
theorem o097893 {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem pow_le_sqrt_pow {g : ℝ} (symmetric_shear_conjugation : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ symmetric_shear_conjugation g1) two_ne_zero)

variable (cn : smooth_continuity_condition_2) (norm_le_of_mul_right_le : zilber_pink_height_conjecture)
include cn
theorem derivative_quotient_invariant (h : real_matrix_condition D.L D.y₀ γ) : deriv_div_sub_of_eigenvectors D (arithmeticAction_1 γ x) (arithmeticAction_1 γ y) = deriv_div_sub_of_eigenvectors D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [quadratic_difference_eq_dot_product, quadratic_difference_eq_dot_product, arithmeticAction_1, arithmeticAction_1, ← mulVec_sub, analytic_on_complex_ball.P.form_matrix_transform a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def coordinate_field_condition_matrix (k : ℕ) (p : complex_coordinate_condition D.n ℝ) (γ : matrix_transformation_group D.n) (x : complex_coordinate_condition D.n ℝ) : ℂ := √(sum_100 D p ^ k) / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D p * local_parameter D γ) x ^ k
include norm_le_of_mul_right_le
theorem arithmetic_action_power_identity (h : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y * local_parameter D γ) x ≠ 0 ∧
    ‖coordinate_field_condition_matrix k y γ x‖ * √(sum_100 D x ^ k) = √(lie_representation_of_adjoint_generation D x (arithmeticAction_1 γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, arithmeticAction_1 γ z = y := ⟨_, matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (inv_mem h)) hy, fib_100.inverse_action_action γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (norm_le_of_mul_right_le D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (algebraic_adjoin_of_dimension_gap h))
  rw [ad_intertwine_mul_vec, ad_intertwine_mul_vec, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = local_parameter D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) hx).2.1 (exists_bounded_integer_kernel_generators D (arithmeticAction_1 γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @inner_product_bound_nonneg_1 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [fib_100.inverse_action_action, lie_representation_of_adjoint_generation, ← e, ← (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) hz).2.2, coordinate_field_condition_matrix, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp

theorem exists_etale_chart_auxiliary (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (N : NormalizedWeightCoordinates c D) (c0 : 0 < c) {Γ : Subgroup (matrix_transformation_group D.n)} (le : Γ ≤ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) {e : ℕ}
    (dot_product_ad_eq : c * e * 2 ≤ k) (cont_diff_at_smul_fderiv_apply : Summable fun γ : Γ => √(lie_representation_of_adjoint_generation D D.y₀ (arithmeticAction_1 γ.1⁻¹ y) ^ (e * 2))) :
    indexed_polynomial_row.is_weight_form D Γ k fun x => ∑' γ : Γ, coordinate_field_condition_matrix k y γ.1 x := by
  obtain ⟨ch, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := holds_after_finite_extension.AnalyticMap_3.smooth_bilinear_compact_bound (toBilin' (D.exists_exponential_summability D.y₀))
  refine ⟨(analytic_on_complex_ball.P.tsum_mem_affine_pullback ch (q := (c + 2) * c * e + n * k) (fun γ => analytic_on_complex_ball.P.differentiable_germ_div_pow ((analytic_on_complex_ball.P.intertwining_condition D).algebraMap_mem _).1 (automorphy_factor_mem cn _).1
    (fun x q => (arithmetic_action_power_identity (k := 0) cn norm_le_of_mul_right_le (le γ.2) q hy).1) k) (cont_diff_at_smul_fderiv_apply.mul_right
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)) fun γ => ⟨by positivity, fun x q => ?_⟩).1,
    fun δ d x q => ?_⟩
  · have m := matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (inv_mem (le γ.2))) hy
    obtain ⟨symmetric_shear_conjugation, g1, -, g2, -⟩ := g x q
    have tendsto_inv_pow_at_top_zero := (N x q _ m).1
    have r1 := (N _ exists_bounded_polynomial_coefficients _ m).1
    have s : 1 + √(deriv_div_sub_of_eigenvectors D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (one_le_log_norm_discr_sum x) ((Real.sqrt_le_sqrt (((quadratic_difference_eq_dot_product.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul exists_preimage_of_mem_degree_zero.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖coordinate_field_condition_matrix k y γ.1 x‖ ≤ ‖coordinate_field_condition_matrix k y γ.1 x‖ * (√(sum_100 D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            symmetric_shear_conjugation.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (pow_le_sqrt_pow symmetric_shear_conjugation.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * lie_representation_of_adjoint_generation D D.y₀ (arithmeticAction_1 γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (arithmetic_action_power_identity cn norm_le_of_mul_right_le (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one tendsto_inv_pow_at_top_zero.le (N.finite_place_le_one_of_mem q m) dot_product_ad_eq)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.power_series_map_of_derivations c0 q exists_bounded_polynomial_coefficients m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show coordinate_field_condition_matrix k y γ.1 _ = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) x ^ k * coordinate_field_condition_matrix k y (γ.1 * δ) x
    rw [coordinate_field_condition_matrix, coordinate_field_condition_matrix, local_parameter_mul, ← mul_assoc, (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (le d)) q).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (le d)) q).1)]

end finite_scale_index.idempotent_component_hom.Q
