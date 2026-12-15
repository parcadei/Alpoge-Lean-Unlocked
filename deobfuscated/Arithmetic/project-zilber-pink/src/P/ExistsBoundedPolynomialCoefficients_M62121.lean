import P.ExistsUniformTraceBound_M25189
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BoundedIntegralSolution
open Matrix finite_scale_index.L MvPolynomial
variable {D D' : IsHypersurfacePresentation}

theorem block_map_preserves_pairing {n n' : ℕ} (x : complex_coordinate_condition n ℝ) (x' : complex_coordinate_condition n' ℝ) : block_mem_lie_algebra_iff (bound_succ_of_transfer x x') = bound_succ_of_transfer (block_mem_lie_algebra_iff x) (block_mem_lie_algebra_iff x') := map_transfer_eq_transfer_map x x' fun t : ℝ => (t : ℂ)
theorem smul_paired_vector {n n' : ℕ} (c : ℂ) (x : complex_coordinate_condition n ℂ) (x' : complex_coordinate_condition n' ℂ) : c • bound_succ_of_transfer x x' = bound_succ_of_transfer (c • x) (c • x') := ((append_linear_map ℂ).map_smul c (x, x')).symm
theorem block_pair_inv {n n' : ℕ} {A : transform_compatible n ℂ} {B : transform_compatible n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (bilinear_operation_bound ℂ (A, B))⁻¹ = bilinear_operation_bound ℂ (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (bilinear_operation_bound ℂ))
theorem product_complex_structure (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : (map_polynomial_coefficients_2 D D').complex_structure_intertwine (bound_succ_of_transfer x x') = bilinear_operation_bound ℂ (D.complex_structure_intertwine x, D'.complex_structure_intertwine x') :=
  (congrArg (ad (local_property_of_uniform_presentations D.L D'.L) ℂ) (block_map_preserves_pairing x x')).trans (ad_paired_coordinates _ _)
theorem product_projection_matrix (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : (map_polynomial_coefficients_2 D D').pm (bound_succ_of_transfer x x') = bilinear_operation_bound ℂ (D.pm x, D'.pm x') := by
  have e : bilinear_operation_bound ℂ (D.pm x, D'.pm x') = (2 : ℂ)⁻¹ • (Complex.I • bilinear_operation_bound ℂ (D.complex_structure_intertwine x, D'.complex_structure_intertwine x') - bilinear_operation_bound ℂ (D.complex_structure_intertwine x, D'.complex_structure_intertwine x') ^ 2) := by
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
  rw [e, ← product_complex_structure]; rfl
theorem product_coordinate_map_pair (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : (map_polynomial_coefficients_2 D D').exi_101 (bound_succ_of_transfer x x') = bilinear_operation_bound ℂ (D.exi_101 x, D'.exi_101 x') := by
  have e : bilinear_operation_bound ℂ (D.exi_101 x, D'.exi_101 x') = -((2 : ℂ)⁻¹ • (Complex.I • bilinear_operation_bound ℂ (D.complex_structure_intertwine x, D'.complex_structure_intertwine x') + bilinear_operation_bound ℂ (D.complex_structure_intertwine x, D'.complex_structure_intertwine x') ^ 2)) := by
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
  rw [e, ← product_complex_structure]; rfl
theorem paired_embedding_apply (x : complex_coordinate_condition D.n ℂ) (x' : complex_coordinate_condition D'.n ℂ) : (map_polynomial_coefficients_2 D D').e2 (bound_succ_of_transfer x x') = bilinear_operation_bound ℂ (D.e2 x, D'.e2 x') := by
  have e : bilinear_operation_bound ℂ (D.e2 x, D'.e2 x') = 1 + bilinear_operation_bound ℂ (ad D.L ℂ x, ad D'.L ℂ x') + (2 : ℂ)⁻¹ • bilinear_operation_bound ℂ (ad D.L ℂ x, ad D'.L ℂ x') ^ 2 := by
    rw [← map_pow, ← map_smul, ← map_one (bilinear_operation_bound ℂ), ← map_add, ← map_add]; rfl
  rw [e, ← ad_paired_coordinates]; rfl
theorem product_chart_coordinate_action (ch : N.analytic_matrix_condition_17) {y x : complex_coordinate_condition D.n ℝ} {y' x' : complex_coordinate_condition D'.n ℝ} (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    (map_polynomial_coefficients_2 D D').co (bound_succ_of_transfer y y') (bound_succ_of_transfer x x') = bound_succ_of_transfer (D.co y x) (D'.co y' x') := by
  have e : bound_succ_of_transfer (D.co y x) (D'.co y' x') = Complex.I • ((bilinear_operation_bound ℂ (D.pm x, D'.pm x') * bilinear_operation_bound ℂ (D.pm y, D'.pm y') +
      (1 - bilinear_operation_bound ℂ (D.pm x, D'.pm x')) * (1 - bilinear_operation_bound ℂ (D.pm y, D'.pm y')))⁻¹ *ᵥ (bilinear_operation_bound ℂ (D.pm x, D'.pm x') *ᵥ bound_succ_of_transfer (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y'))) := by
    have i := block_pair_inv (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
    rw [← map_one (bilinear_operation_bound ℂ), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
    refine Eq.trans ?_ (congrArg (fun M => Complex.I • (M *ᵥ (bilinear_operation_bound ℂ (D.pm x, D'.pm x') *ᵥ bound_succ_of_transfer (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y')))) i.symm)
    rw [block_mul_vec_pair, block_mul_vec_pair, smul_paired_vector]; rfl
  rw [e, ← product_projection_matrix, ← product_projection_matrix, ← block_map_preserves_pairing]; rfl
theorem exists_bounded_polynomial_coefficients (D : IsHypersurfacePresentation) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem product_coordinates (ch : N.analytic_matrix_condition_17) {x : complex_coordinate_condition D.n ℝ} {x' : complex_coordinate_condition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    (map_polynomial_coefficients_2 D D').co (map_polynomial_coefficients_2 D D').y₀ (bound_succ_of_transfer x x') = bound_succ_of_transfer (D.co D.y₀ x) (D'.co D'.y₀ x') := product_chart_coordinate_action ch (exists_bounded_polynomial_coefficients D) b (exists_bounded_polynomial_coefficients D') b'
theorem automorphy_factor_prod_eq_mul (ch : N.analytic_matrix_condition_17) {x : complex_coordinate_condition D.n ℝ} {x' : complex_coordinate_condition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : transform_compatible D.n ℂ) (g' : transform_compatible D'.n ℂ) :
    (map_polynomial_coefficients_2 D D').automorphy_factor_pow_ne_zero_and_continuous (bilinear_operation_bound ℂ (g, g')) (bound_succ_of_transfer x x') = D.automorphy_factor_pow_ne_zero_and_continuous g x * D'.automorphy_factor_pow_ne_zero_and_continuous g' x' := by
  have e : D.automorphy_factor_pow_ne_zero_and_continuous g x * D'.automorphy_factor_pow_ne_zero_and_continuous g' x' = (bilinear_operation_bound ℂ (D.exi_101 D.y₀, D'.exi_101 D'.y₀) * bilinear_operation_bound ℂ (g, g') * bilinear_operation_bound ℂ (D.e2 (D.co D.y₀ x), D'.e2 (D'.co D'.y₀ x')) *
      bilinear_operation_bound ℂ (D.exi_101 D.y₀, D'.exi_101 D'.y₀) + (1 - bilinear_operation_bound ℂ (D.exi_101 D.y₀, D'.exi_101 D'.y₀))).det := by
    rw [← map_one (bilinear_operation_bound ℂ), ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, det_block_diagonal]; rfl
  rw [e, ← product_coordinate_map_pair, ← paired_embedding_apply, ← product_coordinates ch b b']; rfl
theorem one_add_norm_pair_le {n n' : ℕ} (x : complex_coordinate_condition n ℝ) (x' : complex_coordinate_condition n' ℝ) : 1 + ‖bound_succ_of_transfer x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖bound_succ_of_transfer x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := (eval_product_coeff_relation n n').surjective i
    · rw [transfer_eval_product_index]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [transfer_eval_product_index]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem product_chart_map {n n' : ℕ} : Differentiable ℂ fun p : complex_coordinate_condition n ℂ × complex_coordinate_condition n' ℂ => bound_succ_of_transfer p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (append_linear_map ℂ (n := n) (n' := n'))).differentiable
theorem scaled_span_pow_mul_mem {f : complex_coordinate_condition (D.n + D'.n) ℝ → ℂ} {C : ℝ} {k : ℕ} (h : ∀ y ∈ (map_polynomial_coefficients_2 D D').X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    {x : complex_coordinate_condition D.n ℝ} {x' : complex_coordinate_condition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) : ‖f (bound_succ_of_transfer x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (h _ ((mem_product_domain_iff x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (one_add_norm_pair_le x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
theorem affine_pullback_mem_of_fixed_right (ch : N.analytic_matrix_condition_17) {f : complex_coordinate_condition (D.n + D'.n) ℝ → ℂ} (h : f ∈ (map_polynomial_coefficients_2 D D').affine_pullback_mem) {x' : complex_coordinate_condition D'.n ℝ} (b' : x' ∈ D'.X) :
    (fun x => f (bound_succ_of_transfer x x')) ∈ D.affine_pullback_mem := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => bound_succ_of_transfer ξ (D'.co D'.y₀ x'), d.comp (product_chart_map.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (e _ ((mem_product_domain_iff x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_coordinates ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (scaled_span_pow_mul_mem c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨bound_succ_of_transfer x x', (mem_product_domain_iff x x').2 ⟨b, b'⟩, product_coordinates ch b b'⟩
theorem affine_pullback_mem_of_point (ch : N.analytic_matrix_condition_17) {f : complex_coordinate_condition (D.n + D'.n) ℝ → ℂ} (h : f ∈ (map_polynomial_coefficients_2 D D').affine_pullback_mem) {x : complex_coordinate_condition D.n ℝ} (b : x ∈ D.X) :
    (fun x' => f (bound_succ_of_transfer x x')) ∈ D'.affine_pullback_mem := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => bound_succ_of_transfer (D.co D.y₀ x) ξ, d.comp (product_chart_map.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (e _ ((mem_product_domain_iff x x').2 ⟨b, b'⟩)).trans (congrArg φ (product_coordinates ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (scaled_span_pow_mul_mem c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨bound_succ_of_transfer x x', (mem_product_domain_iff x x').2 ⟨b, b'⟩, product_coordinates ch b b'⟩
theorem product_section_level_comparison (ch : N.analytic_matrix_condition_17) (lv : F.CanonicalHeights_1) {M k : ℕ} (h3 : 3 ∣ M) {f : complex_coordinate_condition (D.n + D'.n) ℝ → ℂ} (h : (map_polynomial_coefficients_2 D D').OrthogonalTripotentDecomposition M k f)
    {γ δ} (g : γ ∈ D.norm_kronecker_eq_mul M) (g' : δ ∈ D'.norm_kronecker_eq_mul M) {x : complex_coordinate_condition D.n ℝ} {x' : complex_coordinate_condition D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (bound_succ_of_transfer (arithmeticAction_1 γ x) (arithmeticAction_1 δ x')) = (D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ γ) x * D'.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ δ) x') ^ k * f (bound_succ_of_transfer x x') := by
  rw [← arithmetic_action_block_sum, ← automorphy_factor_prod_eq_mul ch b b', ← integral_matrix_pair_condition_2]
  exact h.2 _ ((mem_block_group_iff lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((mem_product_domain_iff x x').2 ⟨b, b'⟩)
theorem section_pullback_right (ch : N.analytic_matrix_condition_17) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) {M k : ℕ} (h3 : 3 ∣ M) {f : complex_coordinate_condition (D.n + D'.n) ℝ → ℂ}
    (h : (map_polynomial_coefficients_2 D D').OrthogonalTripotentDecomposition M k f) {x' : complex_coordinate_condition D'.n ℝ} (b' : x' ∈ D'.X) : D.OrthogonalTripotentDecomposition M k fun x => f (bound_succ_of_transfer x x') :=
  ⟨affine_pullback_mem_of_fixed_right ch h.1 b', fun γ g x b => by
    have := product_section_level_comparison ch lv h3 h g (one_mem _) b b'
    rwa [local_approximation_bound.one_matrix_action, matrix_lift_one, analytic_on_complex_ball.P.automorphy_factor_one cn b', mul_one] at this⟩
theorem section_pullback_left (ch : N.analytic_matrix_condition_17) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) {M k : ℕ} (h3 : 3 ∣ M) {f : complex_coordinate_condition (D.n + D'.n) ℝ → ℂ}
    (h : (map_polynomial_coefficients_2 D D').OrthogonalTripotentDecomposition M k f) {x : complex_coordinate_condition D.n ℝ} (b : x ∈ D.X) : D'.OrthogonalTripotentDecomposition M k fun x' => f (bound_succ_of_transfer x x') :=
  ⟨affine_pullback_mem_of_point ch h.1 b, fun γ g x' b' => by
    have := product_section_level_comparison ch lv h3 h (one_mem _) g b b'
    rwa [local_approximation_bound.one_matrix_action, matrix_lift_one, analytic_on_complex_ball.P.automorphy_factor_one cn b, one_mul] at this⟩

end finite_scale_index.BoundedIntegralSolution
