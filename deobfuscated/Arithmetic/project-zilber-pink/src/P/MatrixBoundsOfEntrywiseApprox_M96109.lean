import P.CompatibleLevelOperators_M65533
import P.FieldRangeLeOfRatiosGenerate_M20186
import P.PolynomialExpressionBoundMapOfMonomial_M96892
import P.MemOfCoordinateExtension_M83225
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
open Matrix Complex Filter Topology NormedSpace
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at matrix_condition_mul_1 product_automorphism_inv)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients exists_chart_for_parameter_fiber E automorphy_factor_cocycle)
open finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5 (matrix_regular_at)
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {ξ η Z Z' : complex_coordinate_condition D.n ℂ} {f f' g : differential_generation_condition D} {φ ψ : complex_coordinate_condition D.n ℂ → ℂ} {k l : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S)
theorem is_transcendence_basis_sum_elim (v : complex_coordinate_condition D.n R) : v = ∑ i, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
theorem map_matrix_ad (v : complex_coordinate_condition D.n R) : ad D.L S (τ ∘ v) = (ad D.L R v).map τ := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem map_mul_vec_comp_eq_comp_mul_vec (G : transform_compatible D.n R) (v : complex_coordinate_condition D.n R) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem product_field_automorphism_map {G : transform_compatible D.n R} (h : ProductFieldAutomorphism D G) : ProductFieldAutomorphism D (G.map τ) := ⟨by
    have := h.1.map τ
    rwa [RingHom.map_det] at this, fun v => by
  have k : ∀ i, G.map τ * ad D.L S (Pi.single i 1) = ad D.L S (G.map τ *ᵥ Pi.single i 1) * G.map τ := fun i => by
    rw [show (Pi.single i 1 : complex_coordinate_condition D.n S) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      map_mul_vec_comp_eq_comp_mul_vec, map_matrix_ad, map_matrix_ad, ← Matrix.map_mul, ← Matrix.map_mul, h.2]
  rw [is_transcendence_basis_sum_elim v]
  simp only [mulVec_sum, mulVec_smul, L.ad_sum_1, L.ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, k]⟩
end
theorem product_automorphism_complexify {G : transform_compatible D.n ℝ} (h : ProductFieldAutomorphism D G) : ProductFieldAutomorphism D (G.map ofReal) := product_field_automorphism_map ofRealHom h
theorem real_pair_transform_of_mul_vec_mem {G : transform_compatible D.n ℝ} (h : G *ᵥ x ∈ D.X) : real_pair_transform_condition D (G.map ofReal) x (G *ᵥ x) :=
  ⟨h, by rw [← L.complexify_mul_vec_1, sub_self, mulVec_zero]⟩

theorem shear_fixes_projected_vector (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : D.e2 ξ *ᵥ η = η := by
  have : ad D.L ℂ ξ *ᵥ η = 0 := by
    rw [← k, mulVec_mulVec]
    exact (congrArg (· *ᵥ η) (N.AnalyticDerivatives.ad_mul_projection_eq_zero (N.AnalyticDerivatives.mem_of_coordinate_extension exists_bounded_polynomial_coefficients) h)).trans (zero_mulVec _)
  simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]
theorem shear_mul_vec_base (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.e2 ξ *ᵥ block_mem_lie_algebra_iff D.y₀ = block_mem_lie_algebra_iff D.y₀ + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ block_mem_lie_algebra_iff D.y₀ = I • ξ := by rw [L.ad_mul_vec_eq_neg_swap, N.AnalyticDerivatives.eigenvalue_neg_i_of_fixed_vector (N.AnalyticDerivatives.mem_of_coordinate_extension exists_bounded_polynomial_coefficients) h, neg_smul, neg_neg]
  simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_smul, N.AnalyticDerivatives.ad_mul_vec_self_1,
    smul_zero, add_zero]
theorem annihilator_mul_ad_eq_zero (k : D.pm D.y₀ *ᵥ η = η) : D.exi_101 D.y₀ * ad D.L ℂ η = 0 := by
  have a := analytic_on_complex_ball.P.bounded_aeval_int exists_bounded_polynomial_coefficients k
  have b := analytic_on_complex_ball.P.bounded_aeval_int exists_bounded_polynomial_coefficients (w := -η) (by rw [mulVec_neg, k])
  rw [IsHypersurfacePresentation.e2, L.ad_neg_2, neg_sq, mul_add, mul_add, mul_neg] at b
  rw [IsHypersurfacePresentation.e2, mul_add, mul_add] at a
  linear_combination (norm := module) (2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • b
theorem derivation_bound_of_indicator_decomposition (A B : transform_compatible D.n ℂ) {G : ℝ → transform_compatible D.n ℂ} {G' : transform_compatible D.n ℂ} (h : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0)
    (C : transform_compatible D.n ℂ) : HasDerivAt (F := N.Mie_100 D.n) (fun t => (A * G t * B + C : transform_compatible D.n ℂ)) (A * G' * B : transform_compatible D.n ℂ) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ => (h q p).const_mul _).mul_const _).add_const _
section
open scoped Matrix.Norms.Operator
theorem has_deriv_at_exp_entry_zero {n : ℕ} (A : transform_compatible n ℝ) (i j : Fin n) : HasDerivAt (fun t : ℝ => exp (t • A) i j) (A i j) 0 := by
  have := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this
end
variable (D) in
abbrev image_kernel_factorizations (v : complex_coordinate_condition D.n ℝ) (t : ℝ) : transform_compatible D.n ℝ := exp (ad D.L ℝ (t • v))
theorem kernel_factorization_zero (v : complex_coordinate_condition D.n ℝ) : image_kernel_factorizations D v 0 = 1 := by rw [image_kernel_factorizations, zero_smul, L.ad_zero_2, NormedSpace.exp_zero]
theorem has_deriv_at_matrix_entry_zero (v : complex_coordinate_condition D.n ℝ) (i j) : HasDerivAt (fun t => (image_kernel_factorizations D v t).map ofReal i j) (ad D.L ℂ (block_mem_lie_algebra_iff v) i j) 0 := by
  simp only [image_kernel_factorizations, L.ad_smul_of_comm_ring, L.ad_complexification]
  exact (has_deriv_at_exp_entry_zero _ i j).ofReal_comp
theorem matrix_path_family_condition (v : complex_coordinate_condition D.n ℝ) (t : ℝ) : analytic_on_complex_ball.differential_height_family_condition D (image_kernel_factorizations D v t) := L.exp_ad_preserves_locus D _
theorem tendsto_orbit_nhds_within (v : complex_coordinate_condition D.n ℝ) (hx : x ∈ D.X) : Tendsto (fun t => image_kernel_factorizations D v t *ᵥ x) (𝓝 0) (𝓝[D.X] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (matrix_path_family_condition v t).2 x hx⟩
  refine Continuous.tendsto' ?_ _ _ (by rw [kernel_factorization_zero, one_mulVec])
  simp only [image_kernel_factorizations, L.ad_smul_of_comm_ring]
  exact (L.continuous_exp_smul_1 _).matrix_mulVec continuous_const
theorem has_deriv_at_det_one {n : ℕ} : ∃ T : (Fin n → Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun M : Fin n → Fin n → ℂ => det M) T (1 : transform_compatible n ℂ) ∧
    ∀ V : transform_compatible n ℂ, T V = V.trace := by
  have a : DifferentiableAt ℂ (fun M : Fin n → Fin n → ℂ => det M) (1 : transform_compatible n ℂ) :=
    (matrix_regular_at.det (𝕜 := ℂ) (F := fun M : Fin n → Fin n → ℂ => M) fun i j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt _).differentiableAt
  refine ⟨_, a.hasFDerivAt, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, det (1 + t • V) = 1 + trace V * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t V⟩
  refine (N.AnalyticDerivatives.fderiv_block_component (ψ := fun t => trace V + p.eval t * t) (c := 1) a
    ((p.differentiableAt.mul differentiableAt_id).const_add _) fun t => (hp t).trans ?_).trans (by simp)
  rw [smul_eq_mul]
  ring

variable (D) in
def V (Z ξ : complex_coordinate_condition D.n ℂ) : complex_coordinate_condition D.n ℂ := D.pm D.y₀ *ᵥ D.e2 (-ξ) *ᵥ Z
variable (D) in
def la (Z ξ : complex_coordinate_condition D.n ℂ) : ℂ := (D.exi_101 D.y₀ * ad D.L ℂ Z * (D.e2 ξ * D.exi_101 D.y₀)).trace
variable (D) in
def T (k : ℕ) (Z : complex_coordinate_condition D.n ℂ) (φ : complex_coordinate_condition D.n ℂ → ℂ) (ξ : complex_coordinate_condition D.n ℂ) : ℂ := fderiv ℂ φ ξ (V D Z ξ) - k * la D Z ξ * φ ξ
variable (D) in
def block_diagonal_sum (k : ℕ) (Z : complex_coordinate_condition D.n ℂ) (f : differential_generation_condition D) : differential_generation_condition D := fun y => hypersurface_presentation_inr D k (re ∘ Z) f y + I * hypersurface_presentation_inr D k (im ∘ Z) f y
def SubmoduleLimitModel (φ : complex_coordinate_condition D.n ℂ → ℂ) (f : differential_generation_condition D) (y : complex_coordinate_condition D.n ℝ) : Prop :=
  AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
theorem glued_residue_data_cons (w : List (complex_coordinate_condition D.n ℂ)) : exists_glued_residue_data D k (Z :: w) f = block_diagonal_sum D k Z (exists_glued_residue_data D k w f) := rfl
theorem glued_residue_data_append_singleton (w : List (complex_coordinate_condition D.n ℂ)) : exists_glued_residue_data D k (w ++ [Z]) f = exists_glued_residue_data D k w (block_diagonal_sum D k Z f) := List.foldr_append
theorem tre_100 (a : ℂ) : T D k (a • Z + Z') φ ξ = a * T D k Z φ ξ + T D k Z' φ ξ := by
  simp only [T, V, la, mulVec_add, mulVec_smul, L.ad_add_3, L.ad_smul_of_comm_ring, mul_add, add_mul, map_add, map_smul, trace_add,
    mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring
theorem operator_eq_fderiv_of_fixed (h : D.pm D.y₀ *ᵥ ξ = ξ) (e : D.pm D.y₀ *ᵥ η = η) : T D k η φ ξ = fderiv ℂ φ ξ η := by
  rw [T, V, la, annihilator_mul_ad_eq_zero e, shear_fixes_projected_vector (by rw [mulVec_neg, h]) e, e, zero_mul, trace_zero, mul_zero, zero_mul, sub_zero]
theorem analytic_at_fderiv_apply_2 {v : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℂ} (h : AnalyticAt ℂ φ ξ) (a : AnalyticAt ℂ v ξ) :
    AnalyticAt ℂ (fun ξ => fderiv ℂ φ ξ (v ξ)) ξ :=
  ((ContinuousLinearMap.id ℂ (complex_coordinate_condition D.n ℂ →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv a
theorem analytic_at_differential_operator (h : AnalyticAt ℂ φ ξ) : AnalyticAt ℂ (T D k Z φ) ξ :=
  have i : local_section_family_1 (analytic_at_subalgebra ξ) fun v : complex_coordinate_condition D.n ℂ => v := analytic_germ_iff_analytic_at.2 analyticAt_id
  (analytic_at_fderiv_apply_2 h (analytic_germ_iff_analytic_at.1 ((theta_conjugation_relation.const _).aeval_preserves_congruence ((local_section_family_1.e2 i.exi_106).aeval_preserves_congruence (local_section_family_1.const Z))))).sub ((analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ => ((theta_conjugation_relation.const _).mul ((local_section_family_1.e2 i).mul (theta_conjugation_relation.const _))) j j)).mul h)
theorem SubmoduleLimitModel.self (h : SubmoduleLimitModel φ f y) (hy : y ∈ D.X) : f y = φ (D.co D.y₀ y) := h.2.self_of_nhdsWithin hy
theorem SubmoduleLimitModel.congr (h : SubmoduleLimitModel φ f y) (e : f =ᶠ[𝓝[D.X] y] g) : SubmoduleLimitModel φ g y :=
  ⟨h.1, (h.2.and e).mono fun _ a => a.2.symm.trans a.1⟩

variable (ch : analytic_matrix_condition_17)
include ch
theorem eventually_distance_bound_of_rationality (hx : x ∈ D.X) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := (((ch D).1 _ exists_bounded_polynomial_coefficients).2 x hx).1
theorem embedding_substitution_identity {G : transform_compatible D.n ℂ} (t : real_pair_transform_condition D G D.y₀ y) (e : G *ᵥ block_mem_lie_algebra_iff D.y₀ = block_mem_lie_algebra_iff D.y₀ + I • η) (k : D.pm D.y₀ *ᵥ η = η) :
    D.co D.y₀ y = η := by
  have d := (((ch D).1 _ exists_bounded_polynomial_coefficients).2 y t.1).2.2.1
  have z : D.pm y * D.exi_101 y = 0 := (N.AnalyticDerivatives.negative_imaginary_eigenprojection (N.AnalyticDerivatives.map_mod_principal_mul (N.AnalyticDerivatives.mem_of_coordinate_extension t.1))).2
  have h : D.pm y *ᵥ D.exi_101 y *ᵥ _ = D.pm y *ᵥ _ := congrArg (D.pm y *ᵥ ·) t.2
  rw [mulVec_mulVec, z, zero_mulVec, e, mulVec_sub, show D.pm y *ᵥ block_mem_lie_algebra_iff y = 0 from N.AnalyticDerivatives.transformed_matrix_kills_kernel (N.AnalyticDerivatives.ad_mul_vec_self_1 _),
    mulVec_add, mulVec_smul, zero_sub] at h
  have a : (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) *ᵥ η = I • D.pm y *ᵥ block_mem_lie_algebra_iff D.y₀ := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k, sub_mulVec 1 (D.pm D.y₀), one_mulVec, k, sub_self, mulVec_zero,
      add_zero, eq_neg_of_add_eq_zero_left (neg_eq_zero.1 h.symm), smul_neg, smul_smul, I_mul_I, neg_smul, neg_neg, one_smul]
  rw [IsHypersurfacePresentation.co, ← mulVec_smul, ← a, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
theorem tendsto_coordinate_within_domain (hy : y ∈ D.X) : Tendsto (D.co D.y₀) (𝓝[D.X] y) (𝓝 (D.co D.y₀ y)) := ((ch D).1 _ exists_bounded_polynomial_coefficients).1 y hy
theorem SubmoduleLimitModel.mab_100 (h : SubmoduleLimitModel φ f y) (hy : y ∈ D.X) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ SubmoduleLimitModel φ f x :=
  (eventually_mem_nhdsWithin).and
    (((tendsto_coordinate_within_domain ch hy).eventually h.1.eventually_analyticAt).and (eventually_eventually_nhdsWithin.2 h.2))
theorem eval_inv_1 (hx : x ∈ D.X) : D.e2 (-D.co D.y₀ x) * E D x = 1 :=
  holds_after_finite_extension.NaturalScalarFamilyCondition.e_neg_mul_of_eigenvector D.mem (N.AnalyticDerivatives.eigenvalue_neg_i_of_fixed_vector (N.AnalyticDerivatives.mem_of_coordinate_extension exists_bounded_polynomial_coefficients) (eventually_distance_bound_of_rationality ch hx))

variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
include weighted_projectors_mul_inverse
theorem automorphy_factor_one (hx : x ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous 1 x = 1 := by
  rw [analytic_on_complex_ball.P.automorphy_factor_eq_det, analytic_on_complex_ball.P.compression_eq_one (by rw [one_mul, (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).2.2, analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients]), det_one]
theorem automorphy_factor_ne_zero_3 {G : transform_compatible D.n ℂ} (hx : x ∈ D.X) (a : ProductFieldAutomorphism D G) (t : real_pair_transform_condition D G x y) : D.automorphy_factor_pow_ne_zero_and_continuous G x ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((automorphy_factor_cocycle ch weighted_projectors_mul_inverse hx a t G⁻¹).symm.trans (by rw [nonsing_inv_mul _ a.1, automorphy_factor_one ch weighted_projectors_mul_inverse hx]))
theorem orbit_factor_derivative_at_zero (v : complex_coordinate_condition D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.automorphy_factor_pow_ne_zero_and_continuous ((image_kernel_factorizations D v t).map ofReal) x) (la D (block_mem_lie_algebra_iff v) (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := has_deriv_at_det_one (n := D.n)
  have := (a.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (derivation_bound_of_indicator_decomposition (D.exi_101 D.y₀) (E D x * D.exi_101 D.y₀) (has_deriv_at_matrix_entry_zero v) (1 - D.exi_101 D.y₀)) (by
    rw [kernel_factorization_zero, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, ← mul_assoc, (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).2.2, analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients,
      add_sub_cancel])
  simp only [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, mul_assoc _ (D.e2 _)]
  exact this.congr_deriv (b _)

variable (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion)
include permuted_coordinate_valuation_gap
theorem orbit_vector_derivative_at_zero (v : complex_coordinate_condition D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.co D.y₀ (image_kernel_factorizations D v t *ᵥ x)) (V D (block_mem_lie_algebra_iff v) (D.co D.y₀ x)) 0 := by
  obtain ⟨Φ, a, b, h⟩ := permuted_coordinate_valuation_gap D _ exists_bounded_polynomial_coefficients _ exists_bounded_polynomial_coefficients
  have i := eval_inv_1 ch hx
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx
  have curve_point_vanishing_of_fiber_hypotheses := product_automorphism_inv c1 i'
  have d := derivation_bound_of_indicator_decomposition (D.e2 (-D.co D.y₀ x)) (E D x) (has_deriv_at_matrix_entry_zero v) 0
  have e : (1 : transform_compatible D.n ℂ) = D.e2 (-D.co D.y₀ x) * (image_kernel_factorizations D v 0).map ofReal * E D x + 0 := by
    rw [kernel_factorization_zero, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, i, add_zero]
  have t : Tendsto (fun t => D.e2 (-D.co D.y₀ x) * (image_kernel_factorizations D v t).map ofReal * E D x + 0) (𝓝 0) (𝓝 (1 : transform_compatible D.n ℂ)) :=
    e ▸ d.continuousAt.tendsto
  have m := fun x hx G y a t => (((weighted_projectors_mul_inverse D).2.2 x hx).2.2.2 G y a t).2.1
  refine ((((a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d e).const_add
    (D.co D.y₀ x)).congr_deriv ?_).congr_of_eventuallyEq ((t.eventually (h _ univ_mem)).mono fun s hs => ?_)
  · rw [curve_point_vanishing_of_fiber_hypotheses.2, mul_assoc, i, mul_one]
    exact b _ rfl
  · have r := matrix_path_family_condition v s
    have a1 : ProductFieldAutomorphism D (D.e2 (-D.co D.y₀ x) * (image_kernel_factorizations D v s).map ofReal * E D x + 0) := by
      rw [add_zero]; exact matrix_condition_mul_1 (matrix_condition_mul_1 curve_point_vanishing_of_fiber_hypotheses (product_automorphism_complexify r.1)) c1
    obtain ⟨y, -, mixed_anticommutator_eq_scaled_delta, y2⟩ := hs a1
    obtain ⟨evr_100, blm_100, -⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse mixed_anticommutator_eq_scaled_delta.1
    refine (embedding_substitution_identity ch ((m _ exists_bounded_polynomial_coefficients _ _ evr_100 blm_100 _ _ c1).1 ((m _ exists_bounded_polynomial_coefficients _ _ a1 mixed_anticommutator_eq_scaled_delta _ _ c1).2 ?_)) ?_ ?_).trans (congrArg (_ + ·) y2)
    · rw [add_zero, ← mul_assoc, ← mul_assoc, i', one_mul]
      exact (m _ exists_bounded_polynomial_coefficients _ _ c1 c2 _ _ (product_automorphism_complexify r.1)).1 (real_pair_transform_of_mul_vec_mem (r.2 x hx))
    · rw [← mulVec_mulVec, shear_mul_vec_base (eventually_distance_bound_of_rationality ch mixed_anticommutator_eq_scaled_delta.1), mulVec_add, mulVec_smul, shear_mul_vec_base (eventually_distance_bound_of_rationality ch hx), shear_fixes_projected_vector (eventually_distance_bound_of_rationality ch hx) (eventually_distance_bound_of_rationality ch mixed_anticommutator_eq_scaled_delta.1),
        smul_add, add_assoc]
    · rw [mulVec_add, eventually_distance_bound_of_rationality ch hx, eventually_distance_bound_of_rationality ch mixed_anticommutator_eq_scaled_delta.1]
theorem presentation_eq_coordinate_transform (v : complex_coordinate_condition D.n ℝ) (hx : x ∈ D.X) (h : SubmoduleLimitModel φ f x) : hypersurface_presentation_inr D k v f x = T D k (block_mem_lie_algebra_iff v) φ (D.co D.y₀ x) := by
  have e : D.co D.y₀ x = D.co D.y₀ (image_kernel_factorizations D v 0 *ᵥ x) := by rw [kernel_factorization_zero, one_mulVec]
  have j : D.automorphy_factor_pow_ne_zero_and_continuous ((image_kernel_factorizations D v 0).map ofReal) x = 1 := by rw [kernel_factorization_zero, Matrix.map_one _ ofReal_zero ofReal_one, automorphy_factor_one ch weighted_projectors_mul_inverse hx]
  refine (((((h.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (orbit_vector_derivative_at_zero ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap v hx) e).fun_div
    ((orbit_factor_derivative_at_zero ch weighted_projectors_mul_inverse v hx).fun_pow k) (by rw [j, one_pow]; exact one_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq
      (((tendsto_orbit_nhds_within v hx).eventually h.2).mono fun t ht => congrArg (· / _) ht)).deriv
  simp only [j, one_pow, Function.comp, ← e, T, div_one, mul_one, ContinuousLinearMap.coe_restrictScalars']
  ring
theorem block_sum_eq_coordinate_operator (hx : x ∈ D.X) (h : SubmoduleLimitModel φ f x) : block_diagonal_sum D k Z f x = T D k Z φ (D.co D.y₀ x) := by
  rw [block_diagonal_sum, presentation_eq_coordinate_transform ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap _ hx h, presentation_eq_coordinate_transform ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap _ hx h, add_comm, ← tre_100]
  exact congrArg (T D k · φ _) ((add_comm _ _).trans (holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition Z).symm)
theorem SubmoduleLimitModel.exists_continuous_polynomial_divided_difference (h : SubmoduleLimitModel φ f y) (hy : y ∈ D.X) : SubmoduleLimitModel (T D k Z φ) (block_diagonal_sum D k Z f) y :=
  ⟨analytic_at_differential_operator h.1, (h.mab_100 ch hy).mono fun _ a => block_sum_eq_coordinate_operator ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap a.1 a.2⟩
theorem quadratic_phase_expansion {G : transform_compatible D.n ℝ} (r : analytic_on_complex_ball.differential_height_family_condition D G) (hy : y ∈ D.X) : ∃ Ψ : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℂ, AnalyticAt ℂ Ψ (D.co D.y₀ y) ∧
    ∀ᶠ x in 𝓝[D.X] y, D.co D.y₀ (G *ᵥ x) = Ψ (D.co D.y₀ x) := by
  obtain ⟨Φ, a, -, h⟩ := permuted_coordinate_valuation_gap D _ exists_bounded_polynomial_coefficients _ (r.2 y hy)
  have m := fun G y a t => ((weighted_projectors_mul_inverse D).2.2 _ exists_bounded_polynomial_coefficients).2.2.2 G y a t
  have c := fun x (hx : x ∈ D.X) => matrix_condition_mul_1 (product_automorphism_complexify r.1) (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).1
  have t := fun x (hx : x ∈ D.X) =>
    ((m _ _ (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).1 (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).2.1).2.1 _ _ (product_automorphism_complexify r.1)).1 (real_pair_transform_of_mul_vec_mem (r.2 x hx))
  have u := mul_nonsing_inv _ (c y hy).1
  have a1 : AnalyticAt ℂ (F := N.Mie_100 D.n) (fun q => (G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹ : transform_compatible D.n ℂ))
    (D.co D.y₀ y) := (((theta_conjugation_relation.const _).mul (local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 analyticAt_id))).mul (theta_conjugation_relation.const _)).ana_103
  have t1 : Tendsto (fun q => G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹) (𝓝 (D.co D.y₀ y)) (𝓝 1) :=
    u ▸ a1.continuousAt.tendsto
  refine ⟨_, a.comp_of_eq a1 u, ?_⟩
  filter_upwards [(t1.comp (tendsto_coordinate_within_domain ch hy)).eventually (h _ univ_mem), self_mem_nhdsWithin] with x q hx
  have a2 := matrix_condition_mul_1 (c x hx) (product_automorphism_inv (c y hy) u)
  obtain ⟨y', -, blm_100, def_100⟩ := q a2
  have par_102 := ((m _ _ (c y hy) (t y hy)).2.1 _ _ a2).1 blm_100
  rw [nonsing_inv_mul_cancel_right _ _ (c y hy).1] at par_102
  exact (m _ _ (c x hx) (t x hx)).1 _ par_102 ▸ def_100

end finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
