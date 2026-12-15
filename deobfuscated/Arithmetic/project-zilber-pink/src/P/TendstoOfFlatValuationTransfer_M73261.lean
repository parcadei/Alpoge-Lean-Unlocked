import P.MulEqOfComplexStructureCommutator_M00708

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ValuedLinearMap
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Function LocalPolynomialHeights
open W (valuative_differential_condition)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le FilteredRationalSection Sig_100 zilber_pink_height_conjecture ad_intertwine_mul_vec)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 differential_height_family_condition)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients matrix_action_mem_of_maps_le norm_leading_coeff_mul_le)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open Z.PolynomialDifferentials_2 (product_automorphism_of_real_1 real_pair_transform_of_mul_vec exists_matrix_transport lift_satisfies_family_condition map_of_real_mul_eq_one)
section
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : complex_coordinate_condition D.n ℝ} {x y : complex_coordinate_condition H.n ℝ}
structure AffineLieDomainMap (H D : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : complex_coordinate_condition D.n ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
namespace AffineLieDomainMap
variable (h : AffineLieDomainMap H D φ z)
include h
theorem pm (y : complex_coordinate_condition H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  have a : D.complex_structure_intertwine (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.complex_structure_intertwine y := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ad_complexification, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, ad_add_3, Matrix.add_mul, h.hom, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, add_zero]
  intertwine_smul _ (intertwining_sub (intertwine_smul I a) (intertwine_sq a))
theorem translated_matrix_annihilates_vector (y : complex_coordinate_condition H.n ℝ) : D.complex_structure_intertwine (φ *ᵥ y + z) *ᵥ block_mem_lie_algebra_iff z = (0 : ℂ) • block_mem_lie_algebra_iff z := by
  rw [complex_structure_intertwines_adjoint, ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap (φ *ᵥ y), mulVec_mulVec, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, zero_mulVec, neg_zero, ad_mul_vec_self_1, add_zero, block_coordinates_eq_real, map_zero, zero_smul]
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := inverse_intertwines_1 (intertwines_add (intertwine_mul (h.pm x) (h.pm y)) (intertwine_mul (intertwining_sub intertwines_one (h.pm x)) (intertwining_sub intertwines_one (h.pm y))))
    (((hypersurface_analytic_matrix_condition D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((hypersurface_analytic_matrix_condition H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [IsHypersurfacePresentation.co, IsHypersurfacePresentation.co, AffineLieEmbedding.complexify_affine_map, mulVec_add, (matrix_eigenvector_identity (h.translated_matrix_annihilates_vector x)).1, intertwine_mul_vec (h.pm x), mulVec_smul, ← intertwine_mul_vec k]
  simp
theorem affine_pullback_mem (k : zilber_pink_height_conjecture) {f : complex_coordinate_condition D.n ℝ → ℂ} (a : f ∈ D.affine_pullback_mem) : (fun y => f (φ *ᵥ y + z)) ∈ H.affine_pullback_mem := by
  obtain ⟨a, C, c, b⟩ := a
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ exists_bounded_polynomial_coefficients)).1 f).1 a
  refine ⟨⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co exists_bounded_polynomial_coefficients hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co exists_bounded_polynomial_coefficients hx))⟩,
    |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem analytic_matrix_reduction : AffineLieDomainMap H (norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)) φ z := ⟨h.hom, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, fun y hy => (analytic_on_complex_ball.P.rebase_carrier _).ge (h.mem y hy)⟩
end AffineLieDomainMap

theorem exists_nonvanishing_intertwiner (cn : smooth_continuity_condition_2) (hz : z ∈ D.X) : ∃ u ∈ D.affine_pullback_mem, ∀ y ∈ D.X, u y ≠ 0 ∧ ∀ g, differential_height_family_condition D g →
    u (g *ᵥ y) * ad_intertwine_mul_vec D g y = ad_intertwine_mul_vec (norm_leading_coeff_mul_le hz) g y * u y := by
  obtain ⟨G, G', r, r', e, f⟩ := exists_matrix_transport hz
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ z := by rw [← f, i.symm.matrix_evaluations_eq_on_domain]
  have j : ∀ M y, (norm_leading_coeff_mul_le hz).automorphy_factor_pow_ne_zero_and_continuous M y = D.automorphy_factor_pow_ne_zero_and_continuous (i.exists_alg_equiv_of_fixed_values M) (G' *ᵥ y) := fun M y => (i.automorphy_factor_pow_ne_zero_and_continuous (m := analytic_on_complex_ball.P.field_range_le_of_ratios_generate hz) (m' := D.mem) f' M y).symm
  have o : ∀ y ∈ D.X, ∀ M, (norm_leading_coeff_mul_le hz).automorphy_factor_pow_ne_zero_and_continuous M y * ad_intertwine_mul_vec D G' y = D.automorphy_factor_pow_ne_zero_and_continuous (G'.map ofReal * M) y := fun y m M => by
    rw [j, ← automorphy_factor_mul_map_of_real r' m, i.lie_target_unique, mul_assoc, map_of_real_mul_eq_one e, mul_one]
  exact ⟨ad_intertwine_mul_vec D G', analytic_on_complex_ball.P.automorphy_factor_mem cn (G'.map ofReal), fun y m => ⟨((cn D).1 _ (product_automorphism_of_real_1 r'.1) _ m _ (real_pair_transform_of_mul_vec r' m)).1, fun g p =>
    (automorphy_factor_mul_map_of_real p m _).symm.trans (o y m _).symm⟩⟩

theorem intertwine_one (cn : smooth_continuity_condition_2) (hz : z ∈ D.X) : ad_intertwine_mul_vec D 1 z = 1 := by
  rw [ad_intertwine_mul_vec, Matrix.map_one _ ofReal_zero ofReal_one, analytic_on_complex_ball.P.automorphy_factor_one cn hz]
theorem co_self : D.co z z = 0 := by
  rw [IsHypersurfacePresentation.co, (matrix_eigenvector_identity (s := 0) (by rw [complex_structure_intertwines_adjoint, ad_mul_vec_self_1, block_coordinates_eq_real, map_zero, zero_smul])).1]; simp

theorem exists_embedding_transcendental_image (cn : smooth_continuity_condition_2) {t₀ t u v : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℝ} (c₀ : ad D.L ℝ t₀ * φ = 0) (c : ad D.L ℝ t * φ = 0)
    (b : D.y₀ = φ *ᵥ y + t₀) (m : φ *ᵥ y + t ∈ D.X) (m₀ : φ *ᵥ x + t₀ ∈ D.X) (m₁ : φ *ᵥ x + t ∈ D.X)
    (w : D.co D.y₀ (φ *ᵥ y + t) = block_mem_lie_algebra_iff u + I • block_mem_lie_algebra_iff v) (eventually_one_le_weighted_norm_sq : ad D.L ℝ u * φ = 0) (commuting_span_involution_bound : ad D.L ℝ v * φ = 0) (a : ProductFieldAutomorphism D g)
    (f : ∀ s, ad D.L ℝ s * φ = 0 → g *ᵥ s = s) : ad_intertwine_mul_vec D g (φ *ᵥ x + t) = ad_intertwine_mul_vec D g (φ *ᵥ x + t₀) := by
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := analytic_on_complex_ball.P.exists_chart_for_parameter_fiber hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 m
  have tez_100 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * φ.map ofReal = 0 := by
    rw [w, ad_add_3, ad_smul_of_comm_ring, Matrix.add_mul, Matrix.smul_mul, ad_complexification, ad_complexification, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, eventually_one_le_weighted_norm_sq, commuting_span_involution_bound, Matrix.map_zero _ ofReal_zero,
      smul_zero, add_zero]
  have twm_100 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * g.map ofReal = g.map ofReal * ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) := by
    rw [(product_automorphism_of_real_1 a).2, w, mulVec_add, mulVec_smul, ← complexify_mul_vec_1, ← complexify_mul_vec_1, f u eventually_one_le_weighted_norm_sq, f v commuting_span_involution_bound]
  have e1 : analytic_on_complex_ball.P.E D (φ *ᵥ y + t) * φ.map ofReal = φ.map ofReal := by
    rw [analytic_on_complex_ball.P.E, IsHypersurfacePresentation.e2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, pow_two, Matrix.mul_assoc, tez_100]; simp
  have e2 : analytic_on_complex_ball.P.E D (φ *ᵥ y + t) * g.map ofReal = g.map ofReal * analytic_on_complex_ball.P.E D (φ *ᵥ y + t) :=
    intertwines_add (intertwines_add intertwines_one twm_100) (intertwine_smul _ (intertwine_sq twm_100))
  generalize analytic_on_complex_ball.P.E D (φ *ᵥ y + t) = N at n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power e1 e2
  have k : ∀ M y, D.automorphy_factor_pow_ne_zero_and_continuous (N * M) y = D.automorphy_factor_pow_ne_zero_and_continuous M y := fun M y => by rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, ← mul_assoc _ N, polynomial_bound_by_sixth_power]
  have d : ∀ y, block_mem_lie_algebra_iff (φ *ᵥ y + t) - N *ᵥ block_mem_lie_algebra_iff (φ *ᵥ y + t₀) = block_mem_lie_algebra_iff t - N *ᵥ block_mem_lie_algebra_iff t₀ := fun y => by
    rw [AffineLieEmbedding.complexify_affine_map, AffineLieEmbedding.complexify_affine_map, mulVec_add, mulVec_mulVec, e1, add_sub_add_left_eq_sub]
  have o : ∀ {s}, ad D.L ℝ s * φ = 0 → ∀ y, ad D.L ℂ (block_mem_lie_algebra_iff (φ *ᵥ y)) *ᵥ block_mem_lie_algebra_iff s = 0 := fun e y => by
    rw [ad_complexification, ← complexify_mul_vec_1, ad_mul_vec_eq_neg_swap, mulVec_mulVec, e, zero_mulVec, neg_zero, block_coordinates_eq_real, map_zero]
  have r : ∀ y, D.complex_structure_intertwine (φ *ᵥ y + t) *ᵥ (block_mem_lie_algebra_iff t - N *ᵥ block_mem_lie_algebra_iff t₀) = D.complex_structure_intertwine t *ᵥ (block_mem_lie_algebra_iff t - N *ᵥ block_mem_lie_algebra_iff t₀) := fun y => by
    have := n1.2 (block_mem_lie_algebra_iff (φ *ᵥ y))
    rw [show N *ᵥ block_mem_lie_algebra_iff (φ *ᵥ y) = block_mem_lie_algebra_iff (φ *ᵥ y) by rw [complexify_mul_vec_1, mulVec_mulVec, e1]] at this
    rw [IsHypersurfacePresentation.complex_structure_intertwine, AffineLieEmbedding.complexify_affine_map, ← complexify_mul_vec_1, ad_add_3, add_mulVec, mulVec_sub, o c, intertwine_mul_vec this.symm, o c₀, mulVec_zero, sub_zero, zero_add, IsHypersurfacePresentation.complex_structure_intertwine]
  have p := power_growth_estimate_of_le_pow.2
  rw [b, d] at p
  have q : D.complex_structure_intertwine (φ *ᵥ y + t) *ᵥ (block_mem_lie_algebra_iff t - N *ᵥ block_mem_lie_algebra_iff t₀) = I • (block_mem_lie_algebra_iff t - N *ᵥ block_mem_lie_algebra_iff t₀) := by
    rw [← p, mulVec_mulVec, analytic_on_complex_ball.P.complex_structure_mul_projection_1 m, smul_mulVec]
  have := analytic_on_complex_ball.P.automorphy_factor_cocycle hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 m₀ n1 (y' := φ *ᵥ x + t) ⟨m₁, by
    rw [d, (matrix_eigenvector_identity ((r x).trans ((r y).symm.trans q))).2, ← (matrix_eigenvector_identity q).2, p]⟩ (g.map ofReal)
  rw [← e2, k, ← mul_one N, k, analytic_on_complex_ball.P.automorphy_factor_one cn m₀, mul_one] at this
  exact this.symm

theorem quadratic_form_neg_on_centralizer (hz : z ∈ D.X) {v : complex_coordinate_condition D.n ℝ} (e : ad D.L ℝ z *ᵥ v = 0) (n : v ≠ 0) : v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v < 0 := by
  have := (analytic_on_complex_ball.P.field_range_le_of_ratios_generate hz).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_zero,
    smul_zero, add_zero, dotProduct_neg, neg_pos] at this
theorem affine_embedding_scale_pos {q : ℝ} (h : AffineLieEmbedding H D φ z q) (n : H.y₀ ≠ 0) : 0 < q := by
  have a := quadratic_form_neg_on_centralizer (h.mem _ exists_bounded_polynomial_coefficients) (v := φ *ᵥ H.y₀) (by rw [intertwine_mul_vec (h.affine_ad_intertwines _), ad_mul_vec_self_1, mulVec_zero])
    fun e => n (h.inj (e.trans (mulVec_zero φ).symm))
  rw [← vecMul_transpose φ, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h.scaled_mul_mem_filtration, smul_mulVec, dotProduct_smul] at a
  exact pos_of_mul_neg_left a (quadratic_form_neg_on_centralizer exists_bounded_polynomial_coefficients (ad_mul_vec_self_1 _) n).le
end

section
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : matrix_transformation_group D.n}
theorem eq_of_small_weighted_congruence (f : ∀ t, ad D.L ℚ t * φ = 0 → inv_height_bound_iff_mul_mem γ *ᵥ t = t) (t : complex_coordinate_condition D.n ℝ) (c : ad D.L ℝ t * exists_positive_trace_ratio φ = 0) : exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ t = t :=
  (mul_vec_mem_of_generators (U := LinearMap.eqLocus (pairing_condition_of_abs_det_le γ).mulVecLin LinearMap.id) (W := LinearMap.eqLocus (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin LinearMap.id)).2
    (fun x (e : pairing_condition_of_abs_det_le γ *ᵥ x = x) => show exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ cartier_operator_of_perfect_field x = cartier_operator_of_perfect_field x by rw [← integral_matrix_cast_eq, lifted_matrix_mul_vec, e]) (mem_real_span_of_rational_duals.2 fun l => f _ (Matrix.ext fun i j => by
      have := congrFun (linear_map_ad_mul_vec (L := D.L) l t (φ *ᵥ Pi.single j 1)) i
      rw [← lifted_matrix_mul_vec, mulVec_mulVec, c, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero l)))
theorem weighted_witness_expansion (s : valuative_differential_condition H) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (n : φ ≠ 0) : φ.rank = H.n := by
  have k : LinearMap.ker φ.mulVecLin = ⊥ := (s.2 _ fun x y (e : φ *ᵥ y = 0) => show φ *ᵥ _ = 0 by
    rw [← intertwine_mul_vec (a x).symm, e, mulVec_zero]).resolve_right fun t => n (mulVec_injective (funext fun v =>
      (show φ *ᵥ v = 0 from t.ge Submodule.mem_top).trans (zero_mulVec v).symm))
  have := φ.mulVecLin.finrank_range_add_finrank_ker
  rwa [k, finrank_bot, add_zero, Module.finrank_fin_fun] at this
theorem scalar_eq_zero_of_zero_map (s : valuative_differential_condition H) {q : ℚ} (n : φ = 0) (k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ) : q = 0 := by
  have : NeZero H.n := ⟨(is_adjoint_weight_basis.Int_101.valuation_eq_uniformizer_pow_2 s).ne'⟩
  rw [n, Matrix.mul_zero] at k
  exact (smul_eq_zero.1 k.symm).resolve_right fun e => killing_det_ne_zero (R := ℚ) H.mem (by rw [e, det_zero])
end

variable {D D' : IsHypersurfacePresentation} {m : ℕ} {E : Fin m → IsHypersurfacePresentation} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : complex_coordinate_condition D'.n ℝ} {y : complex_coordinate_condition D.n ℝ} {j : Fin m} {q : ℚ}
variable (π ι α z j) in
def valuation_bound_weighted_family (y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D'.n ℝ := exists_positive_trace_ratio α *ᵥ (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y) + z
theorem exists_bounded_homogeneous_matrix (y x) : exists_positive_trace_ratio α *ᵥ (exists_positive_trace_ratio (ι j) *ᵥ x + (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y)) + z = exists_positive_trace_ratio (α * ι j) *ᵥ x + valuation_bound_weighted_family π ι α z j y := by
  rw [mulVec_add, mulVec_mulVec x, matrix_transform_mul_1, add_assoc, valuation_bound_weighted_family]
variable (π ι j) in
theorem valuation_le_of_power_ratio_mem (y) : exists_positive_trace_ratio α *ᵥ y + z = exists_positive_trace_ratio (α * ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y + valuation_bound_weighted_family π ι α z j y := by rw [← exists_bounded_homogeneous_matrix, add_sub_cancel]
variable (c : DirectSumDecomposition D E π ι)
include c
theorem block_projection_1 (x y) : exists_positive_trace_ratio (π j) *ᵥ (exists_positive_trace_ratio (ι j) *ᵥ x + (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y)) = x := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (exists_positive_trace_ratio (π j)), c.o', one_mulVec, one_mulVec, sub_self, add_zero]
theorem project_tail_blocks {i} (n : i ≠ j) (x y) : exists_positive_trace_ratio (π i) *ᵥ (exists_positive_trace_ratio (ι j) *ᵥ x + (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y)) = exists_positive_trace_ratio (π i) *ᵥ y := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (exists_positive_trace_ratio (π i)), c.z' i j n, zero_mulVec, zero_mulVec, sub_zero, zero_add]
theorem exists_simple_lie_retract (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (j x) :
    α * ι j * ad (E j).L ℚ x = ad D'.L ℚ ((α * ι j) *ᵥ x) * (α * ι j) := by
  rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← l, Matrix.mul_assoc, Matrix.mul_assoc, c.mul_106, mulVec_mulVec, c.o, one_mulVec]
variable (h : AffineLieDomainMap D D' (exists_positive_trace_ratio α) z)
include h
theorem box_divisibility_of_separation {u} (e : exists_positive_trace_ratio (π j) *ᵥ u = 0) : ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ u) * exists_positive_trace_ratio (α * ι j) = 0 := by
  rw [matrix_transform_mul_1, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, c.ad_inclusion_eq, e, ad_zero_2, Matrix.mul_zero, Matrix.mul_zero]
theorem eq_zero_of_forall_lie_eq_zero (j y) : ad D'.L ℝ (valuation_bound_weighted_family π ι α z j y) * exists_positive_trace_ratio (α * ι j) = 0 := by
  rw [valuation_bound_weighted_family, ad_add_3, Matrix.add_mul, box_divisibility_of_separation c h (by simpa using block_projection_1 c (j := j) 0 y), matrix_transform_mul_1, ← Matrix.mul_assoc, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.zero_mul, add_zero]
theorem affine_combination_mem_target (hy : y ∈ D.X) (x) (hx : x ∈ (E j).X) : exists_positive_trace_ratio (α * ι j) *ᵥ x + valuation_bound_weighted_family π ι α z j y ∈ D'.X := by
  rw [← exists_bounded_homogeneous_matrix]; exact h.mem _ ((c.e721402 hy j).mem x hx)
variable (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : (α * ι j)ᵀ * scaled_mul_mem_filtration D'.L ℚ * (α * ι j) = q • scaled_mul_mem_filtration (E j).L ℚ)
include l k
theorem affine_lie_embedding_of_ne_zero (n : α * ι j ≠ 0) : AffineLieEmbedding (E j) D' (exists_positive_trace_ratio (α * ι j)) (valuation_bound_weighted_family π ι α z j D.y₀) q :=
  affine_lie_embedding_of_similitude (weighted_witness_expansion (c.s j) (exists_simple_lie_retract c l j) n) (exists_simple_lie_retract c l j) (fun x => by rw [← lifted_matrix_mul_vec, mulVec_mulVec, eq_zero_of_forall_lie_eq_zero c h, zero_mulVec]) (affine_combination_mem_target c h exists_bounded_polynomial_coefficients) k
theorem dot_mul_vec_nonneg_of_mem : 0 ≤ q := by
  by_cases n : α * ι j = 0
  · exact (scalar_eq_zero_of_zero_map (c.s j) n k).ge
  · exact_mod_cast (affine_embedding_scale_pos (affine_lie_embedding_of_ne_zero c h l k n) (c.s j).1).le
theorem tendsto_of_flat_valuation_transfer (cn : smooth_continuity_condition_2) (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) (bs : D'.y₀ = exists_positive_trace_ratio α *ᵥ D.y₀ + z) {γ : matrix_transformation_group D'.n} {δ : matrix_transformation_group (E j).n} {a b n : ℕ} (norm_bound_operator_action : (b : ℝ) * q = a)
    (exi_145 : D'.n ≤ n) (g : γ ∈ D'.norm_kronecker_eq_mul 3) (d : δ ∈ (E j).norm_kronecker_eq_mul 3) (e : inv_height_bound_iff_mul_mem γ * (α * ι j) = α * ι j * inv_height_bound_iff_mul_mem δ)
    (f : ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → inv_height_bound_iff_mul_mem γ *ᵥ t = t) (hy : y ∈ D.X) :
    exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ (exists_positive_trace_ratio α *ᵥ y + z) = exists_positive_trace_ratio α *ᵥ (exists_positive_trace_ratio (ι j) *ᵥ arithmeticAction_1 δ (exists_positive_trace_ratio (π j) *ᵥ y) + (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y)) + z ∧
      ad_intertwine_mul_vec D' (exists_congruent_lift_of_small_coordinates ℝ γ) (exists_positive_trace_ratio α *ᵥ y + z) ^ (b * n.factorial) = ad_intertwine_mul_vec (E j) (exists_congruent_lift_of_small_coordinates ℝ δ) (exists_positive_trace_ratio (π j) *ᵥ y) ^ (a * n.factorial) := by
  have e' := trace_ratio_intertwines_action (D := E j) (D' := D') e
  refine ⟨by rw [exists_bounded_homogeneous_matrix, valuation_le_of_power_ratio_mem π ι j]; exact mul_vec_affine_eq ⟨e', eq_of_small_weighted_congruence f _ (eq_zero_of_forall_lie_eq_zero c h j y)⟩ _, ?_⟩
  by_cases n0 : α * ι j = 0
  · rw [n0] at f
    rw [scalar_eq_zero_of_zero_map (c.s j) n0 k, Rat.cast_zero, mul_zero] at norm_bound_operator_action
    rw [show exists_congruent_lift_of_small_coordinates ℝ γ = 1 from homogeneous_relation_matrix fun v => (eq_of_small_weighted_congruence f v (by
      rw [show exists_positive_trace_ratio (0 : Matrix (Fin D'.n) (Fin (E j).n) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, Matrix.mul_zero])).trans
        (one_mulVec v).symm, intertwine_one cn (h.mem y hy), Nat.cast_eq_zero.1 norm_bound_operator_action.symm, one_pow, zero_mul, pow_zero]
  have b' : D'.y₀ = exists_positive_trace_ratio (α * ι j) *ᵥ (E j).y₀ + valuation_bound_weighted_family π ι α z j D.y₀ := by rw [bs, valuation_le_of_power_ratio_mem π ι j, c.b j]
  have hx := rational_matrix_bound_base (c.h j) hy
  have mixed_anticommutator_eq_scaled_delta := (c.e721402 hy j).mem _ exists_bounded_polynomial_coefficients
  obtain ⟨u, v, w⟩ := weighted_monomial_mem (D.co D.y₀ (exists_positive_trace_ratio (ι j) *ᵥ (E j).y₀ + (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y)))
  have o := co_mul_vec_eq_map_of_real_mul_vec (c.h j) exists_bounded_polynomial_coefficients mixed_anticommutator_eq_scaled_delta
  rw [block_projection_1 c, ← c.b j, co_self, w, mulVec_add, mulVec_smul, ← complexify_mul_vec_1, ← complexify_mul_vec_1] at o
  rw [valuation_le_of_power_ratio_mem π ι j, exists_embedding_transcendental_image cn (eq_zero_of_forall_lie_eq_zero c h j _) (eq_zero_of_forall_lie_eq_zero c h j y) b' (affine_combination_mem_target c h hy _ exists_bounded_polynomial_coefficients) (affine_combination_mem_target c h exists_bounded_polynomial_coefficients _ hx) (affine_combination_mem_target c h hy _ hx)
    (u := exists_positive_trace_ratio α *ᵥ u) (v := exists_positive_trace_ratio α *ᵥ v) (by rw [bs, ← exists_bounded_homogeneous_matrix, h.co exists_bounded_polynomial_coefficients mixed_anticommutator_eq_scaled_delta, w, mulVec_add, mulVec_smul, complexify_mul_vec_1, complexify_mul_vec_1])
    (box_divisibility_of_separation c h (funext fun i => by simpa [block_mem_lie_algebra_iff] using congrArg re (congrFun o.symm i)))
    (box_divisibility_of_separation c h (funext fun i => by simpa [block_mem_lie_algebra_iff] using congrArg im (congrFun o.symm i))) (lift_satisfies_family_condition (la g)).1 (eq_of_small_weighted_congruence f)]
  exact exists_galois_equivariant_injection (affine_lie_embedding_of_ne_zero c h l k n0) cn b' norm_bound_operator_action g (exists_prime_le_of_derivative_det_not_mem split_frame_polynomial_bound (c.s j) (weighted_witness_expansion (c.s j) (exists_simple_lie_retract c l j) n0) (exists_simple_lie_retract c l j) g e fun y t => matrix_action_mem_of_maps_le (la d) t)
    ⟨e', eq_of_small_weighted_congruence f _ (eq_zero_of_forall_lie_eq_zero c h j _)⟩ exi_145 hx
omit l k in
theorem all (cn : smooth_continuity_condition_2) {K : Subgroup (matrix_transformation_group D'.n)} (bounded_relation_complexity_of_section_coordinate : ∀ β ∈ K, differential_height_family_condition D' (exists_congruent_lift_of_small_coordinates ℝ β)) {b : ℕ} {a : Fin m → ℕ} {γ : Fin m → matrix_transformation_group D'.n}
    {δ : ∀ j, matrix_transformation_group (E j).n} (g : ∀ j, γ j ∈ K) (d : ∀ j, δ j ∈ (E j).norm_kronecker_eq_mul 3) (o : ∀ j, ∀ y ∈ D.X, exists_congruent_lift_of_small_coordinates ℝ (γ j) *ᵥ (exists_positive_trace_ratio α *ᵥ y + z) =
      exists_positive_trace_ratio α *ᵥ (exists_positive_trace_ratio (ι j) *ᵥ arithmeticAction_1 (δ j) (exists_positive_trace_ratio (π j) *ᵥ y) + (y - exists_positive_trace_ratio (ι j) *ᵥ exists_positive_trace_ratio (π j) *ᵥ y)) + z ∧
      ad_intertwine_mul_vec D' (exists_congruent_lift_of_small_coordinates ℝ (γ j)) (exists_positive_trace_ratio α *ᵥ y + z) ^ b = ad_intertwine_mul_vec (E j) (exists_congruent_lift_of_small_coordinates ℝ (δ j)) (exists_positive_trace_ratio (π j) *ᵥ y) ^ a j) (hy : y ∈ D.X) (s : Finset (Fin m)) :
    ∃ β ∈ K, ∃ x ∈ D.X, (∀ j, exists_positive_trace_ratio (π j) *ᵥ x = if j ∈ s then arithmeticAction_1 (δ j) (exists_positive_trace_ratio (π j) *ᵥ y) else exists_positive_trace_ratio (π j) *ᵥ y) ∧
      exists_congruent_lift_of_small_coordinates ℝ β *ᵥ (exists_positive_trace_ratio α *ᵥ y + z) = exists_positive_trace_ratio α *ᵥ x + z ∧
      ad_intertwine_mul_vec D' (exists_congruent_lift_of_small_coordinates ℝ β) (exists_positive_trace_ratio α *ᵥ y + z) ^ b = ∏ j ∈ s, ad_intertwine_mul_vec (E j) (exists_congruent_lift_of_small_coordinates ℝ (δ j)) (exists_positive_trace_ratio (π j) *ᵥ y) ^ a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, y, hy, by simp, by rw [matrix_lift_one, one_mulVec], by rw [matrix_lift_one, intertwine_one cn (h.mem y hy), one_pow]; rfl⟩
  | insert j s n ih =>
    obtain ⟨β, evr_100, x, hx, p, r, t⟩ := ih
    have pj := (p j).trans (if_neg n)
    refine ⟨γ j * β, mul_mem (g j) evr_100, _, (c.e721402 hx j).mem _ (matrix_action_mem_of_maps_le (la (d j)) (rational_matrix_bound_base (c.h j) hx)), fun i => ?_,
      by rw [lift_mul_eq_lift_add, ← mulVec_mulVec, r, (o j x hx).1], ?_⟩
    · by_cases e : i = j
      · subst e; rw [block_projection_1 c, pj, if_pos (Finset.mem_insert_self _ _)]
      · rw [project_tail_blocks c e, p i]; simp [e]
    · rw [Finset.prod_insert n, ← t, ← pj, ← (o j x hx).2, ← r, ← mul_pow, ad_intertwine_mul_vec, lift_mul_eq_lift_add, of_real_matrix_mul_1, automorphy_factor_mul_map_of_real (bounded_relation_complexity_of_section_coordinate β evr_100) (h.mem y hy)]
      rfl
omit k in
theorem exists_quartic_duplication_matrix (cn : smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) {M b n T W : ℕ} (lie_word_functional_list : 3 ∣ M) {q : Fin m → ℚ} {a : Fin m → ℕ}
    (triple_iterate_le_of_ack_bound : ∀ j, (α * ι j)ᵀ * scaled_mul_mem_filtration D'.L ℚ * (α * ι j) = q j • scaled_mul_mem_filtration (E j).L ℚ) (norm_bound_operator_action : ∀ j, (b : ℝ) * q j = a j) (exi_145 : D'.n ≤ n)
    (image_mem_target : ∀ j, a j * n.factorial ≤ T) {Γ : Subgroup (matrix_transformation_group D.n)} (t : ∀ β ∈ Γ, real_matrix_condition D.L D.y₀ β ∧ ∀ j, ∃ δ ∈ (E j).norm_kronecker_eq_mul 3,
      pairing_condition_of_abs_det_le δ * π j = π j * pairing_condition_of_abs_det_le β ∧ ∃ γ ∈ D'.norm_kronecker_eq_mul M, inv_height_bound_iff_mul_mem γ * (α * ι j) = α * ι j * inv_height_bound_iff_mul_mem δ ∧ ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → inv_height_bound_iff_mul_mem γ *ᵥ t = t)
    {Ξ : Set (complex_coordinate_condition D.n ℝ)} (s : Ξ ⊆ D.X) (exists_valuation_comparison_family : ∀ j, ∃ g ∈ automorphic_forms (E j) ((E j).norm_kronecker_eq_mul 3) W, ∀ y ∈ Ξ, g (exists_positive_trace_ratio (π j) *ᵥ y) ≠ 0) :
    ∃ G, D.DifferentiablePointGerm G ∧ (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.OrthogonalTripotentDecomposition M (b * n.factorial * W * w) f →
      FilteredRationalSection D Γ 1 (T * W * w) fun y => G y ^ w * f (exists_positive_trace_ratio α *ᵥ y + z) := by
  choose g g1 g2 using exists_valuation_comparison_family
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_nonvanishing_intertwiner cn (h.mem _ exists_bounded_polynomial_coefficients)
  have G : ((fun y => u (exists_positive_trace_ratio α *ᵥ y + z)) ^ (b * n.factorial * W) * ∏ j, (fun y => g j (exists_positive_trace_ratio (π j) *ᵥ y)) ^ (T - a j * n.factorial)) ∈
      analytic_on_complex_ball.P.intertwining_condition D := mul_mem (pow_mem (h.affine_pullback_mem exists_bounded_integer_kernel_generators u1) _) (prod_mem fun j _ => pow_mem (affine_pullback_mem_of_matrix (c.h j) (c.b j) (g1 j).1) _)
  refine ⟨_, G.1, fun y m => ?_, fun w f p => ope_100.2 ⟨mul_mem (s := analytic_on_complex_ball.P.intertwining_condition D) (pow_mem G w) (h.affine_pullback_mem exists_bounded_integer_kernel_generators p.1), fun β i y hy => ?_⟩⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    exact mul_ne_zero (pow_ne_zero _ (mem_subfield_of_algebraic_sequence _ (h.mem y (s m))).1) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (g2 j y m))
  choose δ d r γ ist_101 ite_101 ite_102 using (t β i).2
  obtain ⟨β', evr_100, x, hx, e1, e2, spe_100⟩ := all c h.analytic_matrix_reduction cn (K := D'.norm_kronecker_eq_mul M) (fun β i => lift_satisfies_family_condition (la (mem_level_of_point _ i))) ist_101 d (fun j y hy =>
    tendsto_of_flat_valuation_transfer c h.analytic_matrix_reduction l (triple_iterate_le_of_ack_bound j) cn split_frame_polynomial_bound rfl (norm_bound_operator_action j) exi_145 (mem_level_of_point _ (generated_le_of_subset lie_word_functional_list (ist_101 j))) (d j) (ite_101 j) (ite_102 j) hy) hy Finset.univ
  simp only [Finset.mem_univ, if_true] at e1
  obtain rfl : x = arithmeticAction_1 β y := (c.p x hx).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [e1 j]).trans (c.arithmetic_action_mem_and_mul (t β i).1 r hy).symm)
  replace e2 : exists_congruent_lift_of_small_coordinates ℝ β' *ᵥ (exists_positive_trace_ratio α *ᵥ y + z) = exists_positive_trace_ratio α *ᵥ arithmeticAction_1 β y + z := e2
  have f1 : f (exists_congruent_lift_of_small_coordinates ℝ β' *ᵥ (exists_positive_trace_ratio α *ᵥ y + z)) = D'.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D' β') _ ^ _ * _ := p.2 β' evr_100 _ (h.mem y hy)
  have f2 := congrArg (· ^ (b * n.factorial)) ((mem_subfield_of_algebraic_sequence _ (h.mem y hy)).2 _ (lift_satisfies_family_condition (la evr_100)))
  simp only [mul_pow] at f2
  replace f2 := f2.trans (congrArg (· * _) spe_100)
  have map_ring_bifiltration_exp_mul_exp := fun j => (g1 j).2 _ (d j) _ (rational_matrix_bound_base (c.h j) hy)
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, e1, map_ring_bifiltration_exp_mul_exp, c.automorphy_factor_projection r hy, ← e2, f1]
  simp only [local_parameter_eq_complexification, ad_intertwine_mul_vec] at f2 ⊢
  generalize D'.automorphy_factor_pow_ne_zero_and_continuous _ (exists_positive_trace_ratio α *ᵥ y + z) = J at f2 ⊢
  have lie_bracket_matrix_intertwine : ∀ v : Fin m → ℂ, (∏ j, v j ^ (a j * n.factorial)) ^ W * ∏ j, (v j ^ W) ^ (T - a j * n.factorial) = (∏ j, v j) ^ (T * W) :=
    fun v => by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [pow_right_comm, ← pow_add, Nat.add_sub_cancel' (image_mem_target j), ← pow_mul, mul_comm]
  rw [pow_mul J _ w, pow_mul _ (T * W) w, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← lie_bracket_matrix_intertwine]
  simp only [mul_pow _ (g _ _), Finset.prod_mul_distrib]
  rw [mul_right_comm (u _ ^ _), pow_mul (u _) _ W, pow_mul J _ W, ← mul_pow, f2]
  congr 2
  ring
end PolynomialMethods.AdjointGeneratingTriple.ValuedLinearMap
