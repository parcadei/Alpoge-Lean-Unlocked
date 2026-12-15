import P.SumPullbackEqOfBilinearFormEq_M34433
import P.FieldRangeLeOfRatiosGenerate_M21187
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (BoundedCentralizerWitness)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2 local_parameter)
open analytic_on_complex_ball.P (exists_computable_bound E exists_bounded_polynomial_coefficients)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open Z.PolynomialDifferentials_2 (product_automorphism_of_real_1 real_pair_transform_of_mul_vec finite_family_condition_mul exists_matrix_transport lift_satisfies_family_condition map_of_real_mul_eq_one)
open scoped ComplexOrder

theorem small {β : ℂ} (i : IsIntegral ℤ β) (h : ∀ σ : ℂ ≃+* ℂ, ‖σ β‖ < 1) : β = 0 := by
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have r : ∀ b, b ∈ ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots ↔ Polynomial.aeval b (minpoly ℤ β) = 0 := fun b => by
    rw [Polynomial.mem_roots m.ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ((r β).2 (minpoly.aeval ℤ β))
  have k := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic m)
  have l : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) t (fun a b p q => (norm_mul a b).trans_le (mul_le_one₀ p (norm_nonneg _) q))
    norm_one.le fun b hb => by
      obtain ⟨s, rfl⟩ := finite_scale_index.H.ValuedFieldIntegration.exists_automorphism_of_minpoly_root_1 i ((r b).1 (e ▸ Multiset.mem_cons_of_mem hb))
      simpa using (h s.symm).le
  rw [e, Multiset.prod_cons, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Polynomial.coeff_map, eq_intCast,
    norm_intCast] at k
  have z : (minpoly ℤ β).coeff 0 = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast k.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (h (.refl ℂ))))
  obtain ⟨s, e⟩ := finite_scale_index.H.ValuedFieldIntegration.exists_automorphism_of_minpoly_root_1 i (b := 0) (by rw [← Polynomial.coeff_zero_eq_aeval_zero', z, map_zero])
  rw [← e, map_zero]
theorem projection_mul_inverse_mul_projection {n : ℕ} {P A A' : transform_compatible n ℂ} (p : P * P = P) (a : P * A * P = A * P) (d : (exists_computable_bound P A).det = 1) (e : A' * A = 1) :
    P * A' * P = A' * P := by
  have k : A' * P = P * (exists_computable_bound P A)⁻¹ := by
    have := congrArg (A' * P * ·) (mul_nonsing_inv (exists_computable_bound P A) (d ▸ isUnit_one))
    simp only [← mul_assoc, mul_one] at this
    rw [← this, mul_assoc A', exists_computable_bound, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, p, a, mul_one, sub_self, add_zero, ← mul_assoc, e, one_mul]
  rw [mul_assoc, k, ← mul_assoc, p]
theorem proj {n : ℕ} (V : Submodule ℂ (complex_coordinate_condition n ℂ)) : ∃ P : transform_compatible n ℂ, (∀ v, P *ᵥ v = v ↔ v ∈ V) ∧
    ∀ T : transform_compatible n ℂ, (∀ v ∈ V, T *ᵥ v ∈ V) → P * T * P = T * P := by
  obtain ⟨r, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have a : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v ∈ V := fun v => by rw [LinearMap.toMatrix'_mulVec]; exact (r v).2
  have b : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v = v := fun v m => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)
  exact ⟨_, fun v => ⟨fun k => k ▸ a v, b v⟩, fun T t => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b _ (t _ (a v))])⟩

variable {H D : IsHypersurfacePresentation} {z : complex_coordinate_condition D.n ℝ} {q : ℝ} {x y : complex_coordinate_condition H.n ℝ} {a b : ℕ} {c : transform_compatible D.n ℝ} {g' : transform_compatible H.n ℝ} {γ : matrix_transformation_group D.n}
theorem identity_affine_lie_embedding (r : differential_height_family_condition D c) : AffineLieEmbedding D D c 0 1 := ⟨fun x => (r.1.2 x).symm, by rw [ad_zero_2, zero_mul], fun y m => by simpa using r.2 y m,
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det c).2 r.1.1), by rw [one_smul, (lie_isomorphism_of_finite_family r).scaled_mul_mem_filtration]⟩
theorem exists_adjoin_coeffs_of_valuation_cover (r : differential_height_family_condition D c) (f : c *ᵥ D.y₀ = D.y₀) {μ : ℂ} {v : complex_coordinate_condition D.n ℂ} (v0 : v ≠ 0) (e : c.map ofReal *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have p := (constant_coeff_pos_of_quadratic (show (D.exists_exponential_summability D.y₀).PosDef from D.mem.2)).dotProduct_mulVec_pos v0
  have k : cᵀ * D.exists_exponential_summability D.y₀ * c = D.exists_exponential_summability D.y₀ := by
    have := analytic_on_complex_ball.P.form_matrix_transform r.1 D.y₀
    rw [f] at this
    rw [this, ← mul_assoc, ← transpose_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ r.1.1, nonsing_inv_mul _ r.1.1, transpose_one,
      one_mul, ← this]
  have t : star (μ • v) ⬝ᵥ (D.exists_exponential_summability D.y₀).map ofReal *ᵥ μ • v = star v ⬝ᵥ (D.exists_exponential_summability D.y₀).map ofReal *ᵥ v := by
    rw [← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show (c.map ofReal)ᴴ = cᵀ.map ofReal from
      Matrix.ext fun _ _ => conj_ofReal _, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, k]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ p.ne'] at t
  have := congrArg norm t
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg μ]
theorem prime_power_modulus_comparison (m : γ ∈ D.norm_kronecker_eq_mul 3) : ∃ B : transform_compatible D.n ℤ, γ.1 = 1 + (3 : ℤ) • B := by
  choose B e using (((canonical_heights D 3).1 γ).1 m).2
  exact ⟨of B, eq_add_of_sub_eq' (Matrix.ext fun i j => (e i j).trans (by simp))⟩
theorem exists_affine_pullback_unit_bound {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : AffineLieEmbedding H D φ z q) (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) : ∃ u ∈ H.affine_pullback_mem, (fun y => (u y)⁻¹) ∈ H.affine_pullback_mem ∧
    ∀ x ∈ H.X, u x ≠ 0 ∧ ‖u x‖ ^ 2 * sum_100 (analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)) (φ *ᵥ x + z) = sum_100 D (φ *ᵥ x + z) ∧ ∀ g y, ProductFieldAutomorphism D g →
      real_pair_transform_condition D g (φ *ᵥ x + z) (φ *ᵥ y + z) → u y * D.automorphy_factor_pow_ne_zero_and_continuous g (φ *ᵥ x + z) = (analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)).automorphy_factor_pow_ne_zero_and_continuous g (φ *ᵥ x + z) * u x := by
  obtain ⟨G, G', r, r', e, f⟩ := exists_matrix_transport (h.mem _ exists_bounded_polynomial_coefficients)
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ (φ *ᵥ H.y₀ + z) := by rw [← f, i.symm.matrix_evaluations_eq_on_domain]
  have j : ∀ M x, (analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)).automorphy_factor_pow_ne_zero_and_continuous M x = D.automorphy_factor_pow_ne_zero_and_continuous (i.exists_alg_equiv_of_fixed_values M) (G' *ᵥ x) := fun M x =>
    (i.automorphy_factor_pow_ne_zero_and_continuous (m := analytic_on_complex_ball.P.field_range_le_of_ratios_generate (h.mem _ exists_bounded_polynomial_coefficients)) (m' := D.mem) f' M x).symm
  have j' : ∀ x, exists_bounded_integer_kernel_generators D (G' *ᵥ x) = i.exists_alg_equiv_of_fixed_values (exists_bounded_integer_kernel_generators (analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)) x) := i.exists_bounded_integer_kernel_generators (m := analytic_on_complex_ball.P.field_range_le_of_ratios_generate (h.mem _ exists_bounded_polynomial_coefficients)) (m' := D.mem) f'
  have o : ∀ x ∈ D.X, ∀ M, (analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)).automorphy_factor_pow_ne_zero_and_continuous M x * ad_intertwine_mul_vec D G' x = D.automorphy_factor_pow_ne_zero_and_continuous (G'.map ofReal * M) x := fun x m M => by
    rw [j, ← automorphy_factor_mul_map_of_real r' m, i.lie_target_unique, mul_assoc, map_of_real_mul_eq_one e, mul_one]
  have def_101 : ∀ x ∈ D.X, (analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)).automorphy_factor_pow_ne_zero_and_continuous (G.map ofReal) x * ad_intertwine_mul_vec D G' x = 1 := fun x m => by
    rw [o x m, i.aeval_tower_eq_eval_map, analytic_on_complex_ball.P.automorphy_factor_one cn m]
  refine ⟨fun y => ad_intertwine_mul_vec D G' (φ *ᵥ y + z), h.affine_pullback_mem k (analytic_on_complex_ball.P.automorphy_factor_mem cn (G'.map ofReal)), analytic_on_complex_ball.P.mem_of_eq_on_domain
    (h.norm_leading_coeff_mul_le.affine_pullback_mem k (analytic_on_complex_ball.P.automorphy_factor_mem (D := analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)) cn (G.map ofReal)))
    fun y m => inv_eq_of_mul_eq_one_left (def_101 _ (h.mem y m)), fun x m => ⟨right_ne_zero_of_mul_eq_one (def_101 _ (h.mem x m)), ?_,
      fun g y p t => ?_⟩⟩
  · rw [← parabolic_automorphism_fixed_vector r' (h.mem x m), analytic_on_complex_ball.sum_100, analytic_on_complex_ball.sum_100, j, j']
  · rw [o _ (h.mem x m), ((cn D).1 _ p _ (h.mem x m) _ t).2.1]
    rfl
theorem exists_galois_equivariant_injection {φ : Matrix (Fin D.n) (Fin H.n) ℚ} (h : AffineLieEmbedding H D (exists_positive_trace_ratio φ) z q) (cn : smooth_continuity_condition_2) (bs : D.y₀ = exists_positive_trace_ratio φ *ᵥ H.y₀ + z) (norm_bound_operator_action : b * q = a)
    (m : γ ∈ D.norm_kronecker_eq_mul 3) (m' : g' ∈ BoundedCentralizerWitness H) (i : exists_congruent_lift_of_small_coordinates ℝ γ * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * g' ∧ exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ z = z) {n : ℕ} (l : D.n ≤ n) (hy : y ∈ H.X) :
    ad_intertwine_mul_vec D (exists_congruent_lift_of_small_coordinates ℝ γ) (exists_positive_trace_ratio φ *ᵥ y + z) ^ (b * n.factorial) = ad_intertwine_mul_vec H g' y ^ (a * n.factorial) := by
  classical
  obtain ⟨g, L⟩ := h.lift cn bs norm_bound_operator_action m'
  obtain ⟨B, hB⟩ := prime_power_modulus_comparison m
  have u := L.bounded_relation_complexity_of_section_coordinate.1.1.1
  have r := finite_family_condition_mul (lift_satisfies_family_condition (((canonical_heights D 3).1 γ).1 m).1) (analytic_on_complex_ball.P.finite_family_inv L.bounded_relation_complexity_of_section_coordinate.1)
  have c1 : exists_congruent_lift_of_small_coordinates ℝ γ * g⁻¹ * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * (1 : transform_compatible H.n ℝ) ∧ (exists_congruent_lift_of_small_coordinates ℝ γ * g⁻¹) *ᵥ z = z := ⟨mul_nonsing_inv g' L.bounded_relation_complexity_of_section_coordinate.2.1.1 ▸
    intertwine_mul i.1 (inverse_intertwines_1 L.differential_subsystem_condition.1 u L.bounded_relation_complexity_of_section_coordinate.2.1.1), by rw [← L.differential_subsystem_condition.2, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ u, i.2, L.differential_subsystem_condition.2]⟩
  have c0 := nonsing_inv_mul_cancel_right g (exists_congruent_lift_of_small_coordinates ℝ γ) u
  have curve_point_bound_of_auxiliary_bounds := of_real_matrix_mul_1 (exists_congruent_lift_of_small_coordinates ℝ γ) g⁻¹
  generalize exists_congruent_lift_of_small_coordinates ℝ γ * g⁻¹ = c at r c1 c0 curve_point_bound_of_auxiliary_bounds
  have c2 : c *ᵥ D.y₀ = D.y₀ := by rw [bs, mul_vec_affine_eq c1, one_mulVec]
  have curve_point_vanishing_of_fiber_hypotheses : ∀ Z, c.map ofReal *ᵥ (exists_positive_trace_ratio φ).map ofReal *ᵥ Z = (exists_positive_trace_ratio φ).map ofReal *ᵥ Z := fun Z => by
    rw [mulVec_mulVec, ← of_real_matrix_mul_1, c1.1, Matrix.mul_one]
  have integer_ring_criterion_of_saturation := (congrArg (Matrix.map · ofReal) c0).symm.trans (of_real_matrix_mul_1 c g)
  generalize hG : (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal = G at integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds
  have lift_compatibility_of_intertwining : G = 1 + (3 : ℂ) • B.map (Int.castRingHom ℂ) := hG ▸ Matrix.ext fun i j => by simp [exists_congruent_lift_of_small_coordinates, hB, one_apply, apply_ite, -zsmul_eq_mul]
  have d1 : ∀ P, matrix_transform_compatible D ((exists_positive_trace_ratio φ).map ofReal) P → P * G * P = G * P → ‖(exists_computable_bound P G).det‖ = 1 := fun P p s => by
    have t := projection_mul_inverse_mul_projection p.1 (L.st P p).1 (L.st P p).2 (map_of_real_mul_eq_one (nonsing_inv_mul g u))
    rw [integer_ring_criterion_of_saturation, det_restriction_mul p.1 (L.st P p).1, (L.st P p).2, mul_one, ← mem_sphere_zero_iff_norm]
    exact det_restriction_mem_of_eigenvalues (Submonoid.unitSphere ℂ) p.1 (by rw [curve_point_bound_of_auxiliary_bounds, mul_assoc, mul_assoc, ← t]; simp only [← mul_assoc, s])
      fun μ v v0 e => mem_sphere_zero_iff_norm.2 (exists_adjoin_coeffs_of_valuation_cover r c2 v0 e)
  have d2 : ∀ P, matrix_transform_compatible D ((exists_positive_trace_ratio φ).map ofReal) P → P * G * P = G * P → (exists_computable_bound P G).det = 1 := fun P p s => by
    obtain ⟨β, i, e⟩ := det_restriction_mem_of_eigenvalues
      { carrier := {μ | ∃ β, IsIntegral ℤ β ∧ μ = 1 + 3 * β}
        one_mem' := ⟨0, isIntegral_zero, by ring⟩
        mul_mem' := fun ⟨β, i, e⟩ ⟨β', i', e'⟩ => ⟨_, (i.add i').add ((i.mul i').nsmul 3), by rw [e, e']; ring⟩ } p.1 s
      fun μ v v0 e => ⟨(μ - 1) / 3, ⟨_, B.charpoly_monic, by
        have := coordinate_derivative_of_simple_root.2 ⟨v, v0, show B.map (Int.castRingHom ℂ) *ᵥ v = ((μ - 1) / 3) • v by
          rw [lift_compatibility_of_intertwining, add_mulVec, one_mulVec, smul_mulVec] at e
          linear_combination (norm := module) (3⁻¹ : ℂ) • e⟩
        rw [charpoly_map] at this
        exact (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots this)⟩, by ring⟩
    rw [e, small i fun σ => ?_, mul_zero, add_zero]
    have s1 : σ.mapMatrix G = G := hG ▸ Matrix.ext fun i j => by simp [exists_congruent_lift_of_small_coordinates]
    have := d1 (σ.mapMatrix P) ⟨by rw [← map_mul, p.1], fun Z => by
      have t : σ.mapMatrix (ad D.L ℂ ((exists_positive_trace_ratio φ).map ofReal *ᵥ (σ.symm ∘ Z))) = ad D.L ℂ ((exists_positive_trace_ratio φ).map ofReal *ᵥ Z) :=
        Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mulVec, dotProduct, exists_positive_trace_ratio]
      rw [← t, ← map_mul, ← map_mul, p.2, map_mul]⟩ (by rw [← s1, ← map_mul, ← map_mul, s, map_mul])
    rw [← s1, exists_computable_bound, ← map_one σ.mapMatrix, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← RingEquiv.map_det, ← exists_computable_bound, e, map_add, map_one,
      map_mul, map_ofNat] at this
    have t := norm_sub_le (1 + 3 * σ β) 1
    rw [this, add_sub_cancel_left, norm_mul, norm_one, Complex.norm_ofNat] at t
    linarith
  have d3 : (exists_computable_bound (D.exi_101 D.y₀) (c.map ofReal)).det ^ n.factorial = 1 :=
    det_restriction_mem_of_eigenvalues (MonoidHom.mker (powMonoidHom n.factorial)) (analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients) (by
      have := (identity_affine_lie_embedding r).exi_101 D.y₀
      rw [add_zero, c2] at this
      rw [this, mul_assoc, analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients]) fun μ v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj (LinearMap.eqLocus (c.map ofReal).mulVecLin (μ • LinearMap.id))
      replace p2 : ∀ T, T * c.map ofReal = c.map ofReal * T → P * T * P = T * P := fun T t => p2 T fun w (k : _ = μ • w) =>
        show c.map ofReal *ᵥ T *ᵥ w = μ • T *ᵥ w by rw [← intertwine_mul_vec t, ← mulVec_smul, ← k]; rfl
      have p : matrix_transform_compatible D ((exists_positive_trace_ratio φ).map ofReal) P := ⟨by simpa using p2 1, fun Z => p2 _ (by rw [← ((identity_affine_lie_embedding r).adjoint_embedding_intertwines _).1, curve_point_vanishing_of_fiber_hypotheses])⟩
      have s := p2 _ rfl
      have t := d2 P p (by rw [integer_ring_criterion_of_saturation, mul_assoc, mul_assoc, ← (L.st P p).1]; simp only [← mul_assoc, s])
      rw [integer_ring_criterion_of_saturation, det_restriction_mul p.1 (L.st P p).1, (L.st P p).2, mul_one, det_eq_prod_roots_charpoly, Multiset.prod_eq_pow_single μ
        fun ν d k => (root_eq_one_or_common_eigenvector p.1 s k).resolve_right fun ⟨w, wei_121, tez_100, twm_100⟩ => d (smul_left_injective ℂ wei_121 (twm_100.symm.trans ((p1 w).1 tez_100)))] at t
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Multiset.count_pos.2 (coordinate_derivative_of_simple_root.2 ⟨v, v0, show exists_computable_bound P (c.map ofReal) *ᵥ v = μ • v by
        rw [exists_computable_bound, s, add_mulVec, sub_mulVec, ← mulVec_mulVec, (p1 v).2 e, one_mulVec, sub_self, add_zero, e]⟩))
        ((Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans (by simpa using l)))
      exact show μ ^ _ = 1 by rw [hk, pow_mul, t, one_pow]
  have mixed_anticommutator_eq_scaled_delta := L.bounded_relation_complexity_of_section_coordinate.2.2 y hy
  rw [ad_intertwine_mul_vec, hG, integer_ring_criterion_of_saturation, automorphy_factor_mul_map_of_real L.bounded_relation_complexity_of_section_coordinate.1 (h.mem y hy), mul_pow, pow_mul (ad_intertwine_mul_vec _ _ _), L.j y hy, ← pow_mul, mul_vec_affine_eq L.differential_subsystem_condition, analytic_on_complex_ball.P.automorphy_factor_eq_det,
    analytic_on_complex_ball.P.compression_eq_of_sandwich_eq (N := c.map ofReal) (by
      have := (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 (h.mem _ mixed_anticommutator_eq_scaled_delta)).2.2
      rw [E, congrArg D.co bs, h.co exists_bounded_polynomial_coefficients mixed_anticommutator_eq_scaled_delta] at this ⊢
      rw [← (identity_affine_lie_embedding r).e2, curve_point_vanishing_of_fiber_hypotheses, ← mul_assoc, this]), pow_mul', d3, one_pow, one_mul]
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
