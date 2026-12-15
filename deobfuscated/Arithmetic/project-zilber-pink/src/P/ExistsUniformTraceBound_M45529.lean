import P.ExistsIntegralAdjointSeparator_M62955

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1
open Matrix Complex Filter Topology Sym_100.B finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5 finite_scale_index.holds_after_finite_extension.AnalyticMap_3

section
variable {N : ℕ}
def eval_sum_elim_eq_algebra_map_mul (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of (Fin.cons (Fin.cons a r) fun p => Fin.cons 0 (M p))
lemma coordinate_delta_identity (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : (eval_sum_elim_eq_algebra_map_mul a r M).det = a * M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => by
    rw [show eval_sum_elim_eq_algebra_map_mul a r M p.succ 0 = 0 from rfl, mul_zero, zero_mul], add_zero]
  exact congrArg (· * M.det) (one_mul a)
def exists_auxiliary_polynomial_degree_bound (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (x i) fun p => l i (Pi.single p 1)
lemma row_mul_block_matrix (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) (a : ℂ) (r : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    exists_auxiliary_polynomial_degree_bound x l * eval_sum_elim_eq_algebra_map_mul a r M = of fun i => Fin.cons (x i * a) fun q => x i * r q + l i (M *ᵥ Pi.single q 1) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ((congrArg _ (Finset.sum_eq_zero fun p _ => mul_zero _)).trans (add_zero _))
    (fun q => congrArg (x i * r q + ·) ?_) j
  rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mulVec_single_one]
  exact mul_comm _ _
lemma wronskian_mul_common_factor {x x' : Fin (N + 1) → ℂ} {l l' : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {s : ℂ} {μ : (Fin N → ℂ) → ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (a : ∀ i, x' i = s * x i) (b : ∀ i w, l' i (M *ᵥ w) = s * l i w + x i * μ w) :
    (exists_auxiliary_polynomial_degree_bound x' l').det * M.det = s ^ (N + 1) * (exists_auxiliary_polynomial_degree_bound x l).det := by
  have : exists_auxiliary_polynomial_degree_bound x' l' * eval_sum_elim_eq_algebra_map_mul 1 0 M = exists_auxiliary_polynomial_degree_bound x l * eval_sum_elim_eq_algebra_map_mul s (fun q => μ (Pi.single q 1)) (s • 1) := by
    rw [row_mul_block_matrix, row_mul_block_matrix]
    refine congrArg of (funext fun i => congrArg₂ _ (by rw [a, mul_one, mul_comm]) (funext fun q => ?_))
    rw [b, smul_mulVec, one_mulVec, map_smul, Pi.zero_apply, mul_zero, zero_add, add_comm, smul_eq_mul]
  have := congrArg det this
  rw [det_mul, det_mul, coordinate_delta_identity, coordinate_delta_identity, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [this]; ring
end

variable {D : IsHypersurfacePresentation}
variable (D) in
def killing_pairing_ne_zero : complex_coordinate_condition D.n ℂ →ₗ[ℂ] complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ := toBilin' (scaled_mul_mem_filtration D.L ℂ)
lemma pairing_matrix_transform (S T : transform_compatible D.n ℂ) (x y : complex_coordinate_condition D.n ℂ) : killing_pairing_ne_zero D (S *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Sᵀ * scaled_mul_mem_filtration D.L ℂ * T) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  exact toBilin'_apply' _ _ _
lemma killing_pairing_ad_skew (a x y : complex_coordinate_condition D.n ℂ) : killing_pairing_ne_zero D x (ad D.L ℂ a *ᵥ y) = -killing_pairing_ne_zero D (ad D.L ℂ a *ᵥ x) y := by
  have e := pairing_matrix_transform 1 (ad D.L ℂ a) x y
  have e' := pairing_matrix_transform (ad D.L ℂ a) 1 x y
  rw [one_mulVec] at e e'
  rw [e, e', transpose_one, one_mul, mul_one, eq_neg_of_add_eq_zero_left (ad_skew_adjoint_1 a), neg_mulVec, dotProduct_neg, neg_neg]
lemma pairing_projection_adjoint (y : complex_coordinate_condition D.n ℝ) (x x' : complex_coordinate_condition D.n ℂ) : killing_pairing_ne_zero D x (D.pm y *ᵥ x') = killing_pairing_ne_zero D (D.exi_101 y *ᵥ x) x' := by
  simp only [pm_mul_vec_apply, projection_mul_vec_formula, IsHypersurfacePresentation.complex_structure_intertwine, map_smul, map_sub, map_add, map_neg, killing_pairing_ad_skew, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul]
  ring
lemma complexify_matrix_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : block_mem_lie_algebra_iff (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ y) = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ block_mem_lie_algebra_iff y := funext fun i => by
  simp [block_mem_lie_algebra_iff, mulVec, dotProduct]
lemma mem_of_eq_on_domain {f f' : complex_coordinate_condition D.n ℝ → ℂ} (h : f ∈ D.affine_pullback_mem) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.affine_pullback_mem :=
  let ⟨⟨φ, a, b⟩, C, k, d⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ d y hy⟩

variable (c : HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property)
lemma complex_structure_basis_mul_vec (w : Fin c.N → ℂ) : D.complex_structure_intertwine D.y₀ *ᵥ c.B *ᵥ w = -I • c.B *ᵥ w := by
  rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact complex_structure_negative_projection D.mem _
include hc ce

lemma is_unit_of_specialized_block_matrix (x : complex_coordinate_condition D.n ℂ) : ∃ w, c.B *ᵥ w = D.pm D.y₀ *ᵥ x := by
  have e := complex_structure_negative_projection D.mem x
  generalize D.pm D.y₀ *ᵥ x = ξ at *
  obtain ⟨t, t0, h⟩ := ((show Tendsto (fun t : ℝ => t • real_coordinate_map _ ξ) (𝓝 0) (𝓝 0) from
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)).eventually (eventually_mem_scaled_chart D.mem (zero_mem_scaled_chart D.mem))).exists_gt
  have h := h (Submodule.smul_mem _ _ (exists_positive_component_lift e).1)
  have := (c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)).2.2.trans ((ce D _ base_point_mem_1).2.2 _ h).1
  rw [← map_smul, (exists_positive_component_lift (L := D.L) (J := D.y₀) (ξ := t • ξ) (by
    rw [mulVec_smul, show ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ ξ = _ from e, smul_comm])).2] at this
  exact ⟨t⁻¹ • _, by rw [mulVec_smul, this, inv_smul_smul₀ t0.ne']⟩

variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include h
lemma exi_114 {u : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine (c.pt v) *ᵥ u = I • u) (w : Fin c.N → ℂ) :
    killing_pairing_ne_zero D u (block_mem_lie_algebra_iff (fderiv ℝ c.pt v w)) = I * killing_pairing_ne_zero D u (c.B *ᵥ w) := by
  have k := congrArg (killing_pairing_ne_zero D u) (abs_val_form_le hc ce c.B (c.ana_103.1 v h).differentiableAt
    ((c.op.1.eventually_mem h).mono fun x hx => ⟨(c.bij.1 x hx).1, lower_right_block c hx⟩) rfl w)
  have r := (rel hc ce base_point_mem_1 (c.bij.1 v h).1).2
  rw [lower_right_block c h] at r
  have z : ad D.L ℂ _ *ᵥ u = 0 := wei_121 (E := (D.complex_structure_intertwine (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I
    (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain (c.bij.1 v h).1)) (shift r) e
  have e : ad D.L ℂ (block_mem_lie_algebra_iff (c.pt v)) *ᵥ u = I • u := e
  rw [ad_eq_structure_matrix, map_sub, sub_mulVec, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, e, sub_eq_zero] at z
  rw [ad_mul_vec_eq_neg_swap (c.B *ᵥ w)] at k
  simp only [map_add, map_sub, map_neg, map_smul, killing_pairing_ad_skew, ← z, e, LinearMap.smul_apply, smul_eq_mul] at k
  linear_combination (I / 2) * k + (killing_pairing_ne_zero D u (block_mem_lie_algebra_iff (fderiv ℝ c.pt v w)) - I * killing_pairing_ne_zero D u (c.B *ᵥ w)) * I_mul_I

lemma valuation_comparison_of_linear_forms {η : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine D.y₀ *ᵥ η = I • η) :
    D.complex_structure_intertwine (c.pt v) *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • D.e2 (c.B *ᵥ v) *ᵥ η := by
  have r := (rel hc ce base_point_mem_1 (c.bij.1 v h).1).2
  rw [lower_right_block c h] at r
  have s := shift (complex_structure_basis_mul_vec c v)
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ η = 0 :=
    analytic_tensor_entry (E := (D.complex_structure_intertwine D.y₀).mulVecLin) (W := (ad D.L ℂ (c.B *ᵥ v)).mulVecLin) local_polynomial (mem_of_coordinate_extension D.mem) s η
  have e : ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ η = I • η := e
  refine shifted_commutator_sandwich_eq_zero (E := (D.complex_structure_intertwine (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain (c.bij.1 v h).1))
    (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, ad_eq_structure_matrix (_ - _), map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.complex_structure_intertwine (c.pt v) *ᵥ _)) ?_
  simp only [← ad_eq_structure_matrix, IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module

theorem exists_section_derivative_matrix {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ γ) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction_1 γ (c.pt v))) v).toLinearMap).det = 1 := by
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 _ (matrix_action_mem_of_maps_le g (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (arithmeticAction_1 γ (c.pt v))) v
    (c.ana_103.1 _ m1).differentiableAt.hasFDerivAt
    ((c.integral_of_derivation_valuation_bounds γ g v h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin).hasFDerivAt.comp v
        (c.ana_103.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (matrix_action_mem_of_maps_le g (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction_1 γ (c.pt v))) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (arithmeticAction_1 γ (c.pt v))) (A *ᵥ w) = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have spe_100 : ∀ η w, D.complex_structure_intertwine D.y₀ *ᵥ η = I • η →
      killing_pairing_ne_zero D (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = killing_pairing_ne_zero D η (c.B *ᵥ w) := fun η w e => by
    have f := valuation_comparison_of_linear_forms c hc ce h e
    have p := exi_114 c hc ce m1 (u := exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [dot_product_singleton_words, IsHypersurfacePresentation.complex_structure_intertwine, arithmeticAction_1, complexify_matrix_action, mulVec_mulVec, ← mul_ad_eq_ad_mul g, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := wei_121 (E := (D.complex_structure_intertwine D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) local_polynomial
      (mem_of_coordinate_extension D.mem) (shift (complex_structure_basis_mul_vec c v)) (complex_structure_basis_mul_vec c w)
    have z' : ∀ x, killing_pairing_ne_zero D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killing_pairing_ad_skew, z, map_zero]
    rw [e2, complexify_matrix_action, pairing_matrix_transform, transpose_mul_form_mul_eq_1 g, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((exi_114 c hc ce h f w).symm.trans p)]
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := is_unit_of_specialized_block_matrix c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.exi_101 D.y₀ * exists_congruent_lift_of_small_coordinates ℂ γ * D.e2 (c.B *ᵥ v) * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀))ᵀ * scaled_mul_mem_filtration D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = scaled_mul_mem_filtration D.L ℂ := exists_endomorphism_of_transcendence_basis fun u x => by
    have b : ∀ s w, killing_pairing_ne_zero D (D.exi_101 D.y₀ *ᵥ s) (c.B *ᵥ w) = killing_pairing_ne_zero D s (c.B *ᵥ w) := fun s w => by
      rw [← pairing_projection_adjoint, negative_eigenvector_fixed_by_projection (complex_structure_basis_mul_vec c w)]
    have a := spe_100 _ (G *ᵥ x) (complex_structure_mul_projection D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← pairing_matrix_transform, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = killing_pairing_ne_zero D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, pairing_projection_adjoint, projection_eq_self_of_eigenvector (complex_structure_mul_projection D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, lower_right_block c h]
  exact mul_right_cancel₀ (killing_det_ne_zero D.mem) (this.trans (one_mul _).symm)

omit h c in
theorem matrix_condition_of_graded_generators (dyadic_quadratic_valuation_bound : uniform_valuative_condition) : analytic_regularity_3 := fun D c M k f hf => by
  obtain ⟨𝓗, h1, h2, -, h3⟩ := dyadic_quadratic_valuation_bound D c
  have m : ∀ i, (fun v => f i (c.pt v)) ∈ 𝓗 := fun i =>
    (h1 _).2 (mem_of_eq_on_domain (hf i).1 fun y hy => congrArg (f i) (c.bij.2 y hy).2.1)
  have ana_103 : ∀ i, AnalyticOnNhd ℂ (fun v => f i (c.pt v)) c.Ω := fun i => (h3 _).1 (hf i).1.1
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · let W : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) 𝓗 :=
      of fun i => Fin.cons ⟨_, m i⟩ fun p => ⟨_, h2 _ (m i) (Pi.single p 1)⟩
    refine mem_of_eq_on_domain ((h1 _).1 W.det.2) fun y hy => Eq.trans (congrArg det (Matrix.ext fun i j => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (c.cd y)).comp 𝓗.val.toRingHom) W).symm
    exact Fin.cases (congrArg (f i) (c.bij.2 y hy).2.1.symm) (fun _ => rfl) j
  have g := admissible_of_mem_level hγ
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have eval_tensor_polynomial : AnalyticAt ℂ (fun v => D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ γ) (c.pt v) ^ k) v := by
    have a : matrix_regular_at ℂ (fun v => ad D.L ℂ (c.B *ᵥ v)) v := .ad D.L (polynomial_expression_bound_map_of_monomials c.B.mulVecLin v)
    refine ((((((matrix_regular_at.const (D.exi_101 D.y₀ * exists_congruent_lift_of_small_coordinates ℂ γ)).mul (((matrix_regular_at.const 1).add a).add (a.sq_le_sum_norm_pow_sq.smul (2 : ℂ)⁻¹))).mul
      (.const (D.exi_101 D.y₀))).add (.const (1 - D.exi_101 D.y₀))).det.congr
        ((c.op.1.eventually_mem h).mono fun x hx => ?_)).pow k :)
    beta_reduce
    rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, lower_right_block c hx, IsHypersurfacePresentation.e2]
  have e := wronskian_mul_common_factor (x := fun i => f i (c.pt v)) (x' := fun i => f i (arithmeticAction_1 γ (c.pt v)))
    (l := fun i => fderiv ℂ (fun v => f i (c.pt v)) v)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd (arithmeticAction_1 γ (c.pt v))))
    (μ := fderiv ℂ (fun v => D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ γ) (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction_1 γ (c.pt v))) v).toLinearMap)
    (fun i => (hf i).2 γ hγ _ hy) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) (f := fun v => c.cd (arithmeticAction_1 γ (c.pt v))) v
        (ana_103 i _ (c.bij.2 _ (matrix_action_mem_of_maps_le g hy)).1).differentiableAt.hasFDerivAt
        (c.integral_of_derivation_valuation_bounds γ g v h).differentiableAt.hasFDerivAt).unique
          ((eval_tensor_polynomial.differentiableAt.hasFDerivAt.mul (ana_103 i v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            ((c.op.1.eventually_mem h).mono fun x hx => (congrArg (f i) (c.bij.2 _ (matrix_action_mem_of_maps_le g (c.bij.1 x hx).1)).2.1).trans
              ((hf i).2 γ hγ _ (c.bij.1 x hx).1))))
  have j := exists_section_derivative_matrix c hc ce h g
  beta_reduce
  rw [(c.bij.1 v h).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc]
  exact ((congrArg _ e.symm).trans ((mul_left_comm _ _ _).trans ((congrArg _ j).trans (mul_one _)))).symm

end finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1
