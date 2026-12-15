import P.RationalAdjointSpan_M57200
import P.LinearFactorPowDvdOfWeightGap_M69060

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5
open Matrix Complex Filter Topology Sym_100.B finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition is_admissible_matrix.holds_for_admissible_forms

section
variable {𝕜 E A : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedField A]
  [NormedAlgebra 𝕜 A] {x : E}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F G : E → Matrix κ κ A}
variable (𝕜) in
def matrix_regular_at (F : E → Matrix κ κ A) (x : E) : Prop := ∀ i j, AnalyticAt 𝕜 (fun w => F w i j) x
section
omit [DecidableEq κ]
lemma matrix_regular_at.mul (a : matrix_regular_at 𝕜 F x) (b : matrix_regular_at 𝕜 G x) : matrix_regular_at 𝕜 (fun w => F w * G w) x := fun i j =>
  Finset.analyticAt_fun_sum _ fun k _ => (a i k).mul (b k j)
lemma matrix_regular_at.aeval_preserves_congruence (a : matrix_regular_at 𝕜 F x) {v : E → κ → A} (b : AnalyticAt 𝕜 v x) : AnalyticAt 𝕜 (fun w => F w *ᵥ v w) x :=
  AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun k _ =>
    (a i k).mul ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k)
omit [Fintype κ]
lemma matrix_regular_at.const (M : Matrix κ κ A) : matrix_regular_at 𝕜 (fun _ : E => M) x := fun _ _ => analyticAt_const
lemma matrix_regular_at.add (a : matrix_regular_at 𝕜 F x) (b : matrix_regular_at 𝕜 G x) : matrix_regular_at 𝕜 (fun w => F w + G w) x := fun i j => (a i j).add (b i j)
lemma matrix_regular_at.fg_adjoin_and_is_transcendence_basis (a : matrix_regular_at 𝕜 F x) (b : matrix_regular_at 𝕜 G x) : matrix_regular_at 𝕜 (fun w => F w - G w) x := fun i j => (a i j).sub (b i j)
lemma matrix_regular_at.exi_106 (a : matrix_regular_at 𝕜 F x) : matrix_regular_at 𝕜 (fun w => -F w) x := fun i j => (a i j).neg
lemma matrix_regular_at.smul (a : matrix_regular_at 𝕜 F x) (s : A) : matrix_regular_at 𝕜 (fun w => s • F w) x := fun i j => analyticAt_const.mul (a i j)
end
lemma matrix_regular_at.sq_le_sum_norm_pow_sq (a : matrix_regular_at 𝕜 F x) : matrix_regular_at 𝕜 (fun w => F w ^ 2) x := by simp only [pow_two]; exact a.mul a
lemma matrix_regular_at.det (a : matrix_regular_at 𝕜 F x) : AnalyticAt 𝕜 (fun w => (F w).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
lemma matrix_regular_at.exi_104 (a : matrix_regular_at 𝕜 F x) (d : (F x).det ≠ 0) : matrix_regular_at 𝕜 (fun w => (F w)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  refine (a.det.inv d).mul (matrix_regular_at.det (F := fun w => (F w).updateRow j (Pi.single i 1)) fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [updateRow_self]; exact analyticAt_const
  · simp only [updateRow_ne e]; exact a p q
lemma matrix_regular_at.ad {n : ℕ} (L : IntegralLieBracket n) {v : E → Fin n → A} (b : AnalyticAt 𝕜 v x) : matrix_regular_at 𝕜 (fun w => ad L A (v w)) x := fun i j => by
  simp only [finite_scale_index.ad, Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k).mul analyticAt_const
end

lemma polynomial_expression_bound_map_of_monomials {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F) (x : E) : AnalyticAt 𝕜 f x :=
  (LinearMap.toContinuousLinearMap f).analyticAt x

lemma differentiable_at_of_commutes_with_i {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} {v : E}
    (d : DifferentiableAt ℝ φ v) (h : ∀ w, fderiv ℝ φ v (I • w) = I • fderiv ℝ φ v w) : DifferentiableAt ℂ φ v := by
  have k : ∀ (s : ℂ) w, fderiv ℝ φ v (s • w) = s • fderiv ℝ φ v w := fun s w => by
    rw [← re_add_im s]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, h]
  exact (differentiableAt_iff_restrictScalars ℝ d).2 ⟨{ fderiv ℝ φ v with map_smul' := k }, rfl⟩

lemma zero_mem_scaled_chart {n : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) : 0 ∈ Lie.exists_ball_differentiable_scaled_chart L J :=
  ⟨zero_mem _, by rw [ad_eq_structure_matrix, map_zero, zero_pow two_ne_zero, sub_zero, mul_one]; exact blo_104.2⟩

lemma eventually_mem_scaled_chart {n : ℕ} {L : IntegralLieBracket n} {J b₀ : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (h : b₀ ∈ Lie.exists_ball_differentiable_scaled_chart L J) :
    ∀ᶠ b in 𝓝 b₀, b ∈ Lie.pp L J → b ∈ Lie.exists_ball_differentiable_scaled_chart L J := by
  have cS : Continuous fun b => Lie.finite_type_of_open_fiber_point L J * (1 - ad L ℝ b ^ 2) := continuous_matrix fun i j =>
    continuous_iff_continuousAt.2 fun v =>
      ((matrix_regular_at.const _).mul ((matrix_regular_at.const 1).fg_adjoin_and_is_transcendence_basis (matrix_regular_at.ad (𝕜 := ℝ) L analyticAt_id).sq_le_sum_norm_pow_sq) i j).continuousAt
  refine (Sym_100.MatrixTopology_1.con_100 (X := complex_coordinate_condition n ℝ) (V := complex_coordinate_condition n ℝ) (E := {q | q.2 ⬝ᵥ (Lie.finite_type_of_open_fiber_point L J * (1 - ad L ℝ q.1 ^ 2)) *ᵥ q.2 ≤ 0})
    (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
    (fun x v s h => ?_) (x₀ := b₀) fun u k => by_contra fun u0 => (h.2.dotProduct_mulVec_pos u0).not_ge k).mono
      fun x hx m => ⟨m, .of_dotProduct_mulVec_pos ?_ fun u u0 => not_le.1 fun k => u0 (hx u k)⟩
  · change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ 0
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h
  · change (Lie.finite_type_of_open_fiber_point L J * (1 - ad L ℝ x ^ 2))ᵀ = _
    rw [transpose_mul, show (Lie.finite_type_of_open_fiber_point L J)ᵀ = Lie.finite_type_of_open_fiber_point L J from blo_104.2.1, transpose_sub, transpose_one, pow_two,
      transpose_mul, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, sym blo_104 m, ← mul_assoc, sym blo_104 m, mul_assoc]

variable {D : IsHypersurfacePresentation} (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property)
include hc ce

theorem analytic_at_symmetric_coordinate {y₁ y : complex_coordinate_condition D.n ℝ} (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : AnalyticAt ℝ (D.co y₁) y := by
  have a : matrix_regular_at ℝ D.complex_structure_intertwine y := .ad D.L (polynomial_expression_bound_map_of_monomials (complexify_coordinates D.n) y)
  have p : matrix_regular_at ℝ D.pm y := ((a.smul I).fg_adjoin_and_is_transcendence_basis a.sq_le_sum_norm_pow_sq).smul _
  exact ((((p.mul (.const _)).add (((matrix_regular_at.const 1).fg_adjoin_and_is_transcendence_basis p).mul (.const _))).exi_104 (interpolation_bound_of_height hc ce h₁ h)).aeval_preserves_congruence
    (p.aeval_preserves_congruence analyticAt_const)).const_smul (c := I)

theorem abs_val_form_le {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → complex_coordinate_condition D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) {z : complex_coordinate_condition D.n ℂ}
    (hz : z = block_mem_lie_algebra_iff D.y₀ + I • B *ᵥ v) (w : Fin N → ℂ) :
    ad D.L ℂ z *ᵥ block_mem_lie_algebra_iff (fderiv ℝ pt v w) + I • ad D.L ℂ (B *ᵥ w) *ᵥ block_mem_lie_algebra_iff (pt v) =
      I • (block_mem_lie_algebra_iff (fderiv ℝ pt v w) - I • B *ᵥ w) := by
  have mv : ∀ (M : transform_compatible D.n ℂ) {y : ℝ → complex_coordinate_condition D.n ℂ} {y'}, HasDerivAt y y' 0 → HasDerivAt (fun t => M *ᵥ y t) (M *ᵥ y') 0 :=
    fun M _ _ h => ((LinearMap.toContinuousLinearMap M.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have y : HasDerivAt (fun t : ℝ => block_mem_lie_algebra_iff (pt (v + t • w))) (block_mem_lie_algebra_iff (fderiv ℝ pt v w)) 0 :=
    (LinearMap.toContinuousLinearMap (complexify_coordinates D.n)).hasFDerivAt.comp_hasDerivAt 0
      (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
  have a := (mv (ad D.L ℂ z) y).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul ((mv (ad D.L ℂ (B *ᵥ w)) y).fun_const_smul I))
  have b := (y.fun_sub (((hasDerivAt_id' (0 : ℝ)).smul_const (I • B *ᵥ w)).const_add z)).fun_const_smul I
  have := a.unique (b.congr_of_eventuallyEq ?_)
  · simpa only [zero_smul, zero_add, add_zero, one_smul] using this
  filter_upwards [(show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by simpa using l.continuousAt.tendsto).eventually h]
    with t ⟨h1, h2⟩
  have r := (rel hc ce base_point_mem_1 h1).2
  have s : D.complex_structure_intertwine (pt (v + t • w)) *ᵥ block_mem_lie_algebra_iff (pt (v + t • w)) = 0 := by
    have := ad_mul_vec_eq_neg_swap (L := D.L) (block_mem_lie_algebra_iff (pt (v + t • w))) (block_mem_lie_algebra_iff (pt (v + t • w)))
    change ad D.L ℂ _ *ᵥ _ = 0
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  rw [h2, mulVec_add, mulVec_smul, smul_add, ← add_assoc, ← hz, smul_comm I t] at r
  rw [← r, mulVec_sub, s, zero_sub, mulVec_add, mulVec_smul, mulVec_smul, ad_mul_vec_eq_neg_swap z, ad_mul_vec_eq_neg_swap (B *ᵥ w), neg_add, smul_neg,
    smul_neg]
  rfl

theorem siegel_lattice_integrality {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → complex_coordinate_condition D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) (w : Fin N → ℂ) :
    fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := by
  obtain ⟨z, hz⟩ : ∃ z, z = block_mem_lie_algebra_iff D.y₀ + I • B *ᵥ v := ⟨_, rfl⟩
  have k := abs_val_form_le hc ce B d h hz
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have r := (rel hc ce base_point_mem_1 h1).2
  rw [h2, ← hz] at r
  have a := k w
  have b := k (I • w)
  rw [mulVec_smul, ad_eq_structure_matrix (I • _), map_smul (matrix_to_derivation_polynomial D.L ℂ), smul_mulVec, ← ad_eq_structure_matrix] at b
  have e := (exists_positive_component_lift (L := D.L) (J := -pt v) (ξ := block_mem_lie_algebra_iff (fderiv ℝ pt v w) + I • block_mem_lie_algebra_iff (fderiv ℝ pt v (I • w))) (by
    rw [block_eq_complexify (-_), map_neg, ad_eq_structure_matrix, map_neg, neg_mulVec, neg_smul, neg_inj]
    refine shifted_commutator_sandwich_eq_zero (E := (D.complex_structure_intertwine (pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain h1)) (shift r) ?_
    rw [mulVecLin_apply, mulVecLin_apply, ad_eq_structure_matrix (_ - z), map_sub, sub_mulVec, ← ad_eq_structure_matrix z, mulVec_add (ad D.L ℂ z),
      mulVec_smul (ad D.L ℂ z)]
    refine congrArg (HSub.hSub (D.complex_structure_intertwine (pt v) *ᵥ _)) ?_
    linear_combination (norm := module) -a - I • b +
      I_mul_I • (I • ad D.L ℂ (B *ᵥ w) *ᵥ block_mem_lie_algebra_iff (pt v) + (I * I) • B *ᵥ w))).2
  have := congrArg (matrix_sublattice D.n) e
  rw [real_part_complex_decomposition, Lie.hermitian_pairing_eq_twice_norm_sq, imaginary_part_complex_pair, imaginary_part_complex_pair, Lie.exists_integral_commutator_expansion, ad_eq_structure_matrix, map_neg, neg_mulVec] at this
  exact this.symm

theorem ex (cont_diff_at_transition : analytic_derivative_criterion) (D : IsHypersurfacePresentation) : Nonempty (HomogeneousConePresentation D) := by
  obtain ⟨bij, commuting_span_involution_bound, norm_sq_mul_pow_le_sum_of_squares, -⟩ := hc _ D.L D.y₀ D.mem
  let V := LinearMap.range (D.pm D.y₀).mulVecLin
  let b := Module.finBasis ℂ V
  let T := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective T := Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨F, hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have finite_family_element : ∀ v, F (T v) = v := LinearMap.congr_fun hF
  have ZeroSeparation : ∀ v, D.complex_structure_intertwine D.y₀ *ᵥ T v = -I • T v := fun v => by
    obtain ⟨x, e⟩ := (b.equivFun.symm v).2
    rw [show T v = D.pm D.y₀ *ᵥ x from e.symm]
    exact complex_structure_negative_projection D.mem x
  have rational_trace : ∀ ξ, D.complex_structure_intertwine D.y₀ *ᵥ ξ = -I • ξ → T (F ξ) = ξ := fun ξ e => by
    have : T (b.equivFun ⟨ξ, ξ, negative_eigenvector_fixed_by_projection e⟩) = ξ := by simp [T]
    rw [← this, finite_family_element]
  have h_mem_113 := LinearMap.toMatrix'_mulVec T
  let R := real_coordinate_map D.n ∘ₗ T.restrictScalars ℝ
  let pt := fun v => Lie.projective_residue_value D.L D.y₀ (R v)
  let cd := fun y => F (D.co D.y₀ y)
  have p1 : ∀ v ∈ R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = T v := fun v h =>
    ⟨bij.mapsTo h, ((ce D _ base_point_mem_1).2.2 _ h).1.trans (exists_positive_component_lift (ZeroSeparation v)).2⟩
  have p2 : ∀ y ∈ D.X, cd y ∈ R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀ ∧ pt (cd y) = y := fun y h => by
    obtain ⟨a, ha, e1, e2⟩ := exists_bounded_integral_realization hc ce base_point_mem_1 h
    have : R (cd y) = a := by
      change real_coordinate_map _ (T (F _)) = a
      rw [rational_trace _ (rel hc ce base_point_mem_1 h).1, e2, Lie.hermitian_pairing_eq_twice_norm_sq, real_part_complex_decomposition]
    exact ⟨show R (cd y) ∈ _ from this ▸ ha, (congrArg _ this).trans e1.symm⟩
  have projection_eq_of_bracket_eq_zero : ∀ v ∈ R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀, cd (pt v) = v := fun v h => (congrArg F (p1 v h).2).trans (finite_family_element v)
  have degree_factor : ∀ v, matrix_regular_at ℝ (fun v => ad D.L ℝ (R v)) v := fun v => .ad D.L (polynomial_expression_bound_map_of_monomials R v)
  have op : IsOpen (R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀) := isOpen_iff_mem_nhds.2 fun v h =>
    ((polynomial_expression_bound_map_of_monomials R v).continuousAt.eventually (eventually_mem_scaled_chart D.mem h)).mono fun x hx => hx (exists_positive_component_lift (ZeroSeparation x)).1
  have a1 : AnalyticOnNhd ℝ pt (R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀) := fun v h =>
    ((((matrix_regular_at.const 1).fg_adjoin_and_is_transcendence_basis (degree_factor v)).exi_104 (exists_adjoin_coeffs_of_valuation_cover h)).mul ((matrix_regular_at.const 1).add (degree_factor v))).aeval_preserves_congruence analyticAt_const
  have a2 : ∀ y ∈ D.X, AnalyticAt ℝ cd y := fun y h => (polynomial_expression_bound_map_of_monomials (F.restrictScalars ℝ) _).comp (analytic_at_symmetric_coordinate hc ce base_point_mem_1 h)
  have c : ∀ v ∈ R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := fun v h =>
    siegel_lattice_integrality hc ce (LinearMap.toMatrix' T) (a1 v h).differentiableAt
      (mem_of_superset (op.mem_nhds h) fun x hx => ⟨(p1 x hx).1, (p1 x hx).2.trans (h_mem_113 x).symm⟩)
  refine ⟨⟨_, LinearMap.toMatrix' T, R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀, pt, cd, ⟨op, commuting_span_involution_bound.linear_preimage R, ?_,
    fun v w e => inj (by rwa [h_mem_113, h_mem_113] at e), ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, h_mem_113, negative_eigenvector_fixed_by_projection (ZeroSeparation v)]⟩,
    ⟨fun v h => ⟨(p1 v h).1, projection_eq_of_bracket_eq_zero v h⟩, fun y h => ⟨(p2 y h).1, (p2 y h).2, (h_mem_113 _).trans (rational_trace _ (rel hc ce base_point_mem_1 h).1)⟩⟩,
    ⟨a1, fun y h => (a2 y h).continuousAt.continuousWithinAt⟩, c, fun γ hγ => ?_⟩⟩
  · obtain ⟨K, -, hK⟩ := R.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 fun v w e => inj (by
      rw [← (exists_positive_component_lift (ZeroSeparation v)).2, ← (exists_positive_component_lift (ZeroSeparation w)).2]
      exact congrArg _ e))
    exact hK.isBounded_preimage norm_sq_mul_pow_le_sum_of_squares
  let g := LinearMap.toContinuousLinearMap (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin
  have d : DifferentiableOn ℂ (fun v => cd (arithmeticAction_1 γ (pt v))) (R ⁻¹' Lie.exists_ball_differentiable_scaled_chart D.L D.y₀) := fun v h => by
    have m := matrix_action_mem_of_maps_le hγ (p1 v h).1
    obtain ⟨m1, dot_product_singleton_words⟩ := p2 _ m
    have d1 := g.hasFDerivAt.comp v (a1 v h).differentiableAt.hasFDerivAt
    have d2 : DifferentiableAt ℝ (fun v => cd (arithmeticAction_1 γ (pt v))) v :=
      DifferentiableAt.comp (g := cd) (f := g ∘ pt) v (a2 _ m).differentiableAt d1.differentiableAt
    have d3 := (a1 _ m1).differentiableAt.hasFDerivAt
    have e1 := (HasFDerivAt.comp (g := pt) (f := fun v => cd (arithmeticAction_1 γ (pt v))) v d3 d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq
      (mem_of_superset (op.mem_nhds h) fun x hx => (p2 _ (matrix_action_mem_of_maps_le hγ (p1 x hx).1)).2))
    have e2 := (HasFDerivAt.comp (g := cd) (f := pt) _ (a2 _ (p1 _ m1).1).differentiableAt.hasFDerivAt d3).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (op.mem_nhds m1) projection_eq_of_bracket_eq_zero))
    have spe_100 : ∀ w, fderiv ℝ pt (cd (arithmeticAction_1 γ (pt v))) (fderiv ℝ (fun v => cd (arithmeticAction_1 γ (pt v))) v w) =
        exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ fderiv ℝ pt v w := fun w => congrArg (· w) e1
    refine (differentiable_at_of_commutes_with_i d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ pt (cd (arithmeticAction_1 γ (pt v))))
      (g := fderiv ℝ cd (pt (cd (arithmeticAction_1 γ (pt v))))) (fun w => congrArg (· w) e2) ?_).differentiableWithinAt
    rw [spe_100, c v h, c _ m1, spe_100, dot_product_singleton_words, mulVec_neg, mulVec_mulVec, mulVec_mulVec, mul_ad_eq_ad_mul hγ]
    rfl
  exact fun v h => AnalyticAt.pi fun p => cont_diff_at_transition _ _ _ op (differentiableOn_pi.1 d p) v h

theorem analytic_condition_of_graded_generators (cont_diff_at_transition : analytic_derivative_criterion) : differential_continuity_condition_36 := fun D => by
  obtain ⟨c⟩ := ex hc ce cont_diff_at_transition D
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : complex_coordinate_condition D.n P := c.B.map MvPolynomial.C *ᵥ MvPolynomial.X
  let e : complex_coordinate_condition D.n P → transform_compatible D.n P := fun Z => 1 + ad D.L P Z + (MvPolynomial.C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 fun i => MvPolynomial.eval v (Z i) := fun v Z => by
    have a : (MvPolynomial.eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => MvPolynomial.eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, IsHypersurfacePresentation.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (MvPolynomial.eval v) _ (Q p q)).trans
      (congrArg (· * MvPolynomial.eval v (Q p q)) (MvPolynomial.eval_C _)))
  have int_109 : ∀ v i, MvPolynomial.eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v =>
    (he v Z).trans (congrArg _ (funext (int_109 v)))
  have e2 : ∀ v, (MvPolynomial.eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (funext fun i => (map_neg _ _).trans (congrArg _ (int_109 v i))))
  refine ⟨c, fun M => ⟨fun γ v => c.cd (arithmeticAction_1 γ.1 (c.pt v)), (Units.coeHom _).comp (D.norm_kronecker_eq_mul M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, annihilator_idempotent D.mem⟩⟩
  · exact (congrArg c.cd (congrFun Sym_100.determinant_product_equations.one_matrix_action _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (matrix_action_mem_of_maps_le (admissible_of_mem_level γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.integral_of_derivation_valuation_bounds _ (admissible_of_mem_level γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (Sym_100.determinant_product_equations.matrix_mul_action_eq_comp_apply _ _) _)
  · have : (MvPolynomial.eval v).mapMatrix (e (-Z) * e Z) = (MvPolynomial.eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact e_neg_mul_of_eigenvector D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact complex_structure_negative_projection D.mem _)
    exact congrFun (congrFun this p) q

end finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5
