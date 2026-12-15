import Mathlib
import P.MatrixAnalyticCompSingleton_M99586
import P.AnalyticDifferentiation_M59818
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
variable {G g r : ℕ}

theorem tensor_pairing_eq_trace (H : upper_half_plane_relation g ℝ) (x y : is_projective_tensor_power g r ℝ) : tensor_pairing H x y = (xᵀ * (H * y)).trace := by rw [tensor_pairing, Matrix.mul_assoc]

theorem analytic_bound_of_quadratic_estimate {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ matrix_point_compatibility, φ u ^ 2 ≤ C * exists_integral_lift_of_integer u) : analytic_weight_condition_3 φ := fun ε hε => by
  refine ⟨max 1 (5 * |C| / ε ^ 2), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have hu : u ∈ matrix_point_compatibility := zero_lt_one.trans_le a1
  have a3 : exists_integral_lift_of_integer u ≤ 5 * u.im := by
    rw [exists_integral_lift_of_integer, div_le_iff₀ hu, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im]
    nlinarith [abs_le.1 hx]
  have le_one_sub_inv_mul := mul_le_mul (le_abs_self C) a3 (zero_le_one.trans (one_le_integral_lift_1 hu)) (abs_nonneg C)
  exact le_of_sq_le_sq_nonneg_1 (by nlinarith [h u hu]) (by positivity)
where le_of_sq_le_sq_nonneg_1 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem determinant_zero_of_eventually_constant {f : ℂ → ℝ} {u : ℂ} {c : ℝ} (h : ∀ᶠ z in 𝓝 u, f z = c) : etale_solution_det f u = 0 := by
  have hz : ∀ s : ℂ, (fun z => fderiv ℝ f z s) =ᶠ[𝓝 u] fun _ => 0 := fun s =>
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) (f := fun _ => c) h).mono fun z hz => by simp [hz]
  rw [etale_solution_det, (hz 1).fderiv_eq, (hz I).fderiv_eq]
  simp

theorem tensor_projection_error_le {H : upper_half_plane_relation g ℝ} (hH : H.PosDef) (P : is_projective_tensor_power g r ℝ →ₗ[ℝ] is_projective_tensor_power g r ℝ) (h1 : ∀ x, P (P x) = P x)
    (h2 : ∀ x y, tensor_pairing H (P x) y = tensor_pairing H x (P y)) (x : is_projective_tensor_power g r ℝ) : tensor_pairing H (x - P x) (x - P x) ≤ tensor_pairing H x x := by
  have a1 := h2 x (P x)
  have a2 := h2 x x
  have a3 := (trace_quadratic_nonneg_and_eq_zero hH (P x)).1
  simp only [tensor_pairing_eq_trace, h1, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at *
  linarith

theorem integral_matrix_mul_1 (R : Type) [CommRing R] (γ δ : GermExpressionBound g) : integral_matrix_over_ring R (γ * δ) = integral_matrix_over_ring R γ * integral_matrix_over_ring R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem integral_matrix_one_1 (R : Type) [CommRing R] : integral_matrix_over_ring R (1 : GermExpressionBound g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem real_lift_mul (γ : GermExpressionBound g) (x : is_projective_tensor_power g r ℚ) : exists_positive_trace_ratio (integral_matrix_over_ring ℚ γ * x) = integral_matrix_over_ring ℝ γ * exists_positive_trace_ratio x := by
  ext i j
  simp [exists_positive_trace_ratio, integral_matrix_over_ring, Matrix.mul_apply]
theorem trace_ratio_sub {m n : Type} (x y : Matrix m n ℚ) : exists_positive_trace_ratio (x - y) = exists_positive_trace_ratio x - exists_positive_trace_ratio y := by
  ext i j
  simp [exists_positive_trace_ratio]
theorem matrix_transfer_add {m n : Type} (x y : Matrix m n ℚ) : exists_positive_trace_ratio (x + y) = exists_positive_trace_ratio x + exists_positive_trace_ratio y := by
  ext i j
  simp [exists_positive_trace_ratio]
theorem real_matrix_map_smul {m n : Type} (c : ℚ) (x : Matrix m n ℚ) : exists_positive_trace_ratio (c • x) = (c : ℝ) • exists_positive_trace_ratio x := by
  ext i j
  simp [exists_positive_trace_ratio]
theorem real_matrix_mem_base_change {m n : Type} {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : exists_positive_trace_ratio x ∈ extend_matrix_subspace ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem extend_subspace_map_eq_span {m n V : Type} [AddCommGroup V] [Module ℝ V] {K : Submodule ℚ (Matrix m n ℚ)} (N : Submodule ℝ V)
    (T : Matrix m n ℝ →ₗ[ℝ] V) (h : ∀ x ∈ K, T (exists_positive_trace_ratio x) ∈ N) : ∀ x ∈ extend_matrix_subspace ℝ K, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem invariant_character_mul_eq_zero {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V] {π : Γ →* GermExpressionBound g} {a : upper_half_plane_relation g ℝ} (h : germ_action_condition π ℝ a)
    (χ : is_projective_tensor_power g r ℝ →ₗ[ℝ] V) {x : is_projective_tensor_power g r ℝ} (hx : ∀ γ, χ (integral_matrix_over_ring ℝ (π γ) * x) = χ x) : χ (a * x) = 0 := by
  obtain ⟨s, t, rfl, -⟩ := h
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, map_sum, map_smul, map_sub, hx,
    sub_self, smul_zero, Finset.sum_const_zero]
theorem tensor_pairing_diagonal_invariant {Γ : Type} [Group Γ] {π : Γ →* GermExpressionBound g} {v v' : invariant_forms_submodule g} (h : germ_action_condition π ℝ (lift_paired_indices v - lift_paired_indices v'))
    {x : is_projective_tensor_power g r ℝ} (hx : ∀ γ, integral_matrix_over_ring ℝ (π γ) * x = x) : tensor_pairing (invariant_form_coordinates v) x x = tensor_pairing (invariant_form_coordinates v') x x := by
  have := invariant_character_mul_eq_zero h LinearMap.id hx
  rw [LinearMap.id_apply, Matrix.sub_mul, sub_eq_zero] at this
  simp only [tensor_pairing_eq_trace, invariant_form_coordinates, Matrix.neg_mul, Matrix.mul_assoc, this]

section
variable {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)} {Γ : Subgroup (GermExpressionBound G)}
  (X : InvariantTensorData_1 h S Γ g r)
theorem analytic_on_second_projection : matrix_analytic_on ℝ (fun p : conjugate_point_condition G d e => X.v p.2.1) S ∧ matrix_analytic_on ℝ (fun p : conjugate_point_condition G d e => X.s₁ p.2.1) S ∧
    matrix_analytic_on ℝ (fun p : conjugate_point_condition G d e => X.s₂ p.2.1) S :=
  have a : ∀ p : conjugate_point_condition G d e, AnalyticAt ℂ (fun p : conjugate_point_condition G d e => p.2.1) p := fun _ => analyticAt_fst.comp analyticAt_snd
  ⟨fun i j p hp => matrix_analytic_comp_singleton (X.ran p hp).1 (a p) rfl i j p rfl,
    fun i j p hp => matrix_analytic_comp_singleton (X.ran p hp).2.1 (a p) rfl i j p rfl,
    fun i j p hp => matrix_analytic_comp_singleton (X.ran p hp).2.2.1 (a p) rfl i j p rfl⟩
theorem directional_derivative_curve_components {β : ℂ → conjugate_point_condition G d e} {u : ℂ} (hβ : AnalyticAt ℂ β u) (hu : β u ∈ S) (w : ℂ) :
    matrix_directional_derivative ℝ (fun t => X.v (β t).2.1) u (I * w) = -(lift_paired_indices (X.pr (β u).2.1) * matrix_directional_derivative ℝ (fun t => X.v (β t).2.1) u w) ∧
    matrix_directional_derivative ℝ (fun t => X.s₂ (β t).2.1) u (I * w) = matrix_directional_derivative ℝ (fun t => X.s₁ (β t).2.1) u w -
      (2 : ℝ)⁻¹ • bilinear_operation_bound (X.v (β u).2.1) (matrix_directional_derivative ℝ (fun t => X.v (β t).2.1) u w) := by
  have a : AnalyticAt ℂ (fun t => (β t).2.1) u := analyticAt_fst.comp (analyticAt_snd.comp hβ)
  obtain ⟨h1, h2, h3, -⟩ := X.ran _ hu
  rw [(matrix_derivative_comp h1 a rfl w).1, (matrix_derivative_comp h1 a rfl w).2, (matrix_derivative_comp h2 a rfl w).1, (matrix_derivative_comp h3 a rfl w).2]
  exact X.cr _ hu _
end

theorem analytic_polynomial_criterion_10 : tensor_invariance_condition := by
  intro u1 derivation_coordinate_eq_sum tensor_valuation_bound coordinate_ratio_bound analytic_derivative_bound_holds sq derivation_eq_on_transcendence_basis h_arg_4517 G g r d e _ _ h S Γ hc hconn X K hK hb
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h_arg_4517 G g r d e h S Γ hc hconn X K hK
  let Q : is_projective_tensor_power g r ℝ →ₗ[ℝ] is_projective_tensor_power g r ℝ := LinearMap.id - P
  have hQ : ∀ x, Q x = x - P x := fun _ => rfl
  let T : is_projective_tensor_power g r ℝ →ₗ[ℝ] is_projective_tensor_power g r ℝ :=
    { toFun := fun z => of fun i j => tensor_pairing (Matrix.J (Fin g) ℝ) (Q (single i j 1)) z
      map_add' := fun x y => by ext i j; simp [tensor_pairing, Matrix.mul_add]
      map_smul' := fun c x => by ext i j; simp [tensor_pairing] }
  have hT : ∀ p ∈ S, ∀ x, invariant_form_coordinates (X.pr p.2.1) * Q x = T (-(lift_paired_indices (X.pr p.2.1) * x)) := fun p hp x => by
    ext i j
    have h1 := transpose_mul_form_eq_form_mul p hp (single i j 1) x
    have h2 : (invariant_form_coordinates (X.pr p.2.1) * Q x) i j = tensor_pairing (invariant_form_coordinates (X.pr p.2.1)) (single i j 1) (Q x) := by
      rw [tensor_pairing_eq_trace, transpose_single, trace_single_mul, one_smul]
    rw [h2]
    show _ = tensor_pairing _ _ _
    simp only [hQ, tensor_pairing_eq_trace, invariant_form_coordinates, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.neg_mul,
      Matrix.mul_neg, trace_neg, Matrix.mul_assoc] at h1 ⊢
    linarith
  have hpos : ∀ p ∈ S, (invariant_form_coordinates (X.pr p.2.1)).PosDef := fun p hp => (derivation_coordinate_eq_sum g _ (X.ana_103 p hp).2).2.1.2.2
  have measure_estimate_of_continuous_graph := (analytic_on_second_projection X).1
  have combine_residue_coordinates_with_add_hom : matrix_analytic_on ℝ (fun p : conjugate_point_condition G d e => lift_paired_indices (X.pr p.2.1)) S := fun i j p hp =>
    matrix_analytic_comp_singleton (tensor_valuation_bound g).2.1 (analytic_at_projection X.toEquivariantAnalyticProjection hp) (X.ana_103 p hp).2 i j p rfl
  have aH : matrix_analytic_on ℝ (fun p : conjugate_point_condition G d e => invariant_form_coordinates (X.pr p.2.1)) S := (directional_deriv_linear_comp (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) combine_residue_coordinates_with_add_hom).1
  have ay := (directional_deriv_linear_comp Q measure_estimate_of_continuous_graph).1
  have hy : ∀ γ : Γ, ∀ p ∈ S, Q (X.v (act_on_analytic_coordinates γ.1 p.2.1)) = integral_matrix_over_ring ℝ (X.π γ) * Q (X.v p.2.1) := fun γ p hp => by
    rw [(X.law γ p hp).1, map_add, hQ, hQ, hQ, projection_eq_of_bracket_eq_zero, p2 _ (real_matrix_mem_base_change (hb γ)), sub_self, add_zero, Matrix.mul_sub]
  let φ : conjugate_point_condition G d e → ℝ := fun p => √(1 + tensor_pairing (invariant_form_coordinates (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)))
  have h0 : ∀ p ∈ S, 0 ≤ tensor_pairing (invariant_form_coordinates (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)) := fun p hp =>
    tensor_pairing_eq_trace _ _ _ ▸ (trace_quadratic_nonneg_and_eq_zero (hpos p hp) _).1
  have key : ∀ (β : ℂ → conjugate_point_condition G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) →
      0 ≤ etale_solution_det (fun t => φ (β t)) u ∧ (etale_solution_det (fun t => φ (β t)) u = 0 → matrix_directional_derivative ℝ (fun t => Q (X.v (β t).2.1)) u 1 = 0) :=
    fun β u hβ hS => by
    have hu := hS.self_of_nhds
    refine sq _ _ _ _ _ _ u (matrix_analytic_comp_singleton aH hβ hu) (matrix_analytic_comp_singleton combine_residue_coordinates_with_add_hom hβ hu) (matrix_analytic_comp_singleton ay hβ hu)
      (matrix_analytic_comp_singleton (directional_deriv_linear_comp T measure_estimate_of_continuous_graph).1 hβ hu) ?_
    filter_upwards [hS, hβ.eventually_analyticAt] with t ht hβ'
    refine ⟨hpos _ ht, fun w => ⟨?_, ?_⟩⟩
    · have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) t := AnalyticAt.comp (f := β) (analytic_at_projection X.toEquivariantAnalyticProjection ht) hβ'
      obtain ⟨h1, h2⟩ := matrix_derivative_comp (tensor_valuation_bound g).2.1 hτ (X.ana_103 _ ht).2 w
      have h3 : lift_paired_indices (X.pr (β t).2.1) * lift_paired_indices (X.pr (β t).2.1) = -1 := (derivation_coordinate_eq_sum g _ (X.ana_103 _ ht).2).2.1.1
      refine ((directional_deriv_linear_comp (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) (matrix_analytic_comp_singleton combine_residue_coordinates_with_add_hom hβ' ht)).2 t rfl w).trans ?_
      rw [h2, (coordinate_ratio_bound g _ (X.ana_103 _ ht).2 _).1, ← h1, invariant_form_coordinates, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (lift_paired_indices _), h3,
        neg_one_mul, mul_neg]
      rfl
    · rw [(directional_deriv_linear_comp Q (matrix_analytic_comp_singleton measure_estimate_of_continuous_graph hβ' ht)).2 t rfl, (directional_deriv_linear_comp T (matrix_analytic_comp_singleton measure_estimate_of_continuous_graph hβ' ht)).2 t rfl,
        (directional_derivative_curve_components X hβ' ht w).1, hT _ ht]
  have hφ := analytic_derivative_bound_holds G d e h S Γ hc hconn.isPreconnected φ (fun p hp => by
      have h1 := ((u1 ℝ _ S).1 _ _ _ _ _ ((u1 ℝ _ S).1 _ _ _ (fun p : conjugate_point_condition G d e => (Q (X.v p.2.1))ᵀ) _
        (fun i j => ay j i) aH).1 ay).1
      have h2 := analyticAt_const (v := (1 : ℝ)).fun_add (analytic_linear_map_matrix (traceLinearMap _ ℝ ℝ) fun i j => h1 i j p hp)
      exact ((h2.contDiffAt (n := ⊤)).sqrt (add_pos_of_pos_of_nonneg one_pos (h0 p hp)).ne').analyticAt)
    (fun γ hγ p hp => by
      have h1 : integral_matrix_over_ring ℝ (X.π ⟨γ, hγ⟩)⁻¹ * integral_matrix_over_ring ℝ (X.π ⟨γ, hγ⟩) = 1 := by rw [← integral_matrix_mul_1, inv_mul_cancel, integral_matrix_one_1]
      have h2 : (integral_matrix_over_ring ℝ (X.π ⟨γ, hγ⟩))ᵀ * invariant_form_coordinates (X.pr (act_on_analytic_coordinates γ p.2.1)) * integral_matrix_over_ring ℝ (X.π ⟨γ, hγ⟩) = invariant_form_coordinates (X.pr p.2.1) := by
        rw [X.modular_action_equivariance ⟨γ, hγ⟩ p hp, invariant_form_coordinates, invariant_form_coordinates, ((tensor_valuation_bound g).2.2 _).2 _ (X.ana_103 p hp).2, period_relation_action]
        conv_rhs => rw [← integral_matrix_preserves_symplectic_form_1 ℝ (X.π ⟨γ, hγ⟩)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      simp only [φ, exists_rational_matrix_polynomials]
      rw [hy ⟨γ, hγ⟩ p hp, ← h2]
      simp only [tensor_pairing, transpose_mul, Matrix.mul_assoc])
    (fun β u hβ hS => (key β u hβ hS).1) fun β hβ => by
      obtain ⟨C, hC⟩ := X.scaled_span_pow_mul_mem β hβ
      refine analytic_bound_of_quadratic_estimate (C := 1 + C) fun u hu => ?_
      have h1 := tensor_projection_error_le (hpos _ (hβ.mem u hu)) P (fun x => p2 _ (p1 x)) (transpose_mul_form_eq_form_mul _ (hβ.mem u hu)) (X.v (β u).2.1)
      rw [Real.sq_sqrt (add_nonneg zero_le_one (h0 _ (hβ.mem u hu))), hQ]
      linarith [(hC u hu).1, one_le_integral_lift_1 hu]
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hcst : ∀ p ∈ S, Q (X.v p0.2.1) = Q (X.v p.2.1) := fun p hp => by
    ext i j
    exact derivation_eq_on_transcendence_basis G d e h S Γ hc hconn.isPreconnected (fun p => Q (X.v p.2.1) i j) (ay i j) (fun β hβ hS =>
      congrFun (congrFun ((key β 0 hβ hS).2 (determinant_zero_of_eventually_constant (hS.mono fun t ht => hφ _ ht p0 hp0))) i) j) p0 hp0 p hp
  refine ⟨Q (X.v p0.2.1), fun γ => (hy γ p0 hp0).symm.trans (hcst _ (hc.der_100 γ.1 γ.2 p0 hp0)).symm, fun p hp => ?_⟩
  rw [hcst p hp, hQ, sub_sub_cancel]
  exact p1 _

theorem analytic_polynomial_condition_1 : tensor_decomposition_condition := by
  intro derivation_coordinate_eq_sum span_mul_mono h_arg_4517 G g r d e _ _ h S Γ hc hconn X B _ χ hχ
  let K : Submodule ℚ (is_projective_tensor_power g r ℚ) := Submodule.span ℚ {z | ∃ γ, ∃ x ∈ B, z = integral_matrix_over_ring ℚ (X.π γ) * x - x}
  have hK : ∀ γ, ∀ x ∈ B, integral_matrix_over_ring ℚ (X.π γ) * x - x ∈ K := fun γ x hx => Submodule.subset_span ⟨γ, x, hx, rfl⟩
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h_arg_4517 G g r d e h S Γ hc hconn X K fun δ z hz => by
    refine Submodule.span_le (p := K.comap (mulLeftLinearMap _ ℚ (integral_matrix_over_ring ℚ (X.π δ)))) |>.2 ?_ hz
    rintro _ ⟨γ, x, hx, rfl⟩
    have := K.sub_mem (hK (δ * γ) x hx) (hK δ x hx)
    rw [sub_sub_sub_cancel_right, map_mul, integral_matrix_mul_1, Matrix.mul_assoc, ← Matrix.mul_sub] at this
    exact this
  have h1 : ∀ z ∈ extend_matrix_subspace ℝ K, χ z = 0 := extend_subspace_map_eq_span ⊥ χ fun z hz => by
    show χ (exists_positive_trace_ratio z) = 0
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨γ, x, hx, rfl⟩ := hz
      rw [trace_ratio_sub, real_lift_mul, map_sub, hχ γ _ (real_matrix_mem_base_change hx), sub_self]
    | zero => rw [← sub_self 0, trace_ratio_sub, sub_self, map_zero]
    | add x y _ _ hx hy => rw [matrix_transfer_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [real_matrix_map_smul, map_smul, hx, smul_zero]
  have h2 : ∀ γ, ∀ x ∈ extend_matrix_subspace ℝ B, integral_matrix_over_ring ℝ (X.π γ) * x - x ∈ extend_matrix_subspace ℝ K := fun γ =>
    extend_subspace_map_eq_span _ (mulLeftLinearMap _ ℝ (integral_matrix_over_ring ℝ (X.π γ)) - LinearMap.id) fun x hx => by
      have := real_matrix_mem_base_change (hK γ x hx)
      rwa [trace_ratio_sub, real_lift_mul] at this
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hpos : ∀ p ∈ S, (invariant_form_coordinates (X.pr p.2.1)).PosDef := fun p hp => (derivation_coordinate_eq_sum g _ (X.ana_103 p hp).2).2.1.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : is_projective_tensor_power g r ℝ, ∀ z, χ z = (zᵀ * (invariant_form_coordinates (X.pr p0.2.1) * μ)).trace :=
    ⟨(invariant_form_coordinates (X.pr p0.2.1))⁻¹ * of fun i j => χ (single i j 1), fun z => by
      rw [mul_nonsing_inv_cancel_left _ _ (hpos p0 hp0).det_pos.ne'.isUnit, linear_functional_matrix_eq_sum χ z, Finset.sum_comm]
      rfl⟩
  refine ⟨(μᵀ * (invariant_form_coordinates (X.pr p0.2.1) * μ)).trace, fun p hp x hx => ?_⟩
  have h3 : ∀ γ, integral_matrix_over_ring ℝ (X.π γ) * (x - P x) = x - P x := fun γ => by
    have := p2 _ (h2 γ x hx)
    rw [map_sub, projection_eq_of_bracket_eq_zero, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub] at this
    rw [Matrix.mul_sub, this]
  have h4 := trace_cauchy_schwarz (hpos p0 hp0) (x - P x) μ
  rw [← hμ, map_sub, h1 _ (p1 x), sub_zero, ← tensor_pairing_eq_trace,
    tensor_pairing_diagonal_invariant ((span_mul_mono G d e h S Γ hc hconn g X.toEquivariantAnalyticProjection).1 p0 hp0 p hp) h3, mul_comm] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (tensor_projection_error_le (hpos p hp) P (fun x => p2 _ (p1 x)) (transpose_mul_form_eq_form_mul p hp) x)
    (trace_quadratic_nonneg_and_eq_zero (hpos p0 hp0) μ).1)

end is_admissible_matrix.holds_for_admissible_forms
