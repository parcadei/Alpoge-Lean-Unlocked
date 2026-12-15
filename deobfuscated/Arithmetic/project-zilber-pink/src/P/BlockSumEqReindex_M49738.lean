import Mathlib
import P.RealMatrixMemBaseChange_M59261
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
variable {G g r : ℕ}

def tensor_power_pairing (R : Type) [Field R] : is_projective_tensor_power g r R →ₗ[R] is_projective_tensor_power g r R →ₗ[R] IteratedIdealBounds r R := LinearMap.mk₂ R bilinear_operation_bound
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem block_sum_eq_reindex_1 {R : Type} [Field R] (x y : is_projective_tensor_power g r R) : bilinear_operation_bound x y = tensor_power_pairing R x y := rfl
theorem bilinear_operation_skew {R : Type} [Field R] (x y : is_projective_tensor_power g r R) : bilinear_operation_bound x y = -bilinear_operation_bound y x := (neg_sub _ _).symm
theorem block_pair_inv {R : Type} [Field R] (γ : GermExpressionBound g) (x y : is_projective_tensor_power g r R) : bilinear_operation_bound (integral_matrix_over_ring R γ * x) (integral_matrix_over_ring R γ * y) = bilinear_operation_bound x y := by
  unfold bilinear_operation_bound
  conv_rhs => rw [← integral_matrix_preserves_symplectic_form_1 R γ]
  simp only [transpose_mul, Matrix.mul_assoc]
theorem bilinear_operation_map (x y : is_projective_tensor_power g r ℚ) : exists_positive_trace_ratio (bilinear_operation_bound x y) = bilinear_operation_bound (exists_positive_trace_ratio x) (exists_positive_trace_ratio y) := by
  have blo_104 : (Matrix.J (Fin g) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have h : ∀ x y : is_projective_tensor_power g r ℚ, exists_positive_trace_ratio (xᵀ * Matrix.J (Fin g) ℚ * y) = (exists_positive_trace_ratio x)ᵀ * Matrix.J (Fin g) ℝ * exists_positive_trace_ratio y := fun x y => by
    rw [← blo_104]
    exact (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * exists_positive_trace_ratio y) (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [bilinear_operation_bound, trace_ratio_sub, h, h, bilinear_operation_bound]
def rational_matrix_to_real (m n : Type) : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ where
  toFun := exists_positive_trace_ratio
  map_add' := matrix_transfer_add
  map_smul' := fun c x => by rw [real_matrix_map_smul, Rat.cast_smul_eq_qsmul]; rfl

section
variable {Γ : Type} [Group Γ] {π : Γ →* GermExpressionBound g}
theorem coeff_linear_form (π : Γ →* GermExpressionBound g) (ν : upper_half_plane_relation g ℚ →ₗ[ℚ] ℚ) : (fun γ => ν (integral_matrix_over_ring ℚ (π γ))) ∈ exists_nonzero_coeff_expansion π := by
  have h : (fun γ => ν (integral_matrix_over_ring ℚ (π γ))) = ∑ i, ∑ j, ν (single i j 1) • fun γ => ((π γ).1 i j : ℚ) := by
    funext γ
    rw [matrix_eq_sum_single (integral_matrix_over_ring ℚ (π γ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self ((i, j) : coordinate_linear_map_2 g × coordinate_linear_map_2 g))) _

theorem invariant_on_matrix_extension {b : Γ → is_projective_tensor_power g r ℚ} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} (hd : tensor_cocycle_condition π b B) (θ : is_projective_tensor_power g r ℝ →ₗ[ℝ] ℝ)
    (θ' : upper_half_plane_relation g ℝ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ γ, θ (exists_positive_trace_ratio (b γ)) = c - θ' (integral_matrix_over_ring ℝ (π γ))) : ∀ x ∈ extend_matrix_subspace ℝ B, θ x = 0 :=
  extend_subspace_map_eq_span ⊥ θ fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ (θ (exists_positive_trace_ratio x))).1 fun l => by
    refine hd (l ∘ₗ θ.restrictScalars ℚ ∘ₗ rational_matrix_to_real _ _) ?_ x hx
    convert (exists_nonzero_coeff_expansion π).sub_mem ((exists_nonzero_coeff_expansion π).algebraMap_mem (l c)) (coeff_linear_form π (l ∘ₗ θ'.restrictScalars ℚ ∘ₗ rational_matrix_to_real _ _)) using 1
    funext γ
    have : exists_positive_trace_ratio (integral_matrix_over_ring ℚ (π γ)) = integral_matrix_over_ring ℝ (π γ) := by
      ext i j
      simp [exists_positive_trace_ratio, integral_matrix_over_ring]
    show l (θ (exists_positive_trace_ratio (b γ))) = l c - l (θ' (exists_positive_trace_ratio _))
    rw [h, map_sub, this]

theorem extended_subspace_stable_under_mul {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} (h : Stab π B) (γ : Γ) : ∀ x ∈ extend_matrix_subspace ℝ B, integral_matrix_over_ring ℝ (π γ) * x ∈ extend_matrix_subspace ℝ B :=
  extend_subspace_map_eq_span _ (mulLeftLinearMap _ ℝ (integral_matrix_over_ring ℝ (π γ))) fun x hx => by
    have := real_matrix_mem_base_change (h γ x hx)
    rwa [real_lift_mul] at this
end

theorem solution_det_zero_of_cauchy_riemann (u1 : dedekind_valuation_condition_1) {a b : ℂ → ℝ} {u : ℂ} (hb : AnalyticAt ℝ b u)
    (h : ∀ᶠ z in 𝓝 u, ∀ w, fderiv ℝ b z (I * w) = fderiv ℝ a z w) : etale_solution_det a u = 0 := by
  have h1 : ∀ w, (fun z => fderiv ℝ a z w) =ᶠ[𝓝 u] fun z => fderiv ℝ b z (I * w) := fun w =>
    h.mono fun z hz => (hz w).symm
  rw [etale_solution_det, (h1 1).fderiv_eq, (h1 I).fderiv_eq]
  exact congrFun (congrFun (iterated_directional_derivative_sum_eq_zero u1 (f := fun z => of fun _ _ : Unit => b z) fun _ _ _ hx => hx ▸ hb) ()) ()

theorem differentiable_at_of_cauchy_riemann {a b : ℂ → ℝ} {u : ℂ} (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u)
    (h : ∀ w, fderiv ℝ b u (I * w) = fderiv ℝ a u w) : DifferentiableAt ℂ (fun z => (a z : ℂ) + b z * I) u := by
  have h1 := (ofRealCLM.hasFDerivAt.comp u ha.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp u hb.hasFDerivAt).mul_const I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 := h 1
  have h3 := h I
  rw [I_mul_I, map_neg] at h3
  rw [mul_one] at h2
  rw [show fderiv ℝ (fun z => (a z : ℂ) + b z * I) u = _ from h1.fderiv]
  apply Complex.ext <;> simp [h2, ← h3]

theorem differential_polynomial_condition_10 : tensor_degree_condition := by
  intro u1 derivation_coordinate_eq_sum _ _ analytic_derivative_bound_holds h_arg_3309 derivation_eq_on_transcendence_basis span_mul_mono bounded_integer_polynomial_estimate G g r d e _ _ h S Γ hc hconn X B y W l χ hl hχ
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨measure_estimate_of_continuous_graph, a1, a2⟩ := analytic_on_second_projection X
  have commuting_matrix_polynomial_relation := (span_mul_mono G d e h S Γ hc hconn g X.toEquivariantAnalyticProjection).1
  have hb := fun γ => real_matrix_mem_base_change (W.mem γ)
  have hby : ∀ γ x, bilinear_operation_bound (integral_matrix_over_ring ℝ (X.π γ) * x) y = bilinear_operation_bound x y := fun γ x => by
    conv_lhs => rw [← W.inv γ, block_pair_inv]
  have hinv : ∀ γ, ∀ x ∈ extend_matrix_subspace ℝ B, χ (integral_matrix_over_ring ℝ (X.π γ) * x) = χ x := fun γ x hx => by
    refine sub_eq_zero.1 (invariant_on_matrix_extension W.comparison_of_bifiltration (χ ∘ₗ mulLeftLinearMap _ ℝ (integral_matrix_over_ring ℝ (X.π γ)) - χ) 0 0 (fun δ => ?_) x hx)
    have h1 := hχ (γ * δ)
    have h2 := hχ γ
    have h3 := hχ δ
    have h4 := hl _ (hb γ) _ (extended_subspace_stable_under_mul W.trace_span_of_paired_scalars γ _ (hb δ))
    have h5 := hby γ (exists_positive_trace_ratio (X.b δ))
    rw [X.automorphy_factor_action.matrix_bound_mul_1, X.automorphy_factor_action.coeff_mul_sub_extremes_mem] at h1
    simp only [matrix_transfer_add, real_matrix_map_smul, bilinear_operation_map, real_lift_mul] at h1
    simp only [block_sum_eq_reindex_1] at h1 h2 h3 h4 h5
    simp only [map_add, map_smul, LinearMap.add_apply, h4, h5, smul_zero] at h1 h2 h3
    show χ (integral_matrix_over_ring ℝ (X.π γ) * exists_positive_trace_ratio (X.b δ)) - χ (exists_positive_trace_ratio (X.b δ)) = 0 - 0
    linarith
  let lv : is_projective_tensor_power g r ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • l ∘ₗ (tensor_power_pairing ℝ).flip y
  have hlv : ∀ x, lv x = 2⁻¹ * l (bilinear_operation_bound x y) := fun _ => rfl
  have h_loc_12021 : ∀ z ∈ extend_matrix_subspace ℝ B, ∀ v, v - y ∈ extend_matrix_subspace ℝ B → l (bilinear_operation_bound z v) = l (bilinear_operation_bound z y) := fun z hz v wed_100 => by
    have := hl z hz _ wed_100
    rwa [block_sum_eq_reindex_1, map_sub, map_sub, sub_eq_zero] at this
  let F : (conjugate_point_condition G d e → IteratedIdealBounds r ℝ) → (is_projective_tensor_power g r ℝ →ₗ[ℝ] ℝ) → conjugate_point_condition G d e → ℝ := fun s θ p => l (s p) + θ (X.v p.2.1)
  have estimate_of_bounded_index : ∀ s θ, matrix_analytic_on ℝ s S → ∀ p ∈ S, AnalyticAt ℝ (F s θ) p := fun s θ hs p hp =>
    (analytic_linear_map_matrix l fun i j => hs i j p hp).fun_add (analytic_linear_map_matrix θ fun i j => measure_estimate_of_continuous_graph i j p hp)
  have h_loc_22814 : ∀ s θ, matrix_analytic_on ℝ s S → ∀ {β : ℂ → conjugate_point_condition G d e} {u}, AnalyticAt ℂ β u → β u ∈ S →
      AnalyticAt ℝ (fun t => F s θ (β t)) u := fun s θ hs β u hβ hu =>
    AnalyticAt.comp (f := β) (estimate_of_bounded_index s θ hs _ hu) hβ.restrictScalars
  have pri_104 : ∀ s θ, matrix_analytic_on ℝ s S → ∀ {β : ℂ → conjugate_point_condition G d e} {u}, AnalyticAt ℂ β u → β u ∈ S → ∀ w,
      fderiv ℝ (fun t => F s θ (β t)) u w = l (matrix_directional_derivative ℝ (fun t => s (β t)) u w) + θ (matrix_directional_derivative ℝ (fun t => X.v (β t).2.1) u w) :=
    fun s θ hs β u hβ hu w => by
    have h1 := fun i j => matrix_analytic_comp_singleton hs hβ hu i j u rfl
    have h2 := fun i j => matrix_analytic_comp_singleton measure_estimate_of_continuous_graph hβ hu i j u rfl
    rw [← fderiv_matrix_linear_form l fun i j => (h1 i j).differentiableAt, ← fderiv_matrix_linear_form θ fun i j => (h2 i j).differentiableAt]
    exact congrArg (fun L => L w) (fderiv_fun_add (analytic_linear_map_matrix l h1).differentiableAt (analytic_linear_map_matrix θ h2).differentiableAt)
  have cr : ∀ θ θ' : is_projective_tensor_power g r ℝ →ₗ[ℝ] ℝ, (∀ p ∈ S, ∀ z ∈ extend_matrix_subspace ℝ B, lv z - θ' (lift_paired_indices (X.pr p.2.1) * z) = θ z) →
      ∀ {β : ℂ → conjugate_point_condition G d e} {u}, AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → ∀ w,
        fderiv ℝ (fun t => F (fun p => X.s₂ p.2.1) θ' (β t)) u (I * w) =
          fderiv ℝ (fun t => F (fun p => X.s₁ p.2.1) θ (β t)) u w := fun θ θ' hθ β u hβ hS w => by
    have hu := hS.self_of_nhds
    have hz := directional_derivative_mem_subspace _ (fun i j => (matrix_analytic_comp_singleton measure_estimate_of_continuous_graph hβ hu i j u rfl).differentiableAt) y
      (hS.mono fun t ht => (W.pt _ ht).1) w
    rw [pri_104 _ _ a1 hβ hu, pri_104 _ _ a2 hβ hu, (directional_derivative_curve_components X hβ hu w).1, (directional_derivative_curve_components X hβ hu w).2, ← hθ _ hu _ hz, hlv,
      map_neg, map_sub, map_smul, bilinear_operation_skew (X.v _), map_neg, h_loc_12021 _ hz _ (W.pt _ hu).1, smul_eq_mul]
    ring
  have blo_104 : ∀ p ∈ S, lift_paired_indices (X.pr p.2.1) * lift_paired_indices (X.pr p.2.1) = -1 := fun p hp => (derivation_coordinate_eq_sum g _ (X.ana_103 p hp).2).2.1.1
  have hpos : ∀ p ∈ S, (invariant_form_coordinates (X.pr p.2.1)).PosDef := fun p hp => (derivation_coordinate_eq_sum g _ (X.ana_103 p hp).2).2.1.2.2
  let h_loc_9030 : is_projective_tensor_power g r ℝ →ₗ[ℝ] ℝ := χ ∘ₗ mulLeftLinearMap _ ℝ (lift_paired_indices (X.pr p0.2.1))
  have h_mem_2011 : ∀ p ∈ S, ∀ z ∈ extend_matrix_subspace ℝ B, h_loc_9030 (lift_paired_indices (X.pr p.2.1) * z) = -χ z := fun p hp z hz => by
    have := invariant_character_mul_eq_zero (commuting_matrix_polynomial_relation p0 hp0 p hp) χ fun γ => hinv γ _ ((W.pt p hp).2 z hz)
    rw [Matrix.sub_mul, map_sub, sub_eq_zero, ← Matrix.mul_assoc (lift_paired_indices (X.pr p.2.1)), blo_104 p hp, Matrix.neg_mul,
      Matrix.one_mul, map_neg] at this
    exact this
  have h_loc_20856 := @cr (lv - χ) (-h_loc_9030) fun p hp z hz => by
    rw [LinearMap.neg_apply, h_mem_2011 p hp z hz, neg_neg, LinearMap.sub_apply]
  have hφ := analytic_derivative_bound_holds G d e h S Γ hc hconn.isPreconnected _ (estimate_of_bounded_index _ (lv - χ) a1) (fun γ hγ p hp => by
      obtain ⟨h1, -, h2⟩ := X.law ⟨γ, hγ⟩ p hp
      have h3 := hχ ⟨γ, hγ⟩
      have h4 := hinv ⟨γ, hγ⟩ _ (W.pt p hp).1
      have h5 := extended_subspace_stable_under_mul W.trace_span_of_paired_scalars ⟨γ, hγ⟩ _ (W.pt p hp).1
      rw [Matrix.mul_sub, W.inv] at h4 h5
      show l (X.s₁ (act_on_analytic_coordinates γ p.2.1)) + (lv - χ) (X.v (act_on_analytic_coordinates γ p.2.1)) = l _ + _
      rw [h1, h2]
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, hlv, hby, h_loc_12021 _ (hb _) _ h5, smul_eq_mul] at h3 h4 ⊢
      linarith)
    (fun β u hβ hS => (solution_det_zero_of_cauchy_riemann u1 (h_loc_22814 _ _ a2 hβ hS.self_of_nhds)
      ((hβ.eventually_analyticAt.and hS.eventually_nhds).mono fun z hz => h_loc_20856 hz.1 hz.2)).ge) fun β hβ => by
      obtain ⟨C, hC⟩ := X.scaled_span_pow_mul_mem β hβ
      obtain ⟨C', hC'⟩ := bounded_integer_polynomial_estimate G g r d e h S Γ hc hconn X B W.trace_span_of_paired_scalars χ hinv
      have o : IsOpen matrix_point_compatibility := isOpen_lt continuous_const continuous_im
      have l1 := h_arg_3309 (fun u => (F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I)
        (fun u hu => (differentiable_at_of_cauchy_riemann (h_loc_22814 _ _ a1 (hβ.ana_103 u hu) (hβ.mem u hu)).differentiableAt
          (h_loc_22814 _ _ a2 (hβ.ana_103 u hu) (hβ.mem u hu)).differentiableAt (cr lv 0 (fun _ _ _ _ => sub_zero _) (hβ.ana_103 u hu)
            (Filter.mem_of_superset (o.mem_nhds hu) hβ.mem))).differentiableWithinAt)
        ⟨C * ∑ i, ∑ j, |l (single i j 1)|, fun u hu => by
          have : ((F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I).im =
              l (X.s₂ (β u).2.1) := by simp [F]
          rw [this, linear_functional_matrix_eq_sum l, mul_right_comm, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC u hu).2 i j) (abs_nonneg _)⟩
      have exists_square_decomposition_of_quartic : analytic_weight_condition_3 fun u => -χ (X.v (β u).2.1) := analytic_bound_of_quadratic_estimate
        (C := 2 * χ y ^ 2 + 2 * (|C'| * (2 * C + 2 * tensor_pairing (invariant_form_coordinates (X.pr p0.2.1)) y y))) fun u hu => by
          have hm := hβ.mem u hu
          have h1 := hC' _ hm _ (W.pt _ hm).1
          have h2 := (trace_quadratic_nonneg_and_eq_zero (hpos _ hm) (X.v (β u).2.1 + y)).1
          have h3 := (trace_quadratic_nonneg_and_eq_zero (hpos _ hm) (X.v (β u).2.1 - y)).1
          have h4 := (trace_quadratic_nonneg_and_eq_zero (hpos _ hm) y).1
          have h5 := (hC u hu).1
          have hk := one_le_integral_lift_1 hu
          rw [tensor_pairing_diagonal_invariant (commuting_matrix_polynomial_relation p0 hp0 _ hm) W.inv]
          rw [← tensor_pairing_eq_trace] at h3 h4
          have abv_100 : tensor_pairing (invariant_form_coordinates (X.pr (β u).2.1)) (X.v (β u).2.1 - y) (X.v (β u).2.1 - y) ≤
              (2 * C + 2 * tensor_pairing (invariant_form_coordinates (X.pr (β u).2.1)) y y) * exists_integral_lift_of_integer u := by
            have := le_mul_of_one_le_right h4 hk
            simp only [tensor_pairing_eq_trace, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_sub, trace_add, trace_sub] at h2 h5 this ⊢
            linarith
          have h7 := h1.trans (mul_le_mul (le_abs_self C') abv_100 h3 (abs_nonneg _))
          rw [map_sub] at h7
          nlinarith [sq_nonneg (χ (X.v (β u).2.1) - 2 * χ y), le_mul_of_one_le_right (sq_nonneg (χ y)) hk]
      intro ε hε
      obtain ⟨AnalyticPolynomials_1, h1⟩ := l1 (ε / 2) (half_pos hε)
      obtain ⟨DedekindArithmetic_10, h2⟩ := exists_square_decomposition_of_quartic (ε / 2) (half_pos hε)
      refine ⟨max AnalyticPolynomials_1 DedekindArithmetic_10, fun u hx hy => ?_⟩
      have h3 := (le_abs_self _).trans (h1 u hx ((le_max_left _ _).trans hy))
      have h4 := h2 u hx ((le_max_right _ _).trans hy)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h3
      simp only [F, LinearMap.sub_apply] at h3 ⊢
      linarith
  have hψ := derivation_eq_on_transcendence_basis G d e h S Γ hc hconn.isPreconnected _ (estimate_of_bounded_index _ (-h_loc_9030) a2) fun β hβ hS => by
    have h1 := h_loc_20856 hβ hS (-I)
    rw [mul_neg, I_mul_I, neg_neg, Filter.EventuallyEq.fderiv_eq (f := fun _ => _)
      (hS.mono fun t ht => hφ _ ht p0 hp0)] at h1
    simpa using h1
  have hz := invariant_on_matrix_extension W.comparison_of_bifiltration h_loc_9030 (h_loc_9030 ∘ₗ mulRightLinearMap _ ℝ (X.v p0.2.1)) (h_loc_9030 (X.v p0.2.1)) fun γ => by
    obtain ⟨h1, h2, -⟩ := X.law γ p0 hp0
    have h3 : l (X.s₂ (act_on_analytic_coordinates γ.1 p0.2.1)) + -h_loc_9030 (X.v (act_on_analytic_coordinates γ.1 p0.2.1)) = l _ + -h_loc_9030 _ :=
      hψ _ (hc.der_100 γ.1 γ.2 p0 hp0) p0 hp0
    rw [h1, h2, map_add] at h3
    show _ = _ - h_loc_9030 (integral_matrix_over_ring ℝ (X.π γ) * X.v p0.2.1)
    linarith
  have hz' : ∀ x ∈ extend_matrix_subspace ℝ B, χ x = 0 := fun x hx =>
    neg_eq_zero.1 ((h_mem_2011 p0 hp0 x hx).symm.trans (hz _ ((W.pt p0 hp0).2 x hx)))
  refine ⟨hz', fun p hp q hq => ?_⟩
  have h1 := (extend_matrix_subspace ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := hz _ h1
  have h3 := hz' _ h1
  have h4 := hφ p hp q hq
  have h5 := hψ p hp q hq
  rw [map_add, map_smul, smul_eq_mul, ← hlv]
  simp only [F, LinearMap.sub_apply, LinearMap.neg_apply, map_sub] at h2 h3 h4 h5 ⊢
  constructor <;> linarith

end is_admissible_matrix.holds_for_admissible_forms
