import P.MemOfCoordinateExtension_M83225

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.AnalyticDerivative_5
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation Sym_100.B finite_scale_index.N.AnalyticDerivatives
variable {D : IsHypersurfacePresentation}

theorem block_action_eq_add_imaginary {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) {ξ : complex_coordinate_condition D.n ℂ} (e : D.pm y *ᵥ ξ = ξ) :
    D.e2 ξ * D.pm y = D.pm y ∧ D.e2 ξ *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y + I • ξ := by
  have a : ad D.L ℂ ξ * D.pm y = 0 := ad_mul_projection_eq_zero (mem_of_coordinate_extension h) e
  have b : ad D.L ℂ ξ *ᵥ block_mem_lie_algebra_iff y = I • ξ := by rw [ad_mul_vec_eq_neg_swap, eigenvalue_neg_i_of_fixed_vector (mem_of_coordinate_extension h) e, neg_smul, neg_neg]
  constructor
  · rw [e2, add_mul, add_mul, one_mul, smul_mul_assoc, pow_two, mul_assoc, a, mul_zero, smul_zero, add_zero, add_zero]
  · rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, ad_mul_vec_self_1, smul_zero,
      smul_zero, add_zero]

variable (y₀ y₁ : complex_coordinate_condition D.n ℝ)
def transfer_derivation_bounds (g : transform_compatible D.n ℂ) : transform_compatible D.n ℂ := (scaled_mul_mem_filtration D.L ℂ)⁻¹ * gᵀ * scaled_mul_mem_filtration D.L ℂ
def M (g : transform_compatible D.n ℂ) : transform_compatible D.n ℂ := D.pm y₁ * transfer_derivation_bounds g * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)
def Φ (g : transform_compatible D.n ℂ) : complex_coordinate_condition D.n ℂ := I • ((M y₀ y₁ g)⁻¹ *ᵥ ((D.pm y₁ * transfer_derivation_bounds g) *ᵥ block_mem_lie_algebra_iff y₀))
theorem coordinate_evaluation_condition : (scaled_mul_mem_filtration D.L ℂ)⁻¹ * scaled_mul_mem_filtration D.L ℂ = 1 := nonsing_inv_mul _ (killing_det_ne_zero (R := ℂ) D.mem).isUnit
theorem ad_action_eq_commutator : transfer_derivation_bounds (1 : transform_compatible D.n ℂ) = 1 := by rw [transfer_derivation_bounds, transpose_one, mul_one, coordinate_evaluation_condition]
theorem specialize_at_vanishing_parameter {g : transform_compatible D.n ℂ} (a : ProductFieldAutomorphism D g) : g * transfer_derivation_bounds g = 1 := mul_eq_one_comm.1 (by
  rw [transfer_derivation_bounds, mul_assoc, mul_assoc, ← mul_assoc gᵀ, automorphism_preserves_form a, coordinate_evaluation_condition])
theorem ht (t : ℂ) (Z : complex_coordinate_condition D.n ℂ) : transfer_derivation_bounds (1 + t • ad D.L ℂ Z) = 1 - t • ad D.L ℂ Z := by
  rw [transfer_derivation_bounds, transpose_add, transpose_one, transpose_smul, mul_assoc, add_mul, one_mul, smul_mul_assoc,
    eq_neg_of_add_eq_zero_left (ad_skew_adjoint_1 Z), mul_add, mul_smul_comm, mul_neg, ← mul_assoc, coordinate_evaluation_condition, one_mul, smul_neg,
    sub_eq_add_neg]
theorem padic_series_coeff (x : Mie_100 D.n) : theta_conjugation_relation (analytic_at_subalgebra x) fun g : Mie_100 D.n => D.pm y₁ * transfer_derivation_bounds g :=
  (theta_conjugation_relation.const _).mul (((theta_conjugation_relation.const _).mul (theta_conjugation_relation.trdeg_of_independent_coordinate_polynomials (A := fun g : Mie_100 D.n => g) fun i j =>
    Sym_100.AnalyticDerivatives_1.exists_uniform_residue_bound (Φ := fun g : Mie_100 D.n => g) analyticAt_id i j)).mul (theta_conjugation_relation.const _))
theorem scaled_different_family (x : Mie_100 D.n) : theta_conjugation_relation (analytic_at_subalgebra x) fun g : Mie_100 D.n => M y₀ y₁ g := ((padic_series_coeff y₁ x).mul (theta_conjugation_relation.const _)).add (theta_conjugation_relation.const _)
variable {y₀ y₁}
theorem theta_conjugation_inverse_matrix {x : Mie_100 D.n} (d : (M y₀ y₁ x).det ≠ 0) : theta_conjugation_relation (analytic_at_subalgebra x) fun g : Mie_100 D.n => (M y₀ y₁ g)⁻¹ :=
  fun i j => Sym_100.AnalyticDerivatives_1.analytic_at_matrix_inverse_entry (F := fun g : Mie_100 D.n => M y₀ y₁ g) (scaled_different_family y₀ y₁ x) d i j
theorem analytic_at_of_det_ne_zero {x : Mie_100 D.n} (d : (M y₀ y₁ x).det ≠ 0) : AnalyticAt ℂ (E := Mie_100 D.n) (Φ y₀ y₁) x :=
  analytic_germ_iff_analytic_at.1 (((theta_conjugation_inverse_matrix d).aeval_preserves_congruence ((padic_series_coeff y₁ x).aeval_preserves_congruence (local_section_family_1.const _))).smul I)

variable (h₀ : y₀ ∈ D.X)
include h₀
theorem FreeGradedGenerators : M y₀ y₀ 1 = 1 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := principal_map_idempotent (mem_of_coordinate_extension h₀)
  rw [M, ad_action_eq_commutator]
  linear_combination (norm := noncomm_ring) s₀ + s₀
theorem chart_apply_one_add_smul_ad (t : ℂ) (Z : complex_coordinate_condition D.n ℂ) :
    Φ y₀ y₀ (1 + t • ad D.L ℂ Z) = 0 + t • (M y₀ y₀ (1 + t • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z := by
  have p : D.pm y₀ * ad D.L ℂ (block_mem_lie_algebra_iff y₀) = -I • D.pm y₀ := map_mod_principal_mul (mem_of_coordinate_extension h₀)
  have p' : D.pm y₀ *ᵥ block_mem_lie_algebra_iff y₀ = 0 := transformed_matrix_kills_kernel (ad_mul_vec_self_1 _)
  have := I_mul_I
  rw [Φ, ht, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, ad_mul_vec_eq_neg_swap Z, mulVec_sub, p', mulVec_smul, mulVec_neg,
    mulVec_mulVec Z, p, smul_mulVec, zero_sub, smul_neg, neg_neg, mulVec_smul, mulVec_smul]
  match_scalars
  grind
theorem fderiv_coordinate_map (Z : complex_coordinate_condition D.n ℂ) : fderiv ℂ (E := Mie_100 D.n) (Φ y₀ y₀) (1 : transform_compatible D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z := by
  have d : (M y₀ y₀ 1).det ≠ 0 := by rw [FreeGradedGenerators h₀, det_one]; exact one_ne_zero
  have l : ∀ A B : Mie_100 D.n, (M y₀ y₀ A).det ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ => (M y₀ y₀ (A + t • B))⁻¹ *ᵥ D.pm y₀ *ᵥ Z) 0 := fun A B d =>
    DifferentiableAt.comp 0 (g := fun g : Mie_100 D.n => (M y₀ y₀ g)⁻¹ *ᵥ D.pm y₀ *ᵥ Z) (f := fun t : ℂ => A + t • B) (by
      rw [zero_smul, add_zero]
      exact (analytic_germ_iff_analytic_at.1 ((theta_conjugation_inverse_matrix d).aeval_preserves_congruence (local_section_family_1.const _))).differentiableAt) (by fun_prop)
  refine (fderiv_block_component (analytic_at_of_det_ne_zero d).differentiableAt (l (1 : transform_compatible D.n ℂ) (ad D.L ℂ Z) d) fun t => chart_apply_one_add_smul_ad h₀ t Z).trans ?_
  change (M y₀ y₀ (1 + (0 : ℂ) • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z = _
  rw [zero_smul, add_zero, FreeGradedGenerators h₀, inv_one, one_mulVec]
theorem addition_formula_derivatives (h₁ : y₁ ∈ D.X) {g : transform_compatible D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) :
    D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g ∧ D.pm y₁ *ᵥ transfer_derivation_bounds g *ᵥ (block_mem_lie_algebra_iff y₀ + I • Φ y₀ y₁ g) = 0 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := principal_map_idempotent (mem_of_coordinate_extension h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := principal_map_idempotent (mem_of_coordinate_extension h₁)
  have e : M y₀ y₁ g *ᵥ Φ y₀ y₁ g = I • D.pm y₁ *ᵥ transfer_derivation_bounds g *ᵥ block_mem_lie_algebra_iff y₀ := by
    rw [Φ, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, mulVec_mulVec]
  have c : M y₀ y₁ g * D.pm y₀ = D.pm y₁ * M y₀ y₁ g := by
    rw [M]
    linear_combination (norm := noncomm_ring) (D.pm y₁ * transfer_derivation_bounds g - (1 - D.pm y₁)) * s₀ - s₁ * (transfer_derivation_bounds g * D.pm y₀ - (1 - D.pm y₀))
  have a : D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d (by
    rw [mulVec_sub, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, s₁, sub_self]))
  refine ⟨a, ?_⟩
  rw [M, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y₀), a, one_mulVec, sub_self,
    mulVec_zero, add_zero] at e
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
theorem aeval_preserves_congruence (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₁ : y₁ ∈ D.X) {g : transform_compatible D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) (a : ProductFieldAutomorphism D g) {y : complex_coordinate_condition D.n ℝ}
    (t : D.PeriodUniformization (Φ y₀ y₁ g) y₀ y) : real_pair_transform_condition D g y₁ y := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := addition_formula_derivatives h₀ h₁ d
  obtain ⟨m1, dot_product_singleton_words⟩ := block_action_eq_add_imaginary h₀ shifted_commutator_sandwich_eq_zero
  obtain ⟨-, n, -, c⟩ := (weighted_projectors_mul_inverse D).2.2 y₀ h₀
  have b := matrix_condition_mul_1 (product_automorphism_inv a (specialize_at_vanishing_parameter a)) ((weighted_projectors_mul_inverse D).1 _ (n _ shifted_commutator_sandwich_eq_zero))
  refine ((c _ _ b (real_pair_transform_of_vanishing h₀ h₁ b (by rw [mul_assoc, mul_assoc, m1, ← mul_assoc]; exact d)
    (by rwa [← mulVec_mulVec, dot_product_singleton_words]))).2.1 g y a).2 ?_
  rw [← mul_assoc, specialize_at_vanishing_parameter a, one_mul]
  exact t

omit h₀
theorem mem_of_iterate_smul_relation : continuous_measure_condition_2 := fun ch weighted_projectors_mul_inverse D y₀ h₀ y₁ h₁ => by
  obtain ⟨-, -, d1, op⟩ := ((ch D).1 y₀ h₀).2 y₁ h₁
  have d : (M y₀ y₁ 1).det ≠ 0 := by rwa [M, ad_action_eq_commutator, mul_one]
  refine ⟨Φ y₀ y₁, analytic_at_of_det_ne_zero d, fun Z e => e ▸ fderiv_coordinate_map h₀ Z, fun O hO => ?_⟩
  have ev : ∀ᶠ g in 𝓝 (1 : transform_compatible D.n ℂ), (M y₀ y₁ g).det ≠ 0 :=
    (Sym_100.AnalyticDerivatives_1.analytic_at_det_2 (F := fun g : Mie_100 D.n => M y₀ y₁ g) (scaled_different_family y₀ y₁ (1 : transform_compatible D.n ℂ))).continuousAt.eventually_ne d
  have e1 : Φ y₀ y₁ 1 = D.co y₀ y₁ := by rw [Φ, M, ad_action_eq_commutator, mul_one, co]
  have T : Tendsto (Φ y₀ y₁) (𝓝 1) (𝓝[{ξ | D.pm y₀ *ᵥ ξ = ξ}] D.co y₀ y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← e1]; exact (analytic_at_of_det_ne_zero d).continuousAt, ev.mono fun g d => (addition_formula_derivatives h₀ h₁ d).1⟩
  filter_upwards [ev, T (op _ (inter_mem hO self_mem_nhdsWithin))] with g d m a
  obtain ⟨y, ⟨o, hy⟩, e⟩ := m
  exact ⟨y, o, aeval_preserves_congruence h₀ weighted_projectors_mul_inverse h₁ d a (e ▸ (((ch D).1 y₀ h₀).2 y hy).2.1), e⟩

end finite_scale_index.N.AnalyticDerivative_5
