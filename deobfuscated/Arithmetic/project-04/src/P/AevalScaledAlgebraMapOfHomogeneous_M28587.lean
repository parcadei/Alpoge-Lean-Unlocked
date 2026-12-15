module
public import P.LevelAlgebraicRelationCondition_M93703

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem smul_period_apply (c : ℂ) (F : polynomial_index_space_1 g) (x : complex_coordinate_domain g) : (c • F).1 x = c * F.1 x := rfl

private theorem complement_jacobian_formula (F : polynomial_grid g → polynomial_index_space_1 g) (x : complex_coordinate_domain g) :
    (combine_polynomial_indices F).1 x = ((2 * Real.pi * I) ^ Fintype.card (upper_triangular_indices g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (holomorphic_subalgebra.complement_jacobian F).1 x) := rfl

private theorem SmoothDomainSurjection.torus_approximation_apply {M : ℕ} (Γ : SmoothDomainSurjection g M) (F : polynomial_index_space_1 g) (x : complex_coordinate_domain g) :
    (Γ.torus_approximation_of_linear_maps F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem point_value_eq_map_aeval (x : complex_coordinate_domain g) (F : polynomial_index_space_1 g) : holomorphic_subalgebra.value_1 x F = F.1 x := rfl

private theorem formal_series_relation_aeval_and_value {σ : Type} (v : σ → polynomial_index_space_1 g) (P : MvPolynomial σ ℚ) (x : complex_coordinate_domain g) :
    holomorphic_subalgebra.value_1 x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (holomorphic_subalgebra.value_1 x).toRingHom (algebraMap ℚ (polynomial_index_space_1 g)) v P
  rw [RingHom.ext_rat ((holomorphic_subalgebra.value_1 x).toRingHom.comp (algebraMap ℚ (polynomial_index_space_1 g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem aeval_scaled_algebra_map_of_homogeneous {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_residue_character (M : ℕ) : ‖residue_character_component M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [residue_character_component, h, norm_exp_ofReal_mul_I]

private theorem combine_polynomial_indices_smul (c : polynomial_grid g → ℂ) (F : polynomial_grid g → polynomial_index_space_1 g) :
    combine_polynomial_indices (fun s => c s • F s) = (∏ s, c s) • combine_polynomial_indices F := by
  have h : holomorphic_subalgebra.complement_jacobian (fun s => c s • F s) =
      algebraMap ℂ (polynomial_index_space_1 g) (∏ s, c s) * holomorphic_subalgebra.complement_jacobian F := by
    unfold holomorphic_subalgebra.complement_jacobian
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold combine_polynomial_indices
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem SmoothDomainSurjection.action_combined_polynomial_indices {M : ℕ} (Γ : SmoothDomainSurjection g M) (F : polynomial_grid g → polynomial_index_space_1 g) :
    combine_polynomial_indices (fun s => Γ.torus_approximation_of_linear_maps (F s)) =
      residue_character_component M ^ Γ.det_cases_1 • Γ.torus_approximation_of_linear_maps (combine_polynomial_indices F) := by
  apply Subtype.ext
  funext x
  have hj : (holomorphic_subalgebra.complement_jacobian fun s => Γ.torus_approximation_of_linear_maps (F s)).1 x =
      (holomorphic_subalgebra.complement_jacobian F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ) :=
    holomorphic_subalgebra.linear_approximation_eq_complement_jacobian Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (combine_polynomial_indices fun s => Γ.torus_approximation_of_linear_maps (F s)).1 x =
    residue_character_component M ^ Γ.det_cases_1 * (combine_polynomial_indices F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [complement_jacobian_formula, complement_jacobian_formula, hj, Γ.pointwise_residue_condition x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem SmoothDomainSurjection.theta_constant_transformation {M : ℕ} (Γ : SmoothDomainSurjection g M) (a : Der_100 g M) :
    theta_constant M a = residue_character_component M ^ Γ.exponent a • Γ.torus_approximation_of_linear_maps (theta_constant M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
  change (theta_constant M a).1 x = residue_character_component M ^ Γ.exponent a * (theta_constant M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [theta_coordinate_apply, theta_coordinate_apply]
  change _ = _ * (Γ.map x.1 none * theta_value_at_level M (matrix_of_coordinates (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.matrix_symmetry x, Γ.theta_value_eq_phase_mul _ hx a]
  ring

theorem SmoothDomainSurjection.rank_polynomial_permutation {M : ℕ} (Γ : SmoothDomainSurjection g M) (E : Fin g → Der_100 g M) :
    rank_index_polynomial M E =
      residue_character_component M ^ (Γ.determinant_correction_eq + ∑ i, Γ.exponent (E i)) • Γ.torus_approximation_of_linear_maps (rank_index_polynomial M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
  change (rank_index_polynomial M E).1 x = residue_character_component M ^ (Γ.determinant_correction_eq + ∑ i, Γ.exponent (E i)) *
    (rank_index_polynomial M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [theta_matrix_polynomial_eval, theta_matrix_polynomial_eval]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * theta_matrix_value M (matrix_of_coordinates (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.matrix_symmetry x, Γ.matrix_relation_of_row_factorization _ hx E]
  ring

theorem SmoothDomainSurjection.siegel_divergence_bound {M : ℕ} (Γ : SmoothDomainSurjection g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (f : Frame g M) :
    derivation_divergence M τ f = residue_character_component M ^ (Γ.det_cases_1 + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ matrix_size_bound_3 g * derivation_divergence M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, h_loc_24550, hx1⟩ := exists_siegel_lift_with_value hτ 1
  have key : frame_index M f = residue_character_component M ^ (Γ.det_cases_1 + ∑ s, Γ.exponent (f s)) •
      Γ.torus_approximation_of_linear_maps (frame_index M (Γ.perm ∘ f)) := by
    have hθ : (fun s => theta_constant M (f s)) =
        fun s => residue_character_component M ^ Γ.exponent (f s) • Γ.torus_approximation_of_linear_maps (theta_constant M (Γ.perm (f s))) :=
      funext fun s => Γ.theta_constant_transformation (f s)
    rw [frame_index, hθ, combine_polynomial_indices_smul, Γ.action_combined_polynomial_indices, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : polynomial_index_space_1 g => F.1 x) key
  change (frame_index M f).1 x = residue_character_component M ^ (Γ.det_cases_1 + ∑ s, Γ.exponent (f s)) *
    (frame_index M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [frame_index_apply, frame_index_apply] at h
  change _ = _ * (Γ.map x.1 none ^ matrix_size_bound_3 g * derivation_divergence M (matrix_of_coordinates (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.matrix_symmetry x, h_loc_24550, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem finite_matrix_of_complex_matrix (h : complex_matrix_condition) : polynomial_identity_condition_2 := by
  intro g
  obtain ⟨c, hc, h_loc_10644⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := h_loc_10644 M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.prod_equiv_1, hΓ, norm_pos_iff.2 (Γ.scalar_ne_zero_of_coord_ne_zero τ hτ),
    Γ.indexed_residue_compatibility, fun a => ?_, fun f => ?_⟩
  · rw [Γ.theta_value_eq_phase_mul τ hτ a, norm_mul, norm_mul, norm_pow, norm_residue_character, one_pow, one_mul]
  · rw [Γ.siegel_divergence_bound hτ f, norm_mul, norm_mul, norm_pow, norm_pow, norm_residue_character, one_pow, one_mul]

theorem derivation_matrix_mem (M : ℕ) (c : Der_100 g M) : theta_constant M c ∈ rational_polynomial_subalgebra g M := by
  rw [rational_polynomial_subalgebra, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem rank_index_mem_subalgebra (M : ℕ) (E : Fin g → Der_100 g M) :
    rank_index_polynomial M E ∈ rational_polynomial_subalgebra g M := by
  rw [rational_polynomial_subalgebra, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem residue_character_mem_subalgebra (M : ℕ) : algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M) ∈ rational_polynomial_subalgebra g M := by
  rw [rational_polynomial_subalgebra, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem theta_update_mem_subalgebra {M : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) (f : Frame g M)
    (i : polynomial_grid g) : combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i F) ∈ rational_polynomial_subalgebra g M := by
  rw [rational_polynomial_subalgebra, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem frame_index_mem_subalgebra (M : ℕ) (f : Frame g M) : frame_index M f ∈ rational_polynomial_subalgebra g M := by
  have h := theta_update_mem_subalgebra (derivation_matrix_mem M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem aeval_theta_constant (M : ℕ) (P : MvPolynomial (Der_100 g M) ℚ) :
    MvPolynomial.aeval (theta_constant (g := g) M) P ∈ rational_polynomial_subalgebra g M := by
  have h : MvPolynomial.aeval (theta_constant (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact derivation_matrix_mem M c

private theorem aeval_theta_constant_homogeneous (M : ℕ) {P : MvPolynomial (Der_100 g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : complex_coordinate_domain g) :
    (MvPolynomial.aeval (theta_constant M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (theta_value_at_level M (matrix_of_coordinates x.1)) P := by
  rw [← point_value_eq_map_aeval, formal_series_relation_aeval_and_value]
  simp only [theta_coordinate_apply]
  exact aeval_scaled_algebra_map_of_homogeneous hP (x.1 none) (theta_value_at_level M (matrix_of_coordinates x.1))

private theorem scaled_derivation_divergence (M : ℕ) (x : complex_coordinate_domain g) :
    (fun f => (frame_index M f).1 x) = (x.1 none ^ matrix_size_bound_3 g) • derivation_divergence M (matrix_of_coordinates x.1) := by
  funext f
  rw [frame_index_apply, Pi.smul_apply, smul_eq_mul]

theorem polynomial_condition_of_intermediate_field (h : eventual_level_conditions_at_multiples_of_four) : eventual_framed_cone_at_multiples_of_four := by
  intro g
  obtain ⟨M₀, h_loc_3537⟩ := h g
  refine ⟨M₀, fun M hM h_loc_1799 h4 => ?_⟩
  have hB := (h_loc_3537 M hM h_loc_1799 h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < matrix_size_bound_3 g := by
    unfold matrix_size_bound_3
    positivity
  have complex_function_pairing : ∀ f : Frame g M,
      frame_index M f ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition (matrix_size_bound_3 g) (frame_index M f) :=
    fun f => ⟨frame_index_mem_subalgebra M f, fun τ => derivation_divergence M τ f, frame_index_apply M f⟩
  have h_loc_21810 : period_degree_condition (matrix_size_bound_3 g * T) (MvPolynomial.aeval (theta_constant M) P) :=
    ⟨fun τ => MvPolynomial.aeval (theta_value_at_level M τ) P, aeval_theta_constant_homogeneous M hP⟩
  have h_loc_11806 : ∀ x : complex_coordinate_domain g, ‖(MvPolynomial.aeval (theta_constant M) P).1 x‖ ≤
      C * ‖fun f => (frame_index M f).1 x‖ ^ T := by
    intro x
    have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (matrix_size_bound_3 g * T) := by positivity
    calc ‖(MvPolynomial.aeval (theta_constant M) P).1 x‖
        = ‖x.1 none‖ ^ (matrix_size_bound_3 g * T) * ‖MvPolynomial.aeval (theta_value_at_level M (matrix_of_coordinates x.1)) P‖ := by
          rw [aeval_theta_constant_homogeneous M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (matrix_size_bound_3 g * T) * (C * ‖derivation_divergence M (matrix_of_coordinates x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (frame_index M f).1 x‖ ^ T := by
          rw [scaled_derivation_divergence, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (matrix_size_bound_3 g) T (frame_index M) (MvPolynomial.aeval (theta_constant M) P)
    complex_function_pairing hk (aeval_theta_constant M P) h_loc_21810 ⟨C, h_loc_11806⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, h_loc_24550, hx1⟩ := exists_siegel_lift_with_value hτ 1
  have hθ : ∀ c, (theta_constant M c).1 x = theta_value_at_level M τ c := fun c => by
    rw [theta_coordinate_apply, hx1, h_loc_24550, one_mul]
  have blo_104 : ∀ f, (frame_index M f).1 x = derivation_divergence M τ f := fun f => by
    rw [frame_index_apply, hx1, h_loc_24550, one_pow, one_mul]
  have h0 := congrArg (holomorphic_subalgebra.value_1 x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, formal_series_relation_aeval_and_value, hθ, blo_104] at h0
  exact h0

end w_arith.AbelianHeights_1
