import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.NumberFieldAbsoluteValueCondition_M33038
import P.AnalyticRealEstimate_M06464
import P.ValuationBoundOfDerivationStability_M19108

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.Z.PadicComplexValuation
open finite_scale_index finite_scale_index.Z finite_scale_index.Z.PadicComplexValuation Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.Z.Ari_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2)
variable {s : ℕ} {w : BoundedProjectionData s} {D : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {k : ℕ}
section
variable {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i ρ ρ' : ℕ} {g : Fin ρ → transform_compatible D.n ℂ}
  {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : LabelledRowArray s i ≃ Fin ρ ⊕ Fin ρ'} {T : Finset κ} {c₁ : κ} {p : complex_coordinate_condition D.n ℝ} {W : Set (complex_coordinate_condition D.n ℝ)}
lemma analytic_growth_bound_of_local_estimates (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cn : smooth_continuity_condition_2) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C C' : ℝ} {e e₀ e' m q : ℕ}
    (hm : ∀ (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (h : BoundedProjectionData s → ℂ) (f : LabelledRowArray s i → BoundedProjectionData s → ℂ) p, AnalyticAt ℂ A p → AnalyticAt ℂ h p →
      (∀ μ, AnalyticAt ℂ (f μ) p) → exists_auxiliary_polynomial_degree_bound A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (LabelledRowArray s i) * exists_auxiliary_polynomial_degree_bound (exists_uniformization_lattice s) f p)
    (tb : ∀ y ∈ W, ∃ t, differential_height_family_condition D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, projection_growth_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖exists_auxiliary_polynomial_degree_bound A (exists_complementary_rank_minor c g P σ z) w‖ ^ 2 ≤ C * sum_100 D y * x ^ e)
    (hj : ∀ t, differential_height_family_condition D t → ∃ (α : transform_compatible D.n ℚ) (i₀ : κ), BoundedPolynomialData D q α ∧ (∀ j, ‖exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt (c.cd p))) j‖ ≤ 1) ∧
      ∀ s (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (v : BoundedProjectionData s → BoundedProjectionData c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = c.cd p → 1 ≤ x →
        (∀ j, projection_growth_bound A i (fun w' => exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧ (∀ j, projection_growth_bound A i (fun w' => v w' j - c.cd p j) w x') ∧
          theta_family_height D θ 𝒯 (t *ᵥ c.pt (c.cd p)) * x' ^ (e * (k * (1 + 2 * T.card) + e₀)) ≤ C' * x ^ e') :
    exists_germ_in_orbit θ i c₁ W (assemble_coefficient_data θ g P σ T c₁ (c := c) (2 * (k * (1 + 2 * T.card) + e₀))) q (m * (2 * (k * (1 + 2 * T.card) + e₀))) e'
      fun y => |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'| * bilinear_indexed_matrix θ 𝒯 k (1 + 2 * T.card) y * sum_100 D y ^ e₀ := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨_, _, transfer_invariant_valuation_predicate, -⟩ := (cn D).2.2.2.2
  have analytic_real_estimate := PolynomialDifferentials_2.analytic_real_estimate
  intro z w a h v
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x bound_mono_left x1 analytic_bound_of_sum j => ?_⟩
  obtain ⟨x', h_arg_12999, h_arg_5328, norm_sq_mul_pow_le_sum_of_squares⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x bound_mono_left ((analytic_real_estimate D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (analytic_bound_of_sum j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (pt_mem_of_mem_chart h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w bound_mono_left analyticAt_const (analytic_at_complementary_minor (g := g) (P := P) (σ := σ) dyadic_quadratic_valuation_bound cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (pt_mem_of_mem_chart h))) T.card
  have := app_100 (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * exists_intermediate_field_with_indep_generators θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [exists_intermediate_field_with_indep_generators, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq Moc_103.valuation_witness_eq_eval_pderiv.symm))
    (transfer_invariant_valuation_predicate _ (pt_mem_of_mem_chart h)).1.le (transfer_invariant_valuation_predicate _ (pt_mem_of_mem_chart h)).2.1 Moc_103.valuation_witness_nonneg (zero_le_one.trans x1) (zero_le_one.trans h_arg_12999)
    (tb z w A x' a bound_mono_left (c.bij.1 _ h).2.symm v h_arg_12999 h_arg_5328) norm_sq_mul_pow_le_sum_of_squares
  refine (Eq.trans_le ?_ this).trans_eq (by unfold bilinear_indexed_matrix; change _ * (theta_family_height D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show exists_auxiliary_polynomial_degree_bound A (exists_complementary_rank_minor c g P σ z) w = _ from e1, assemble_coefficient_data, mul_pow, ← pow_mul]
  congr 1; ring

lemma weighted_section_norm_bound {F : (BoundedProjectionData s → BoundedProjectionData c.N) → BoundedProjectionData s → ℂ} {q m e : ℕ} {Ψ Ψ₁ : complex_coordinate_condition D.n ℝ → ℝ} (K : exists_germ_in_orbit θ i c₁ W F q m e Ψ) {ν : complex_coordinate_condition D.n ℝ → ℂ} {U : ℝ}
    (h : ∀ y ∈ D.X, Ψ y * ‖ν y‖ = Ψ₁ y ∧ 0 ≤ Ψ₁ y ∧ Ψ₁ y ≤ U) (j : ℕ) :
    exists_germ_in_orbit θ i c₁ W (fun z w => (F z w * ν (c.pt (z w))) ^ (j + 1)) q (m * (j + 1)) (e * (j + 1)) fun y => U ^ j * Ψ₁ y := fun z w a o v => by
  obtain ⟨α, i₀, dq, le, norm_sq_mul_pow_le_sum_of_squares⟩ := K z w a o v
  refine ⟨α, i₀, dq, le, fun A x bound_mono_left x1 analytic_bound_of_sum l => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ (pt_mem_of_mem_chart o)
  have := h2.trans h3
  by_cases n : θ (c.pt (z w)) c₁ = 0
  · rw [exists_intermediate_field_with_indep_generators, n, div_zero, mul_zero, norm_zero]; positivity
  have evr_100 := mul_le_mul_of_nonneg_right (norm_sq_mul_pow_le_sum_of_squares A x bound_mono_left x1 analytic_bound_of_sum c₁) (norm_nonneg (ν (c.pt (z w))))
  have blm_100 := mul_le_mul_of_nonneg_right (norm_sq_mul_pow_le_sum_of_squares A x bound_mono_left x1 analytic_bound_of_sum l) (norm_nonneg (ν (c.pt (z w))))
  rw [mul_assoc (x ^ e), h1, ← norm_mul] at evr_100 blm_100
  rw [exists_intermediate_field_with_indep_generators, div_self n, mul_one] at evr_100
  refine (Eq.trans_le ?_ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (evr_100.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) j) blm_100
    (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [← norm_pow, ← norm_mul]
  congr 1; ring
end
lemma exists_nonzero_twisted_power_sum (pow : differential_span_height_comparison) {Γ : Type} [Group Γ] {a : Γ → ℂ} {g : Γ → ℝ} {μ : Γ → Γ → ℂ} {B : ℝ} {S : ℕ} (symmetric_shear_conjugation : ∀ γ, 0 < g γ)
    (b : ∀ γ, ‖a γ‖ ≤ B * g γ) (a1 : a 1 ≠ 0) (h : ∀ δ γ, g γ * ‖μ δ γ‖ = g (δ⁻¹ * γ)) (exists_injective_matrix_extension : Summable g) (l : 2 * ∑' γ, g γ ≤ S * g 1) :
    ∃ δ j, j + 1 ≤ 8 * S ^ 2 ∧ ∑' γ, (a γ * μ δ γ) ^ (j + 1) ≠ 0 := by
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove (Set.range fun γ => ‖a γ‖ / g γ) := ⟨B, Set.forall_mem_range.2 fun γ => (div_le_iff₀ (symmetric_shear_conjugation γ)).2 (b γ)⟩
  have p := (div_pos (norm_pos_iff.2 a1) (symmetric_shear_conjugation 1)).trans_le (le_ciSup norm_sq_mul_pow_le_sum_of_squares 1)
  obtain ⟨δ, d⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  have e : ∀ γ, ‖a γ * μ δ γ‖ = ‖a γ‖ / g γ * g (δ⁻¹ * γ) := fun γ => by rw [← h, ← mul_assoc, div_mul_cancel₀ _ (symmetric_shear_conjugation γ).ne', norm_mul]
  have k : ∀ γ, ‖a γ * μ δ γ‖ ≤ 2 * (‖a δ‖ / g δ) * g (δ⁻¹ * γ) := fun γ =>
    (e γ).trans_le (mul_le_mul_of_nonneg_right ((le_ciSup norm_sq_mul_pow_le_sum_of_squares γ).trans (by linarith)) (symmetric_shear_conjugation _).le)
  have s1 := ((Equiv.mulLeft δ⁻¹).hasSum_iff.2 exists_injective_matrix_extension.hasSum).mul_left (2 * (‖a δ‖ / g δ))
  have s2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k s1.summable
  have q := (half_pos p).trans d
  obtain ⟨j, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := pow _ (fun γ => a γ * μ δ γ) δ S s2.of_norm (norm_pos_iff.1 ((mul_pos q (symmetric_shear_conjugation _)).trans_eq (e δ).symm))
    ((hasSum_le k s2.hasSum s1).trans (by rw [e, inv_mul_cancel]; nlinarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero eventually_eq_of_equal_invariants.ne'
  exact ⟨δ, j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩
variable {C : D.LevelIndexedCoordinateFamily}
lemma exists_uniform_theta_exponent (cn : smooth_continuity_condition_2) (weighted_norm_sq_invariant : number_field_valuation_bound) (exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) {e : ℕ} {u : D.norm_kronecker_eq_mul 3 → ℝ} (exists_injective_matrix_extension : Summable u)
    (hu : ∀ y ∈ D.X, ∀ γ : D.norm_kronecker_eq_mul 3, sum_100 D (arithmeticAction_1 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ) (n : ℕ) (C₀ : ℝ) (C0 : 0 ≤ C₀) :
    ∃ u, coordinate_function_condition D (fun y => C₀ * bilinear_indexed_matrix (C.θ 3) (C.𝒯 3) k n y * sum_100 D y ^ e) e u := by
  obtain ⟨C₁, h⟩ := weighted_norm_sq_invariant D _ _ _ k (def_100 C) exists_valuation_comparison_family (e + n)
  have symmetric_shear_conjugation : ∀ y, 0 ≤ sum_100 D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((symmetric_shear_conjugation _).trans (hu _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (bilinear_index_nonneg n)) (symmetric_shear_conjugation y), exists_injective_matrix_extension.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have def_101 := analytic_on_complex_ball.P.one_le_log_norm_discr_sum (arithmeticAction_1 δ y)
  have ist_100 : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k := le_add_of_nonneg_right (by unfold analytic_on_complex_ball.sum_100; positivity)
  have evr_100 : bilinear_indexed_matrix (C.θ 3) (C.𝒯 3) k n y * (1 + ‖arithmeticAction_1 δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [bilinear_indexed_matrix, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ def_101 (e.le_add_right n)) (pow_le_pow_right₀ ist_100 (n.le_add_left e))
      (by positivity) (by positivity)) Moc_103.valuation_witness_nonneg
  have blm_100 := (le_mul_of_one_le_right (bilinear_index_nonneg n) (one_le_pow₀ def_101)).trans evr_100
  simp only [fun γ : D.norm_kronecker_eq_mul 3 => indexed_matrix_action cn (def_100 C) exists_valuation_comparison_family γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left blm_100 C0) (hu y m γ) (symmetric_shear_conjugation _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.norm_kronecker_eq_mul 3)⁻¹, fun γ => ?_⟩
  have := hu _ (rescaled_vector_mem d m) (γ * (⟨δ, d⟩ : D.norm_kronecker_eq_mul 3)⁻¹)
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, show (γ * (⟨δ, d⟩ : D.norm_kronecker_eq_mul 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (bilinear_index_nonneg n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left evr_100 C0) (u0 _)

lemma translated_series_bound {Ψ : complex_coordinate_condition D.n ℝ → ℝ} {e : ℕ} {u : D.norm_kronecker_eq_mul 3 → ℝ} (J : coordinate_function_condition D Ψ e u) (δ : D.norm_kronecker_eq_mul 3) {V : ℝ} (v : 0 ≤ V) :
    (coordinate_function_condition D (fun y => V * Ψ (arithmeticAction_1 δ.1 y)) e fun γ => V * u (δ * γ)) ∧ ∀ y ∈ D.X, Ψ (arithmeticAction_1 δ.1 y) ≤ ∑' γ, u γ := by
  obtain ⟨a, b, d, h⟩ := J
  refine ⟨⟨fun y => mul_nonneg v (a _), ((Equiv.mulLeft δ).summable_iff.2 b).mul_left V, fun γ => mul_nonneg v (d _), fun y m => ?_⟩,
    fun y m => (h y m).2.elim fun ε k => (k δ).trans (b.le_tsum _ fun _ _ => d _)⟩
  simp only [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply]
  exact ⟨fun γ => (mul_le_mul_of_nonneg_left ((h y m).1 (δ * γ)) v).trans_eq (by ring),
    (h y m).2.imp fun ε k γ => mul_le_mul_of_nonneg_left ((k (δ * γ)).trans_eq (by rw [mul_assoc])) v⟩
section
variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {F : (BoundedProjectionData s → BoundedProjectionData c.N) → BoundedProjectionData s → ℂ} {Ψ : complex_coordinate_condition D.n ℝ → ℝ}
  {u : D.norm_kronecker_eq_mul 3 → ℝ} {p : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} (K : exists_germ_in_orbit (C.θ 3) i c₁ (D.analytic_sequence_of_auxiliary_hypotheses U p) F q m e' Ψ) (J : coordinate_function_condition D Ψ e u)
  (L : Sig_100 M 𝒜) (exists_preimage_of_mem_degree_zero : 𝒜 0 = 1) (local_orbit_comparison : ∀ α, BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L exists_preimage_of_mem_degree_zero local_orbit_comparison p1
lemma analytic_germ_comparison_1 {R : ℕ} (hR : m + i + e' ≤ R) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, monodromy_comparison_condition c (C.θ 3) c₁ p I z →
      ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F (mul_vec_affine_eq c γ z) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I) ≠ 0) :
    absolute_value_index_condition R (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (optional_basis_element L C).model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨Ξ, h_loc_23822⟩ : ∃ Ξ : (BoundedProjectionData s → _) → BoundedProjectionData s → ℂ, ∀ β w z, AffineLieMorphism c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F (mul_vec_affine_eq c γ z) w :=
    ⟨fun β w => ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F (mul_vec_affine_eq c γ (Classical.epsilon fun z => AffineLieMorphism c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.lift_unique_of_jacobian L uniform_points_of_dehomogenization_2 (Classical.epsilon_spec (p := fun z => AffineLieMorphism c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        series_eq_sum_homogeneous f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, hR, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (norm_kronecker_eq_mul D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul hp p0 hT h n m x0 e
    refine ⟨fun β' k => (h_loc_23822 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (h_loc_23822 β w z l).symm, ?_, fun A x bound_mono_left x1 analytic_bound_of_sum j => ?_⟩
    · obtain ⟨v, sum_mul_map_sub_sum, wed_100⟩ := exists_summable_local_majorant K J L exists_preimage_of_mem_degree_zero local_orbit_comparison p1 h l
      obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 (wed_100.and l)
      exact (analytic_at_tsum_of_norm_le tendsto_inv_pow_at_top_zero sum_mul_map_sub_sum (fun γ => homogeneous_term_ball_bound f2 fun w' k => ⟨analytic_at_affine_action γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (affine_action_mem_and_point_eq γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (h_loc_23822 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (pt_mem_of_mem_chart l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.norm_kronecker_eq_mul M => (⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩ : D.norm_kronecker_eq_mul 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [h_loc_23822 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (signed_level_set_estimate K J.1 L exists_preimage_of_mem_degree_zero local_orbit_comparison l bound_mono_left x1 analytic_bound_of_sum j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := filtered_rational_section_of_twist (c := c) uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul L exists_preimage_of_mem_degree_zero hp p0 h e
  rw [h_loc_23822 β _ z l, e1]
  exact nz z b

end
end PolynomialMethods.Z.PadicComplexValuation
