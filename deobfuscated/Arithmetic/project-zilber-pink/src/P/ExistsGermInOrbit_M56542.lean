import P.AevalPreservesCongruence_M19918
import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PadicComplexValuation
open Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.Z.Ari_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2)
variable {s : ℕ} {w : BoundedProjectionData s} {D : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {z : BoundedProjectionData s → BoundedProjectionData c.N} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {k i ρ ρ' : ℕ} {g : Fin ρ → transform_compatible D.n ℂ} {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : LabelledRowArray s i ≃ Fin ρ ⊕ Fin ρ'}
  {T : Finset κ} {c₁ : κ} {p y : complex_coordinate_condition D.n ℝ} {W : Set (complex_coordinate_condition D.n ℝ)}

lemma app_100 {a t x g E V C C' X X' : ℝ} {τ k e₀ e e' : ℕ} (t0 : 0 ≤ t) (ta : t ≤ a) (x0 : 0 ≤ x) (commute_ad : x ≤ E * a ^ τ) (symmetric_shear_conjugation : 0 ≤ g)
    (g1 : g ≤ 1) (inverse_matrix_relations : 0 ≤ E) (first_variable_not_mem_ideal : 0 ≤ X) (exists_minor_with_bounded_coordinates_1 : 0 ≤ X') (evr_100 : V ^ 2 ≤ C * g * X' ^ e)
    (blm_100 : E * X' ^ (e * (k * (1 + 2 * τ) + e₀)) ≤ C' * X ^ e') : t * x ^ 2 * V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤
      |C| ^ (k * (1 + 2 * τ) + e₀) * |C'| * X ^ e' * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by
  have a0 := t0.trans ta
  have h1 : V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤ (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg V) (evr_100.trans (by gcongr; exact le_abs_self C)) _
  have h2 : a * g ^ k ≤ 1 + a ^ 2 * g ^ k := by
    nlinarith [pow_le_one₀ (n := k) symmetric_shear_conjugation g1, mul_nonneg (pow_nonneg symmetric_shear_conjugation k) (sq_nonneg (a - 1)), mul_nonneg (pow_nonneg symmetric_shear_conjugation k) a0]
  have h3 := blm_100.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg first_variable_not_mem_ideal e'))
  calc _ ≤ a * (E * a ^ τ) ^ 2 * (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) :=
        mul_le_mul (by gcongr) h1 (by rw [pow_mul]; positivity) (by positivity)
    _ = |C| ^ (k * (1 + 2 * τ) + e₀) * (E * X' ^ (e * (k * (1 + 2 * τ) + e₀))) * (E * (a * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by ring
    _ ≤ |C| ^ (k * (1 + 2 * τ) + e₀) * (|C'| * X ^ e') * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by gcongr
    _ = _ := by ring
variable (θ g P σ T c₁) in
def assemble_coefficient_data (n : ℕ) (z : BoundedProjectionData s → BoundedProjectionData c.N) (w : BoundedProjectionData s) : ℂ :=
  θ (c.pt (z w)) c₁ * (∏ j ∈ T, θ (c.pt (z w)) j) ^ 2 * exists_auxiliary_polynomial_degree_bound (exists_uniformization_lattice s) (exists_complementary_rank_minor c g P σ z) w ^ n
variable (θ 𝒯 k) in
def bilinear_indexed_matrix (n : ℕ) (y : complex_coordinate_condition D.n ℝ) : ℝ := theta_family_height D θ 𝒯 y * (1 + ‖θ y‖ ^ 2 * sum_100 D y ^ k) ^ n
lemma bilinear_index_nonneg (n : ℕ) : 0 ≤ bilinear_indexed_matrix θ 𝒯 k n y := mul_nonneg Moc_103.valuation_witness_nonneg (by unfold analytic_on_complex_ball.sum_100; positivity)
lemma indexed_matrix_action (cn : smooth_continuity_condition_2) (b : D.Base 3 θ 𝒯) (exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => θ y i) {γ} (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) (n : ℕ) :
    bilinear_indexed_matrix θ 𝒯 k n (arithmeticAction_1 γ y) = bilinear_indexed_matrix θ 𝒯 k n y := by
  rw [bilinear_indexed_matrix, bilinear_indexed_matrix, PolynomialDifferentials_2.theta_height_invariant b m h, Moc_103.quadratic_matrix_transformation exists_valuation_comparison_family h m, ← (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (Moc_103.algebraic_adjoin_of_dimension_gap h) m).2.2, norm_smul, norm_pow]
  congr 3; ring
lemma assemble_coefficient_data_congr (n : ℕ) (z z' : BoundedProjectionData s → BoundedProjectionData c.N) (w : BoundedProjectionData s) (e : z =ᶠ[𝓝 w] z') : assemble_coefficient_data θ g P σ T c₁ n z w = assemble_coefficient_data θ g P σ T c₁ n z' w := by
  rw [assemble_coefficient_data, assemble_coefficient_data, e.self_of_nhds, auxiliary_degree_bound_congr fun μ => e.mono fun w' h => ?_]
  unfold exists_complementary_rank_minor
  cases σ μ <;> simp only [Sum.elim_inl, Sum.elim_inr, h]
lemma analytic_at_chart_comp (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) {f : complex_coordinate_condition D.n ℝ → ℂ} (h : f ∈ D.affine_pullback_mem) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) :
    AnalyticAt ℂ (fun w => f (c.pt (z w))) w := (dyadic_quadratic_valuation_bound D c).elim fun _ q => ((q.2.2.2 f).1 h.1 _ m).comp a
lemma analytic_at_complementary_minor (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cn : smooth_continuity_condition_2) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) (μ : LabelledRowArray s i) : AnalyticAt ℂ (exists_complementary_rank_minor c g P σ z μ) w := by
  unfold exists_complementary_rank_minor
  cases σ μ
  exacts [analytic_at_chart_comp dyadic_quadratic_valuation_bound (analytic_on_complex_ball.P.automorphy_factor_mem cn _) a m, AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _]
lemma analytic_at_assemble_coefficient_data (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cn : smooth_continuity_condition_2) (b : D.Base 3 θ 𝒯) (n : ℕ) (z : BoundedProjectionData s → BoundedProjectionData c.N) (w : BoundedProjectionData s) (a : AnalyticAt ℂ z w)
    (m : z w ∈ c.Ω) : AnalyticAt ℂ (assemble_coefficient_data θ g P σ T c₁ n z) w :=
  ((analytic_at_chart_comp dyadic_quadratic_valuation_bound (b.integral_of_derivation_valuation_bounds c₁) a m).mul ((Finset.analyticAt_fun_prod T fun j _ => analytic_at_chart_comp dyadic_quadratic_valuation_bound (b.integral_of_derivation_valuation_bounds j) a m).pow 2)).mul
    ((analytic_at_auxiliary_polynomial analyticAt_const (analytic_at_complementary_minor dyadic_quadratic_valuation_bound cn a m)).pow n)
variable (θ i c₁ W) in
def exists_germ_in_orbit (F : (BoundedProjectionData s → BoundedProjectionData c.N) → BoundedProjectionData s → ℂ) (q m e : ℕ) (Ψ : complex_coordinate_condition D.n ℝ → ℝ) : Prop := ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω →
  (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → ∃ α i₀, BoundedPolynomialData D q α ∧ (∀ j, ‖exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (c.pt (z w))) j‖ ≤ 1) ∧ ∀ A (x : ℝ),
    AnalyticAt ℂ A w → 1 ≤ x → (∀ j, projection_growth_bound A i (fun w' => exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (c.pt (z w'))) j) w x) →
      ∀ j, ‖(of (A w)).det ^ m * F z w * exists_intermediate_field_with_indep_generators θ c₁ (c.pt (z w)) j‖ ≤ x ^ e * Ψ (c.pt (z w))
lemma analytic_growth_bound_of_local_estimates (intermediate_field_analytic_condition_holds : intermediate_field_analytic_condition_1) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cn : smooth_continuity_condition_2) (analytic_real_estimate : analytic_chart_action_and_jacobian_identity) (tendsto_diagonal_of_uniform : normalized_witness_ratio_conditions) (b : D.Base 3 θ 𝒯) (exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => θ y i)
    (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C : ℝ} {e : ℕ} (tb : ∀ y ∈ W, ∃ t, differential_height_family_condition D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, projection_growth_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖exists_auxiliary_polynomial_degree_bound A (exists_complementary_rank_minor c g P σ z) w‖ ^ 2 ≤ C * sum_100 D y * x ^ e)
    (e₀ : ℕ) : ∃ (n q m e' : ℕ) (C₀ : ℝ), 0 < q ∧ 0 ≤ C₀ ∧
      exists_germ_in_orbit θ i c₁ W (assemble_coefficient_data θ g P σ T c₁ n) q m e' fun y => C₀ * bilinear_indexed_matrix θ 𝒯 k (1 + 2 * T.card) y * sum_100 D y ^ e₀ := by
  obtain ⟨m, hm⟩ := intermediate_field_analytic_condition_holds s i
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨q, e', C', q0, hj⟩ := tendsto_diagonal_of_uniform D κ θ 𝒯 k b exists_valuation_comparison_family c _ p1 i (e * (k * (1 + 2 * T.card) + e₀))
  obtain ⟨_, _, transfer_invariant_valuation_predicate, -⟩ := (cn D).2.2.2.2
  refine ⟨2 * (k * (1 + 2 * T.card) + e₀), q, m * (2 * (k * (1 + 2 * T.card) + e₀)), e',
    |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'|, q0, by positivity, fun z w a h v => ?_⟩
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

variable {C : D.LevelIndexedCoordinateFamily} {M a : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ} {c₀ : Fin (C.r M)}
  {β : BoundedProjectionData s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ}
lemma right_frame_restriction (h : 𝒜 0 = 1) (c₁ : Fin (C.r 3)) (y : complex_coordinate_condition D.n ℝ) :
    (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ y ∘ fun j => .inr (0, c₁, j)) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y :=
  congrArg (exists_intermediate_field_with_indep_generators (C.θ 3) c₁) ((congrArg (aeval_preserves_congruence D · y) h).trans (one_action_eq y))
lemma signed_level_set_estimate {c₁ : Fin (C.r 3)} {F : (BoundedProjectionData s → BoundedProjectionData c.N) → BoundedProjectionData s → ℂ} {q m e : ℕ} {Ψ : complex_coordinate_condition D.n ℝ → ℝ} (K : exists_germ_in_orbit (C.θ 3) i c₁ W F q m e Ψ)
    (h_ne_zero_388 : ∀ y, 0 ≤ Ψ y) (L : Sig_100 M 𝒜) (exists_preimage_of_mem_degree_zero : 𝒜 0 = 1) (local_orbit_comparison : ∀ α, BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i)
    (h : AffineLieMorphism c z 𝒜 c₀ β w) {A} {x : ℝ} (bound_mono_left : AnalyticAt ℂ A w) (x1 : 1 ≤ x) (analytic_bound_of_sum : ∀ j, ‖β w j‖ ≤ 1 → projection_growth_bound A i (fun w => β w j) w x)
    (j : Fin (C.r 3)) {γ} (hγ : γ ∈ D.norm_kronecker_eq_mul M) :
    ‖(of (A w)).det ^ m * homogeneous_term_weight c W F (mul_vec_affine_eq c γ z) w * β w (.inr (0, c₁, j))‖ ≤ x ^ e * Ψ (arithmeticAction_1 γ (c.pt (z w))) := by
  rw [← (affine_action_mem_and_point_eq hγ h.self_of_nhds.2.1).2]
  replace h := h.aeval_preserves_congruence L hγ
  generalize mul_vec_affine_eq c γ z = z at h ⊢
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := h.self_of_nhds
  unfold homogeneous_term_weight
  split_ifs with v
  · obtain ⟨α, i₀, dq, le, norm_sq_mul_pow_le_sum_of_squares⟩ := K z w a1 a2 v
    obtain ⟨l, δ, d, rfl⟩ := local_orbit_comparison α dq
    have e := fun j => h.mono fun w' k => (congrFun k.2.2.2 (.inr (l, i₀, j))).symm.trans (theta_representative_formula (symplectic_similitude_product_transport L l) d (pt_mem_of_mem_chart k.2.1) i₀ j).symm
    rw [← le_one_sub_inv_mul, show weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ _ _ = _ from congrFun (right_frame_restriction exists_preimage_of_mem_degree_zero c₁ _) j]
    exact norm_sq_mul_pow_le_sum_of_squares A x bound_mono_left x1 (fun j => (analytic_bound_of_sum _ ((congrArg norm (e j).self_of_nhds).trans_le (le j))).congr (e j)) j
  · rw [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (h_ne_zero_388 _)
variable (c c₁ θ p) in
def monodromy_comparison_condition (I : Fin s → κ) (z : BoundedProjectionData s → BoundedProjectionData c.N) : Prop := AnalyticAt ℂ z (exists_intermediate_field_with_indep_generators θ c₁ p ∘ I) ∧ z (exists_intermediate_field_with_indep_generators θ c₁ p ∘ I) = c.cd p ∧
  FilteredRationalSection (exists_intermediate_field_with_indep_generators θ c₁ p) I (fun w => exists_intermediate_field_with_indep_generators θ c₁ (c.pt (z w))) (exists_intermediate_field_with_indep_generators θ c₁ p ∘ I)
lemma monodromy_comparison_of_two_charts (sec : polynomial_atlas_analytic_regularity) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (bas : GaloisRigidEquations (exists_intermediate_field_with_indep_generators θ c₁ p) I)
    {z' : BoundedProjectionData s → BoundedProjectionData c.N} (h : monodromy_comparison_condition c θ c₁ p I z) (h' : monodromy_comparison_condition c θ c₁ p I z') : z' =ᶠ[𝓝 (exists_intermediate_field_with_indep_generators θ c₁ p ∘ I)] z := by
  obtain ⟨f, pair_eq_code_of_equality, hf⟩ := sec s κ _ I bas
  obtain ⟨β, -, u, -⟩ := hf _ constraint_entry_diag pair_eq_code_of_equality
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  exact lift_unique_of_jacobian uniform_points_of_dehomogenization_2 three_pos dvd_rfl b h.1 h'.1 (h.2.1 ▸ p1) (by rwa [h.2.1, p2]) (h'.2.1.trans h.2.1.symm)
    ((h'.2.2.lift_unique_of_jacobian (β' := β) (by simpa only [h'.2.1, p2] using u)).trans (h.2.2.lift_unique_of_jacobian (by simpa only [h.2.1, p2] using u)).symm)
lemma injective_fderiv_frame_comp (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (h : monodromy_comparison_condition c θ c₁ p I z) :
    Function.Injective (fderiv ℂ z (exists_intermediate_field_with_indep_generators θ c₁ p ∘ I)) := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  have a : AnalyticAt ℂ (fun v => exists_intermediate_field_with_indep_generators θ c₁ (c.pt v) ∘ I) (z (exists_intermediate_field_with_indep_generators θ c₁ p ∘ I)) := by
    rw [h.2.1]
    exact analyticAt_pi_iff.2 fun j => (analytic_at_chart_comp dyadic_quadratic_valuation_bound (b.integral_of_derivation_valuation_bounds _) analyticAt_id p1).div (analytic_at_chart_comp dyadic_quadratic_valuation_bound (b.integral_of_derivation_valuation_bounds _) analyticAt_id p1)
      (p2.symm ▸ n :)
  have := (a.differentiableAt.hasFDerivAt.comp _ h.1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (h.2.2.2.mono fun _ k => k.2))
  exact Function.LeftInverse.injective (g := fderiv ℂ (fun v => exists_intermediate_field_with_indep_generators θ c₁ (c.pt v) ∘ I) _) fun v => DFunLike.congr_fun this v
lemma filtered_rational_section_of_twist (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (L : Sig_100 M 𝒜) (exists_preimage_of_mem_degree_zero : 𝒜 0 = 1) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {c₁ : Fin (C.r 3)}
    {I : Fin s → Fin (C.r 3)} (h : FilteredRationalSection (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (e : β w = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) :
    w = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I ∧ ∃ z, AffineLieMorphism c z 𝒜 c₀ β w ∧ monodromy_comparison_condition c (C.θ 3) c₁ p I z := by
  obtain rfl : w = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I := by rw [← h.2.self_of_nhds.2, e, ← right_frame_restriction (c₀ := c₀) exists_preimage_of_mem_degree_zero]; rfl
  obtain ⟨T, hT, t0⟩ := (optional_basis_element L C).model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨z, l, z0⟩ := lift (c := c) L uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul hp p0 hT h (e ▸ Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0) hp p0 e.symm
  have := FilteredRationalSection.comp (fun j => Sum.inr (0, c₁, j)) (I' := I) h
  rw [right_frame_restriction exists_preimage_of_mem_degree_zero] at this
  exact ⟨rfl, z, l, l.self_of_nhds.1, z0, this.congr (l.mono fun w' k => by simp only [← k.2.2.2, right_frame_restriction exists_preimage_of_mem_degree_zero])⟩

end finite_scale_index.Z.PadicComplexValuation
