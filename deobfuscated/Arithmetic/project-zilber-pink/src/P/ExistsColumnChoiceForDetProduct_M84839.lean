import P.MatrixActionComp_M70550
import P.GradedAnalyticSystem_M35759

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.Y
open Matrix Complex Filter Topology Metric
open SiegelGeometry (ex)
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients local_parameter_action_1)

structure ScaledLaurentMonomialData (D : IsHypersurfacePresentation) (M : ℕ) (S : Set (complex_coordinate_condition D.n ℝ)) (N : ℕ) where
  K : Set (Fin N → ℂ)
  O : Set (Fin N → ℂ)
  G : Set (Fin N → ℂ)
  π : (Fin N → ℂ) → complex_coordinate_condition D.n ℝ
  l : (Fin N → ℂ) → ℂ
  k : ℕ
  f : complex_coordinate_condition D.n ℝ → ℂ
  ε : ℝ
  top : IsCompact K ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ closure G ∧ ∀ p ∈ G, l p ≠ 0 ∧ π p ∈ S
  ext : ∀ k f, D.OrthogonalTripotentDecomposition M k f → ∃ F, AnalyticOnNhd ℂ F O ∧ (∀ p ∈ G, F p = l p ^ k * f (π p)) ∧ (SeparatingPolynomialData D k f → ∀ p ∈ O \ G, F p = 0)
  low : 0 < k ∧ D.OrthogonalTripotentDecomposition M k f ∧ 0 < ε ∧ ∀ p ∈ K ∩ G, ε ≤ ‖l p ^ k * f (π p)‖
variable {D : IsHypersurfacePresentation} {M N : ℕ} {S : Set (complex_coordinate_condition D.n ℝ)}
def ScaledLaurentMonomialData.AuxiliaryPolynomialBounds (c : ScaledLaurentMonomialData D M S N) (x : complex_coordinate_condition D.n ℝ) : Prop :=
  ∃ p ∈ c.K ∩ c.G, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k f, D.OrthogonalTripotentDecomposition M k f → f x = μ ^ k * f (c.π p)

theorem exists_column_choice_for_det_product (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : finite_scale_index.N.theta_locus_cardinality_criterion) (finite_index_bound_of_height_count : analytic_matrix_condition) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (M0 : 0 < M) (a : D.CompactDomainData) {U x₀}
    (h : D.lie_subspace_compatible U x₀) (hN : ∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U) {k₀ f₀} (com_109 : 0 < k₀) (hf : D.OrthogonalTripotentDecomposition M k₀ f₀) (lw : wit_100 a k₀ f₀)
    (e1 : D.analytic_sequence_of_auxiliary_hypotheses U x₀ = S) (e2 : D.dyadic_quadratic_valuation_bound U x₀ = N) : ∃ c : ScaledLaurentMonomialData D M S N, ∀ᶠ x in 𝓝[S] x₀, x ∈ a.K → ∀ z y,
      (∀ j, 0 ≤ (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y → c.AuxiliaryPolynomialBounds y := by
  obtain ⟨k, ξ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := finite_index_bound_of_height_count D a U x₀ h hN
  subst e1
  obtain rfl := s1.trans e2
  have hx := h.1
  obtain ⟨η, eta_pos, O, h_loc_24446, x1, deformed_anticommutator, cubic_parameter_bound⟩ := matrix_lattice_of_coprime_level D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  have sl : ∀ s : Fin k → ℂ, ∑ i, s i • ξ i ∈ D.slice U x₀ := fun s => sum_mem fun i _ => Submodule.smul_mem _ _ (s2 i)
  have pp : ∀ s : Fin k → ℂ, D.pm x₀ *ᵥ ∑ i, s i • ξ i = ∑ i, s i • ξ i := fun s => by
    obtain ⟨v, e⟩ := (sl s).2
    rw [← e, mulVecLin_apply, mulVec_mulVec]; exact congrArg (· *ᵥ v) (finite_scale_index.N.AnalyticDerivatives.principal_map_idempotent (finite_scale_index.N.AnalyticDerivatives.mem_of_coordinate_extension hx))
  have ga : ∀ s : Fin k → ℂ, ProductFieldAutomorphism D (D.e2 (∑ i, s i • ξ i)) := fun s => (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ hx).2.1 _ (pp s))
  have t0 : real_pair_transform_condition D (D.e2 (∑ i, (0 : Fin k → ℂ) i • ξ i)) x₀ x₀ := ⟨hx, by simp [e_two_zero]⟩
  obtain ⟨-, -, dot_product_singleton_words⟩ := eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap hx (local_section_family_1.e2 (D := D) (local_section_family_1.exists_equivariant_coordinate_algebra (analytic_germ_iff_analytic_at.2 (analyticAt_id (z := 0))) ξ)) ga t0
  obtain ⟨xs, hxs⟩ : ∃ xs : (Fin k → ℂ) → complex_coordinate_condition D.n ℝ, ∀ s, transform_point x₀ (D.e2 (∑ i, s i • ξ i)) = xs s := ⟨_, fun _ => rfl⟩
  simp only [id, hxs] at dot_product_singleton_words
  have ad_cube_apply_eq_ad_apply : ∀ᶠ s in 𝓝 0, xs s ∈ D.analytic_sequence_of_auxiliary_hypotheses U x₀ ∧ real_pair_transform_condition D (D.e2 (∑ i, s i • ξ i)) x₀ (xs s) :=
    ((tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (f := fun s : Fin k → ℂ => ∑ i, s i • ξ i) (by fun_prop) 0 _
      (by simp [eq_zero_of_recursive_divisibility]), Eventually.of_forall pp⟩).eventually
        ((((ch D).1 _ hx).2 _ hx).2.2.2 _ self_mem_nhdsWithin)).mono fun s ⟨x, m, e⟩ => by
      have t : real_pair_transform_condition D (D.e2 (∑ i, s i • ξ i)) x₀ x := e ▸ (((ch D).1 _ hx).2 _ m).2.1
      rw [← hxs, symplectic_transform_formula weighted_projectors_mul_inverse hx (ga s) t]
      exact ⟨((count_le_succ_height_mul_pi D U x₀ h).2.2.2.2.2.1 x m).2 (e ▸ sl s), t⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := eventually_nhds_iff_ball.1 (ad_cube_apply_eq_ad_apply.and (dot_product_singleton_words.eventually_analyticAt.and (dot_product_singleton_words.continuousAt.eventually_mem
    (h_loc_24446.mem_nhds (x1 ⟨_, rfl, by rw [← hxs, symplectic_transform_formula weighted_projectors_mul_inverse hx (ga 0) t0]⟩)))))
  have h_loc_7310 : Real.exp (Real.pi * (η / 2) / M) < Real.exp (Real.pi * η / M) := by
    have := Real.pi_pos
    gcongr; linarith
  have rho_eq_of_mem_level_two : 1 ≤ Real.exp (Real.pi * (η / 2) / M) := Real.one_le_exp (by positivity)
  have h_loc_8289 := fun q => neg_lt_multiplier_im M0 (m := a.m) (η := η) (q := q)
  have family_projection_1 := Real.exp_pos (Real.pi * η / M)
  generalize Real.exp (Real.pi * η / M) = ρ at cubic_parameter_bound h_loc_7310 h_loc_8289 family_projection_1
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = δ * ρ := ⟨r / ρ, by positivity, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin (a.m + k) → ℂ) → Fin a.m → ℂ, q = fun (p : Fin (a.m + k) → ℂ) j => p (Fin.castAdd k j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = fun (p : Fin (a.m + k) → ℂ) (j : Fin k) => (δ : ℂ) * p (Fin.natAdd a.m j) := ⟨_, rfl⟩
  have normalized_inverse_data_of_eval : ∀ p ∈ ball 0 ρ, q p ∈ ball 0 ρ := fun p m => mem_ball_zero_iff.2 ((pi_norm_lt_iff family_projection_1).2 fun j =>
    hq ▸ (norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m))
  have bs := fun p (m : p ∈ ball 0 ρ) => hr (s p) (mem_ball_zero_iff.2 ((pi_norm_lt_iff tendsto_inv_pow_at_top_zero).2 fun j => by
    rw [hs, norm_mul, norm_real, Real.norm_of_nonneg δ0.le]
    exact mul_lt_mul_of_pos_left ((norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m)) δ0))
  have tr := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) => chosen_value_spec (deformed_anticommutator _ (bs p m.1).1.1.1 (bs p m.1).2.2
    (fun j => eta_100 M (q p j)) fun j => h_loc_8289 _ (normalized_inverse_data_of_eval p m.1) (m.2 j))
  have ne := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) =>
    ((cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) _ (bs p m.1).1.1.1 _ (tr p m)).1
  have pj : ∀ i p, AnalyticAt ℂ (fun p : Fin (a.m + k) → ℂ => p i) p := fun i p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have matrix_relation_of_mem : ∀ p, AnalyticAt ℂ q p := fun p => hq ▸ analyticAt_pi_iff.2 fun j => pj _ p
  have as : ∀ p, AnalyticAt ℂ s p := fun p => hs ▸ analyticAt_pi_iff.2 fun j => analyticAt_const.mul (pj _ p)
  have ex' : ∀ k f, D.OrthogonalTripotentDecomposition M k f → ∃ F, (AnalyticOnNhd ℂ F (ball 0 ρ) ∧ (∀ p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p =
      (D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => eta_100 M (q p j))) (xs (s p)))⁻¹ ^ k * f (transform_point (xs (s p)) (D.e2 (a.complex_linear_combination_1 fun j => eta_100 M (q p j))))) ∧
      (SeparatingPolynomialData D k f → ∀ p ∈ ball 0 ρ \ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p = 0)) ∧ ∀ p ∈ ball 0 ρ, ∀ z y, (∀ j, -η < (z j).im) →
        (q p = fun j => ex (z j / (2 * M))) → D.PeriodUniformization (a.complex_linear_combination_1 z) (xs (s p)) y →
          F p * D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) (xs (s p)) ^ k = f y := fun k f hf => by
    obtain ⟨Θ, evr_100, blm_100, def_100⟩ := cubic_parameter_bound k f hf
    refine ⟨Θ ∘ fun p => (q p, D.co D.y₀ (xs (s p))), ⟨fun p m => ?_, fun p m => ?_, fun c p m =>
      def_100 c (q p, _) ⟨normalized_inverse_data_of_eval p m.1, (bs p m.1).2.2⟩ (by_contra fun n => m.2 ⟨m.1, not_exists.1 n⟩)⟩, fun p m z y hz e t => ?_⟩
    · exact (evr_100 _ (Set.mk_mem_prod (normalized_inverse_data_of_eval p m) (bs p m).2.2)).comp_of_eq ((matrix_relation_of_mem p).prod ((bs p m).2.1.comp (as p))) rfl
    · rw [Function.comp_apply, ← blm_100 _ (bs p m.1).1.1.1 (bs p m.1).2.2 (fun j => eta_100 M (q p j)) _
        (fun j => h_loc_8289 _ (normalized_inverse_data_of_eval p m.1) (m.2 j)) (tr p m), inv_pow, mul_comm,
        mul_inv_cancel_right₀ (pow_ne_zero _ (ne p m))]
      simp only [exp_scaled_log M0 (m.2 _)]
    · rw [Function.comp_apply, e]; exact blm_100 _ (bs p m).1.1.1 (bs p m).2.2 z y hz t
  obtain ⟨F₀, ⟨f1, f2, -⟩, map_ring_bifiltration_exp_mul_exp⟩ := ex' _ _ hf
  obtain ⟨ε, ε0, lw⟩ := lw
  obtain ⟨B, b, constantZero_1, hB⟩ := norm_linear_combination_polynomial_bound a cn
  have vector_submodule_of_matrix : 0 < (B * (1 + η) ^ b + 1) ^ k₀ := by positivity
  have valuation_det_le_of_span := closedBall_subset_ball (x := (0 : Fin (a.m + k) → ℂ)) h_loc_7310
  refine ⟨⟨closedBall 0 _ ∩ F₀ ⁻¹' {w | ε / (B * (1 + η) ^ b + 1) ^ k₀ ≤ ‖w‖}, _, _, _, _, k₀, f₀, _,
    ⟨(isCompact_closedBall _ _).of_isClosed_subset ((f1.continuousOn.mono valuation_det_le_of_span).preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_le continuous_const continuous_norm)) Set.inter_subset_left, isOpen_ball,
      Set.inter_subset_left.trans valuation_det_le_of_span, fun p m => ?_, fun p m => ⟨inv_ne_zero (ne p m), mul_vec_eq_zero_of_det_ne_zero _ _ _ (bs p m.1).1.1 (tr p m)⟩⟩,
    fun k f hf => (ex' k f hf).imp fun _ => And.left, com_109, hf, div_pos ε0 vector_submodule_of_matrix, fun p m => f2 p m.2 ▸ m.1.2⟩, ?_⟩
  · have t := (homogeneous_gluing_base_change p 1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.eventually (isOpen_ball.mem_nhds m), eventually_all.2 fun j => eventually_add_ne_zero_punctured (p j)] with u a b
    exact ⟨a, fun j => by simpa [hq] using b _⟩
  filter_upwards [determinant_product_equations_of_pos _ (ball_mem_nhds 0 (lt_min (half_pos eta_pos) δ0))] with x ⟨w, hw, t1⟩ intermediate_field_data_1 z y hz t2
  obtain ⟨tez_100, twm_100⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hw)
  replace tez_100 := (norm_fst_le w).trans_lt tez_100
  have ist_101 : ∀ j, -(η / 2) < ((z + w.1) j).im := fun j => by
    have := (abs_lt.1 (((abs_im_le_norm _).trans (norm_le_pi_norm w.1 j)).trans_lt tez_100)).1
    rw [Pi.add_apply, add_im]; linarith [hz j]
  obtain ⟨p, hp⟩ : ∃ p, p = Fin.append (fun j => ex ((z + w.1) j / (2 * M))) fun j => w.2 j / δ := ⟨_, rfl⟩
  have p1 : q p = fun j => ex ((z + w.1) j / (2 * M)) := by simp only [hq, hp, Fin.append_left]
  have p2 : s p = w.2 := by simp only [hs, hp, Fin.append_right, mul_div_cancel₀ _ (ofReal_ne_zero.2 δ0.ne')]
  have projection_eq_of_bracket_eq_zero : p ∈ closedBall 0 (Real.exp (Real.pi * (η / 2) / M)) := mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 (Fin.addCases (fun j => by
      rw [hp, Fin.append_left]; exact ((norm_ex_div_lt_iff M0 _).2 (ist_101 j)).le) fun j => by
      rw [hp, Fin.append_right, norm_div, norm_real, Real.norm_of_nonneg δ0.le]
      exact (div_le_one_of_le₀ (((norm_le_pi_norm w.2 j).trans (norm_snd_le w)).trans twm_100.le) δ0.le).trans rho_eq_of_mem_level_two))
  have transpose_mul_form_eq_form_mul : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0} := ⟨valuation_det_le_of_span projection_eq_of_bracket_eq_zero, fun j => by rw [p1]; exact exp_ne_zero _⟩
  obtain ⟨⟨⟨index_weight, -⟩, matrix_submodule_bound_combined⟩, -⟩ := bs p transpose_mul_form_eq_form_mul.1
  rw [← p2, ← action_iff_mul_action weighted_projectors_mul_inverse hx (ga _) matrix_submodule_bound_combined (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _)] at t1
  have integral_base_of_positive_level : D.PeriodUniformization (a.complex_linear_combination_1 (z + w.1)) (xs (s p)) y := by
    have := (action_iff_mul_action weighted_projectors_mul_inverse index_weight (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) t1 (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z)).1 t2
    rwa [← (weighted_projectors_mul_inverse D).2.1] at this
  have ite_101 : ∀ j, -η < ((z + w.1) j).im := fun j => by linarith [ist_101 j]
  refine ⟨p, ⟨⟨projection_eq_of_bracket_eq_zero, (div_le_iff₀ vector_submodule_of_matrix).2 ?_⟩, transpose_mul_form_eq_form_mul⟩, _, mul_ne_zero (inv_ne_zero (ne p transpose_mul_form_eq_form_mul))
    ((cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) _ index_weight _ integral_base_of_positive_level).1, fun k f hf => ?_⟩
  · have := lw x intermediate_field_data_1 z y hz t2
    rw [← map_ring_bifiltration_exp_mul_exp p transpose_mul_form_eq_form_mul.1 _ y ite_101 p1 integral_base_of_positive_level, (weighted_projectors_mul_inverse D).2.1, ((cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) _ index_weight _ t1).2.1, norm_mul, norm_pow, norm_mul,
      mul_pow, mul_comm (_ ^ k₀), ← mul_assoc] at this
    refine (le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 ((cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) _ t1.1 _ t2).1) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ _ index_weight).trans ?_) _) (norm_nonneg _))
    exact le_add_of_le_of_nonneg (by gcongr; linarith) zero_le_one
  · obtain ⟨F, ⟨-, g2, -⟩, lift_compatibility_of_intertwining⟩ := ex' k f hf
    rw [← lift_compatibility_of_intertwining p transpose_mul_form_eq_form_mul.1 _ y ite_101 p1 integral_base_of_positive_level, g2 p transpose_mul_form_eq_form_mul, mul_pow, mul_right_comm]

def analytic_form_submodule (h_loc_2298 : analytic_matrix_hypothesis) (D : IsHypersurfacePresentation) (M k : ℕ) : Submodule ℂ (complex_coordinate_condition D.n ℝ → ℂ) where
  carrier := {f | D.OrthogonalTripotentDecomposition M k f}
  add_mem' a b := (h_loc_2298 D).1.elim fun 𝓜 h => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.add_apply, Pi.add_apply, a.2 γ g y m, b.2 γ g y m, mul_add]⟩
  zero_mem' := (h_loc_2298 D).1.elim fun 𝓜 h => ⟨(h _).1 (zero_mem _), fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := (h_loc_2298 D).1.elim fun 𝓜 h => ⟨(h _).1 (𝓜.smul_mem ((h _).2 a.1) c), fun γ g y m => by
    rw [Pi.smul_apply, Pi.smul_apply, a.2 γ g y m, mul_smul_comm]⟩
def exists_nilpotent_stabilizer (D : IsHypersurfacePresentation) (k : ℕ) : Submodule ℂ (complex_coordinate_condition D.n ℝ → ℂ) where
  carrier := {f | ∀ γ, real_matrix_condition D.L D.y₀ γ → SeparatingPolynomialData D k (height_estimate_of_quartic_duplication D γ k f)}
  add_mem' a b γ g c x hx j y h := by
    simpa only [height_estimate_of_quartic_duplication, Pi.add_apply, add_div, add_zero] using (a γ g c x hx j y h).add (b γ g c x hx j y h)
  zero_mem' γ _ c x _ j y _ := by simpa only [height_estimate_of_quartic_duplication, Pi.zero_apply, zero_div] using tendsto_const_nhds
  smul_mem' r _ a γ g c x hx j y h := by
    simpa only [height_estimate_of_quartic_duplication, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using (a γ g c x hx j y h).const_mul r
theorem tripotent_decomposition_mul (h_loc_2298 : analytic_matrix_hypothesis) {k k' f f'} (a : D.OrthogonalTripotentDecomposition M k f) (b : D.OrthogonalTripotentDecomposition M k' f') : D.OrthogonalTripotentDecomposition M (k + k') (f * f') :=
  (h_loc_2298 D).1.elim fun 𝓜 h => ⟨(h _).1 (mul_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.mul_apply, Pi.mul_apply, a.2 γ g y m, b.2 γ g y m, pow_add, mul_mul_mul_comm]⟩
theorem orthogonal_decomposition_pow (h_loc_2298 : analytic_matrix_hypothesis) {k f} (a : D.OrthogonalTripotentDecomposition M k f) (d : ℕ) : D.OrthogonalTripotentDecomposition M (k * d) (f ^ d) :=
  (h_loc_2298 D).1.elim fun 𝓜 h => ⟨(h _).1 (pow_mem ((h _).2 a.1) d), fun γ g y m => by
    rw [Pi.pow_apply, Pi.pow_apply, a.2 γ g y m, mul_pow, pow_mul]⟩
theorem separating_polynomial_of_nilpotent_stabilizer (cn : smooth_continuity_condition_2) {k f} (h : f ∈ exists_nilpotent_stabilizer D k) : SeparatingPolynomialData D k f := fun a x hx j y hy => by
  have i : real_matrix_condition D.L D.y₀ 1 := ⟨fun x => by simp, by rw [funext arithmetic_action_one_apply]; exact Set.image_id' _⟩
  refine (h 1 i a x hx j y hy).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  obtain ⟨n, c, -⟩ := (cn D).1 _ (local_parameter_action_1 i).1 _ (hy t ht).1 _ ((local_parameter_action_1 i).2.2 _ (hy t ht).1)
  have := c (local_parameter D 1)
  rw [show local_parameter D 1 * local_parameter D 1 = local_parameter D 1 from (L.lift_mul_eq_lift_add 1 1).symm.trans (by rw [mul_one]; rfl), arithmetic_action_one_apply] at this
  beta_reduce
  rw [height_estimate_of_quartic_duplication, arithmetic_action_one_apply, ← mul_left_cancel₀ n ((mul_one _).trans this), one_pow, div_one]

theorem analytic_polynomial_control : analytic_polynomial_growth := by
  intro red ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap finite_index_bound_of_height_count lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_compatible_arithmetic_action witt_linear_map cn h_loc_2298 bp matrix_lattice_of_coprime_level D M U y M0 _ h
  classical
  obtain ⟨𝒞, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := continuous_residue_condition_of_analytic red weighted_projectors_mul_inverse lv lie_compatible_arithmetic_action witt_linear_map cn h_loc_2298 bp D M U y M0 h
  have : ∀ a ∈ 𝒞, ∃ 𝒜 : Set (ScaledLaurentMonomialData D M (D.analytic_sequence_of_auxiliary_hypotheses U y) (D.dyadic_quadratic_valuation_bound U y)), 𝒜.Finite ∧ ∀ x ∈ a.K, ∀ z w, (∀ j, 0 ≤ (z j).im) →
      D.PeriodUniformization (a.complex_linear_combination_1 z) x w → ∃ c ∈ 𝒜, c.AuxiliaryPolynomialBounds w := fun a ha => by
    obtain ⟨evr_100, blm_100, k, f, com_109, hf, lw⟩ := curve_point_vanishing_of_fiber_hypotheses a ha
    refine a.exists_finite_valuation_cover_2.1.induction_on (p := fun T => ∃ 𝒜 : Set (ScaledLaurentMonomialData D M (D.analytic_sequence_of_auxiliary_hypotheses U y) (D.dyadic_quadratic_valuation_bound U y)), 𝒜.Finite ∧ ∀ x ∈ T,
      ∀ (z : Fin a.m → ℂ) w, (∀ j, 0 ≤ (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x w → ∃ c ∈ 𝒜, c.AuxiliaryPolynomialBounds w)
      ⟨∅, Set.finite_empty, fun _ m => m.elim⟩
      (fun _ _ s ⟨𝒜, u, v⟩ => ⟨𝒜, u, fun x m => v x (s m)⟩) (fun _ _ ⟨𝒜, u, v⟩ ⟨𝒜', u', v'⟩ => ⟨_, u.union u',
        fun x m z w i t => m.elim (fun m => (v x m z w i t).imp fun _ e => ⟨.inl e.1, e.2⟩)
          fun m => (v' x m z w i t).imp fun _ e => ⟨.inr e.1, e.2⟩⟩) fun x m => ?_
    obtain ⟨n, d⟩ := (polynomial_continuity_2 D U y h).1 x (evr_100 m)
    obtain ⟨c, hc⟩ := exists_column_choice_for_det_product ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap finite_index_bound_of_height_count count_le_succ_height_mul_pi cn matrix_lattice_of_coprime_level M0 a n blm_100 com_109 hf lw (S := D.analytic_sequence_of_auxiliary_hypotheses U y) (Set.ext fun w => and_congr_right
      fun _ => by rw [← (derivation_residue_set U).add_mem_iff_left (evr_100 m).2, sub_add_sub_cancel]) d
    exact ⟨_, (hc.filter_mono (nhdsWithin_mono _ evr_100)).and self_mem_nhdsWithin, {c}, Set.finite_singleton c,
      fun x m z w i t => ⟨c, rfl, m.1 m.2 z w i t⟩⟩
  choose! 𝒜 a1 a2 using this
  have := (c1.biUnion a1).fintype
  obtain ⟨k, hk⟩ : ∃ k, k = ∏ c : ↥(⋃ a ∈ 𝒞, 𝒜 a), c.1.k := ⟨_, rfl⟩
  choose d hd using fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => (hk ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ c) : c.1.k ∣ k)
  let e := Fintype.equivFin ↥(⋃ a ∈ 𝒞, 𝒜 a)
  let ρ := LinearMap.funLeft ℂ ℂ (Subtype.val : D.analytic_sequence_of_auxiliary_hypotheses U y → _)
  obtain ⟨π, hπ⟩ : ∃ π : ScaledLaurentMonomialData D M (D.analytic_sequence_of_auxiliary_hypotheses U y) (D.dyadic_quadratic_valuation_bound U y) → _ → D.analytic_sequence_of_auxiliary_hypotheses U y, ∀ c, ∀ p ∈ c.G, (π c p).1 = c.π p :=
    ⟨fun c p => if m : p ∈ c.G then ⟨_, (c.top.2.2.2.2 p m).2⟩ else ⟨y, h.1, by simp⟩, fun c p m => by simp only [dif_pos m]⟩
  refine ⟨k, ⟨fun j => (analytic_form_submodule h_loc_2298 D M (k * j)).map ρ, fun j => (analytic_form_submodule h_loc_2298 D M (k * j) ⊓ exists_nilpotent_stabilizer D (k * j)).map ρ, ↥(⋃ a ∈ 𝒞, 𝒜 a),
    inferInstance, fun c => c.1.K, fun c => c.1.O, fun c => c.1.G, fun c => π c.1, fun c p => c.1.l p ^ k, _,
    fun i => ρ ((e.symm i).1.f ^ d (e.symm i)), ⟨⟨_, orthogonal_decomposition_pow h_loc_2298 (analytic_form_submodule h_loc_2298 D M k).zero_mem 0, rfl⟩, fun i => ⟨_, ?_, rfl⟩⟩,
    fun c => ⟨c.1.top.1, c.1.top.2.1, c.1.top.2.2.1, c.1.top.2.2.2.1, fun p m => pow_ne_zero _ (c.1.top.2.2.2.2 p m).1⟩,
    fun c j φ hφ => ?_, fun x => ?_, ?_⟩, hk ▸ Finset.prod_pos fun c _ => c.1.low.1, fun j φ =>
      ⟨exists_congr fun f => and_congr_right fun _ => eq_comm, exists_congr fun f => and_assoc.trans
        (and_congr_right fun _ => and_congr_right fun _ => eq_comm)⟩⟩
  · have := orthogonal_decomposition_pow h_loc_2298 (e.symm i).1.low.2.1 (d (e.symm i))
    rwa [← hd, ← mul_one k] at this
  · obtain ⟨f, f1, f2, rfl⟩ : ∃ f, D.OrthogonalTripotentDecomposition M (k * j) f ∧ (φ ∈ (analytic_form_submodule h_loc_2298 D M (k * j) ⊓ exists_nilpotent_stabilizer D (k * j)).map ρ →
        SeparatingPolynomialData D (k * j) f) ∧ ρ f = φ := by
      by_cases c : φ ∈ (analytic_form_submodule h_loc_2298 D M (k * j) ⊓ exists_nilpotent_stabilizer D (k * j)).map ρ
      · exact c.imp fun f m => ⟨m.1.1, fun _ => separating_polynomial_of_nilpotent_stabilizer cn m.1.2, m.2⟩
      · exact hφ.imp fun f m => ⟨m.1, fun n => absurd n c, m.2⟩
    obtain ⟨F, g1, g2, lift_compatibility_of_intertwining⟩ := c.1.ext _ f f1
    exact ⟨F, g1, fun p m => by rw [g2 p m.2, pow_mul, ← hπ _ p m.2]; rfl, fun m => lift_compatibility_of_intertwining (f2 m)⟩
  · obtain ⟨γ, g, a, ha, t, t0, x', m, tr⟩ := c2 x.1 x.2
    obtain ⟨c, hc, p, hp, μ, mu_ne_zero, hμ⟩ := a2 a ha x' m _ _ (fun j => by simpa using t0 j) tr
    have i := local_parameter_action_1 (((lv D M).1 γ).1 g).1
    have n := ((cn D).1 _ i.1 _ x.2.1 _ (i.2.2 _ x.2.1)).1
    refine ⟨⟨c, Set.mem_biUnion ha hc⟩, p, hp, (μ / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x.1) ^ k, pow_ne_zero _ (div_ne_zero mu_ne_zero n), ?_⟩
    rintro j _ ⟨f, hf, rfl⟩
    change f x.1 = _ * f (π c p).1
    rw [hπ c p hp.2, ← pow_mul, div_pow, div_mul_eq_mul_div, ← hμ _ f hf, hf.2 γ g _ x.2.1]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ n)).symm
  · obtain ⟨ε, e1, e0⟩ := (((eventually_all.2 fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => eventually_le_nhds
      (pow_pos c.1.low.2.2.1 (d c))).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    refine ⟨ε, e0, fun c p m => (e1 c).trans ((pow_le_pow_left₀ c.1.low.2.2.1.le (c.1.low.2.2.2 p m) _).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (e c)) (norm_nonneg _))))⟩
    rw [← norm_pow, mul_pow, ← pow_mul, ← hd, norm_mul, ← hπ _ p m.2, e.symm_apply_apply]; rfl

theorem analytic_polynomial_extension_holds : analytic_polynomial_extension_2 := by
  intro count_le_succ_height_mul_pi h_loc_2298 zero_free_polydisc_iff_ring_bifiltration analytic_estimate_of_homogeneous_cone mollify_support_and_fderiv D M U y M0 lie_word_functional_list h
  obtain ⟨k, A, com_109, hA⟩ := analytic_estimate_of_homogeneous_cone D M U y M0 lie_word_functional_list h
  obtain ⟨C, hC⟩ := mollify_support_and_fderiv _ _ A
  obtain ⟨g, O, hO, -, p⟩ := zero_free_polydisc_iff_ring_bifiltration D M M0 lie_word_functional_list y h.1
  obtain ⟨E, e1, e2, -⟩ := p _ (orthogonal_decomposition_pow h_loc_2298 (analytic_form_submodule h_loc_2298 D M 0).zero_mem 0).1
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin h.1 hO)).eventually_ne one_ne_zero))
  refine ⟨C * (k₀ + 1) ^ D.dyadic_quadratic_valuation_bound U y, fun w ι _ f hf li => ?_⟩
  obtain ⟨w', e, hw⟩ : ∃ w', w + w' = k * (w + k₀) ∧ k₀ ≤ w' := by
    have := Nat.le_mul_of_pos_left (w + k₀) com_109
    exact ⟨k * (w + k₀) - w, by omega, by omega⟩
  obtain ⟨⟨evr_100, -⟩, blm_100⟩ := hk w' hw
  have := (hC (w + k₀)).1
  have : LinearIndependent ℂ fun i => (⟨_, (hA _ _).1.2 ⟨_, e ▸ tripotent_decomposition_mul h_loc_2298 (hf i) evr_100, rfl⟩⟩ : A.R (w + k₀)) :=
    Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 li c (funext fun x => by
      have := ((count_le_succ_height_mul_pi D U y h).2.2.2.2.2.2.2.1 (∑ i, c i • f i) _
        (sum_mem fun i _ => (analytic_form_submodule h_loc_2298 D M w).smul_mem (c i) (hf i)).1.1 evr_100.1.1 fun x hx => by
          simpa [Finset.sum_mul, mul_assoc] using congrFun (congrArg Subtype.val hc) ⟨x, hx⟩).resolve_right
        (fun z => left_ne_zero_of_mul blm_100 (z y ⟨h.1, by simp⟩)) x.1 x.2
      simpa using this)
  refine this.fintype_card_le_finrank.trans ((hC _).2.1.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end finite_scale_index.analytic_on_complex_ball.Y
