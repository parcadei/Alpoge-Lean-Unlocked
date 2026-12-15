import P.EvenHeightInequalities_M73985
import P.ExistsUniformValuationBoundOfIsAlgebra_M94547
import P.IsTranscendenceBasisSumElim_M29332

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound
open Matrix Complex Metric Filter Topology finite_scale_index finite_scale_index.filtration_degree_additivity
open W (BoundedCentralizerWitness ThetaLevelHypotheses)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors lie_representation_of_adjoint_generation ad_intertwine_mul_vec monomial_parameter_count_condition zilber_pink_height_conjecture prime_power_residue_ring lift_residue_array)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (automorphy_factor_mem automorphy_factor_one)
open is_adjoint_weight_basis.Std (quadratic_pairing_invariant_1)
variable {D : IsHypersurfacePresentation}

theorem scale_dominates_trace_sum_mul {t : Fin 2 → transform_compatible D.n ℝ} (h : lift_residue_array D t) (w : complex_coordinate_condition D.n ℝ) (e : (1 + t 0 + (1 + t 1)) *ᵥ ad D.L ℝ D.y₀ *ᵥ w = 0) :
    ad D.L ℝ D.y₀ *ᵥ w = 0 := h.2 _ ⟨w, rfl⟩ (by
  simp only [add_mulVec, one_mulVec] at e
  generalize ad D.L ℝ D.y₀ *ᵥ w = v at e
  have n : ∀ i, quadratic_forms_eq_sum_embeddings D D.y₀ (t i *ᵥ v) = quadratic_forms_eq_sum_embeddings D D.y₀ v := fun i => by
    have := quadratic_pairing_invariant_1 (h.1 i).1.1 D.y₀ v
    rwa [(h.1 i).2.2.1] at this
  have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
  have p := exists_bounded_integral_realization D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
  have e2 : quadratic_forms_eq_sum_embeddings D D.y₀ ((-2 : ℝ) • v) = 4 * quadratic_forms_eq_sum_embeddings D D.y₀ v := by
    simp only [quadratic_forms_eq_sum_embeddings, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e1, e2, n, n] at p
  have spe_100 : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
    have : 0 < quadratic_forms_eq_sum_embeddings D D.y₀ _ := quadratic_form_pos_1 (frame_residual D) m
    linarith
  exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • spe_100,
    by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • spe_100⟩)
theorem coordinate_lift_of_right_inverse {t : Fin 2 → transform_compatible D.n ℝ} (h : lift_residue_array D t) {R e : ℕ} (am : fin_100 R (1 + t 0 + (1 + t 1))) {β : (Fin e → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ}
    {μ : complex_coordinate_condition D.n ℂ →L[ℂ] (Fin e → ℂ)} (μβ : ∀ a, μ (β a) = a) (p : ∀ a, D.pm D.y₀ *ᵥ β a = β a)
    (k : ∀ i a, R * ‖a‖ < 1 → ∃ a', β a' = (t i).map ofReal *ᵥ β a ∧ ‖a'‖ ≤ R * ‖a‖) (a : Fin e → ℂ) :
    ∃ z : Fin 2 → Fin e → ℂ, z 0 + z 1 = a ∧ ∀ i, (t i).map ofReal *ᵥ β (z i) = β (z i) ∧ R * ‖z i‖ ≤ (2 + 2 * R) ^ (R + 5) * ‖a‖ := by
  have local_pair_relation : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨τ, shifted_commutator_sandwich_eq_zero, mul_106⟩ : ∃ τ : Fin 2 → Module.End ℂ (Fin e → ℂ), (∀ i a, β (τ i a) = (t i).map ofReal *ᵥ β a) ∧
      ∀ i a, ‖τ i a‖ ≤ R * ‖a‖ := by
    let A := fun i => (LinearMap.toContinuousLinearMap ((t i).map ofReal).mulVecLin).comp β
    refine ⟨fun i => (μ.comp (A i)).toLinearMap, fun i a => sub_eq_zero.1 (norm_le_zero_iff.1 ((exists_polynomial_of_unit_derivative (β.comp (μ.comp (A i)) - A i) β
      (K := R) (M := 0) (fun a l => ?_) a).trans_eq (zero_mul _))), fun i => exists_polynomial_of_unit_derivative (μ.comp (A i)) (.id ℂ _) (K := R) fun a l => ?_⟩
    all_goals obtain ⟨a', (e : β a' = A i a), n⟩ := k i a l
    · simp [← e, μβ]
    · simpa [← e, μβ] using n
  have hT : ∀ w, β ((1 + τ 0 + (1 + τ 1)) w) = (1 + t 0 + (1 + t 1)).map ofReal *ᵥ β w := fun w => by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, shifted_commutator_sandwich_eq_zero, Matrix.map_add _ ofReal_add, add_mulVec,
      Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have z : ∀ w, β w = 0 → w = 0 := fun w e => by rw [← μβ w, e, map_zero]
  have i : ∀ w, (1 + τ 0 + (1 + τ 1)) w = 0 → w = 0 := fun w e => z w (by
    have q : (ad D.L ℝ D.y₀).map ofReal *ᵥ ((2 : ℂ)⁻¹ • (I • β w - D.complex_structure_intertwine D.y₀ *ᵥ β w)) = β w := by
      rw [← N.AnalyticDerivatives.ad_of_real, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_two, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec]
      exact p w
    rw [← q]
    exact valuation_eq_one_and_power_bound (scale_dominates_trace_sum_mul h) (by rw [q, ← hT, e, map_zero]))
  have n : ∀ i w, ‖w + τ i w‖ ≤ (1 + R) * ‖w‖ := fun i w => by linarith [norm_add_le w (τ i w), mul_106 i w]
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := am
  have b := bounded_integer_polynomial_estimate i (M := 2 + 2 * R) (by linarith) (fun w => (norm_add_le_of_le (n 0 w) (n 1 w)).trans_eq (by ring)) R (R + 1) P p1
    (by omega) projection_eq_of_bracket_eq_zero (LinearMap.ext fun w => z _ (by
      rw [polynomial_intertwine_of_linear β.map_add β.map_smul hT, transpose_mul_form_eq_form_mul, Matrix.map_zero _ ofReal_zero, zero_mulVec]))
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 i) a
  refine ⟨fun i => w + τ i w, rfl, fun i => ⟨?_, (mul_le_mul_of_nonneg_left ((n i w).trans (mul_le_mul_of_nonneg_left (b w)
    (by positivity))) local_pair_relation).trans ?_⟩⟩
  · rw [map_add, shifted_commutator_sandwich_eq_zero, mulVec_add, mulVec_mulVec, show (t i).map ofReal * (t i).map ofReal = (t i * t i).map ofReal from
      (Matrix.map_mul (f := ofRealHom)).symm, (h.1 i).2.1, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, add_comm]
  rw [show ∀ M x : ℝ, M ^ (R + 5) * x = M * (M * (M * (M * M ^ (R + 1)) * x)) from fun M x => by ring, Nat.cast_succ]
  exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (by positivity)

theorem differential_estimate_of_coefficient_bounds (tr : monomial_parameter_count_condition) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (cn : smooth_continuity_condition_2) (hn : absolute_value_bound_statement) {t : Fin 2 → transform_compatible D.n ℝ} (h : lift_residue_array D t) {R : ℕ} (not_countable_image_ball : UnitRatioConditions R D.n)
    (am : fin_100 R (1 + t 0 + (1 + t 1))) {C : ℝ} (hC : (2 + 2 * R) ^ (R + 5) ≤ C) {ν : Seminorm ℝ (complex_coordinate_condition D.n ℝ)}
    (hν : ∀ v, ν v ^ 2 = quadratic_forms_eq_sum_embeddings D D.y₀ v) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : GermExpressionBound (compatible_transform_monoid gp D) D.X e d) (μ : complex_coordinate_condition D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = frame_residual D ∧ S.c = C ∧
      (∀ x z, S.q x z = √(deriv_div_sub_of_eigenvectors D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) ∧
      (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ ThetaLevelHypotheses D (t i)) ∧ (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.DifferentiablePointGerm f → S.period_action_compatible fun x => f x) ∧
      S.WeightedAutomorphyFactor (fun g x => ad_intertwine_mul_vec D g x) (fun x => sum_100 D x) ∧ IteratedIdealBounds S C⁻¹ ((4 * (D.n + 1) * C ^ 9) ^ (D.n ^ 2 + 1)) := by
  obtain ⟨coordinate_valuation_1, nR, c, nat_matrix_to_real, c', h_loc_2775, -, not_countable_image_ball⟩ := not_countable_image_ball
  obtain ⟨nu, cl⟩ := not_countable_image_ball D le_rfl
  have maximal_valuation_difference : (4 : ℝ) ≤ R := by exact_mod_cast le_trans (by omega) coordinate_valuation_1
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 nat_matrix_to_real
  have curve_point_bound_3 : 2 ^ c * (2 + 2 * R) ≤ C := le_trans (by
    rw [pow_succ]; gcongr; exact (pow_le_pow_left₀ two_pos.le (by linarith) c).trans (pow_le_pow_right₀ (by linarith) (by omega))) hC
  have v2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
  have exists_small_kernel_vector_3 : 2 * 2 ^ c ≤ C := by nlinarith
  have card_common_zeros_le_of_not_dvd : R ≤ C := by nlinarith
  have C1 : 1 ≤ C := by linarith
  have up : ∀ {a x : ℝ}, a ≤ R * x → 0 ≤ x → a ≤ C * x := fun l z => l.trans (mul_le_mul_of_nonneg_right card_common_zeros_le_of_not_dvd z)
  have exi_145 : ∀ {x : ℝ}, C * √x < 1 → R * √x < 1 := (up le_rfl (Real.sqrt_nonneg _)).trans_lt
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := (gp D).2.2.2.2 _ (frame_residual D).2
  have cm : Continuous fun g : transform_compatible D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨e, exists_valuation_witnesses, -, β, χ₀, hχ⟩ := cl 1 D.y₀ ⟨bounded_relation_complexity_of_section_coordinate (1 : compatible_transform_monoid gp D), mul_one _, one_mulVec _, (frame_residual D).2⟩
  choose d _ _ B h_loc_16503 hψ using fun i => cl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, deformed_anticommutator, cubic_parameter_bound⟩ := exists_chart_for_parameter_fiber hχ (C := R) (by linarith) (Nat.cast_le.2 h_loc_2775)
  choose ψ p0 p1 p2 projection_eq_of_bracket_eq_zero using fun i => exists_chart_for_parameter_fiber (hψ i) (C := R) (by linarith) (Nat.cast_le.2 h_loc_2775)
  have exi_122 : ∀ {e}, (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have combine_algebra_blocks : ∀ {e} {a : Fin e → ℂ}, R * ‖a‖ < 1 → a ∈ ball 0 1 := fun l => mem_ball_zero_iff.2
    ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt l)
  have delta_le_initial_mul_pow_two : ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(deriv_div_sub_of_eigenvectors D D.y₀ (χ a)) ∧ √(deriv_div_sub_of_eigenvectors D D.y₀ (χ a)) ≤ ‖a‖ := fun a m => by
    simpa only [x0, zero_sub, norm_neg, frame_residual] using (x1 0 exi_122).2.2 a m
  have transpose_mul_form_eq_form_mul : ∀ i, ∀ a ∈ ball 0 1, ‖a‖ ≤ R * √(deriv_div_sub_of_eigenvectors D D.y₀ (ψ i a)) ∧ √(deriv_div_sub_of_eigenvectors D D.y₀ (ψ i a)) ≤ ‖a‖ := fun i a m => by
    simpa only [p0, zero_sub, norm_neg, frame_residual] using (p1 i 0 exi_122).2.2 a m
  have differential_criterion_of_chordal_bounds : ∀ (x : D.X) r, √(deriv_div_sub_of_eigenvectors D D.y₀ x) ≤ r → R * r < 1 → ∃ a, β a = D.co D.y₀ x ∧ ‖a‖ ≤ R * r ∧ √(deriv_div_sub_of_eigenvectors D D.y₀ x) ≤ ‖a‖ := fun x r l l' => by
    have k := mul_le_mul_of_nonneg_left l R.cast_nonneg
    obtain ⟨a, m, rfl⟩ := deformed_anticommutator x ⟨x.2, one_mulVec _⟩ (k.trans_lt l')
    exact ⟨a, (x1 a m).2.1.symm, (delta_le_initial_mul_pow_two a m).1.trans k, (delta_le_initial_mul_pow_two a m).2⟩
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] complex_coordinate_condition D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 exi_122).1
    rw [base_coordinates_injective ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 exi_122).2.1.symm))] at this
    simpa [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings, s0.ne'] using this)
  obtain ⟨μ, μβ⟩ : ∃ μ : _ →L[ℂ] _, ∀ a, μ (β a) = a := ⟨LinearMap.toContinuousLinearMap μ₀, LinearMap.congr_fun hμ⟩
  have power_bounds_of_rank_le : ∀ i b, R * ‖b‖ < 1 → ‖μ (B i b)‖ ≤ R * ‖b‖ ∧ ‖b‖ ≤ R * ‖μ (B i b)‖ := fun i b l => by
    obtain ⟨a, a1, a2, a3⟩ := differential_criterion_of_chordal_bounds _ _ (transpose_mul_form_eq_form_mul i b (combine_algebra_blocks l)).2 l
    rw [← (p1 i b (combine_algebra_blocks l)).2.1, ← a1, μβ]
    exact ⟨a2, (transpose_mul_form_eq_form_mul i b (combine_algebra_blocks l)).1.trans (mul_le_mul_of_nonneg_left a3 R.cast_nonneg)⟩
  have pβ := fun a => ((hχ.mem_adjoin_iff_exists_preimage (β a)).1 ⟨a, rfl⟩).1
  have exists_injective_matrix_extension : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, μ (B 0 (b 0)) + μ (B 1 (b 1)) = a ∧ ∀ i, ‖b i‖ ≤ C * ‖a‖ := fun a => by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := coordinate_lift_of_right_inverse h am μβ pβ (fun i a l => by
      have k := (tr D D _ (real_imag_entry_realizations (h.1 i).1)).2.2.1 D.y₀ (χ a)
      have k' := quadratic_pairing_invariant_1 (h.1 i).1.1 D.y₀ (χ a - D.y₀)
      rw [(h.1 i).2.2.1, (x1 a (combine_algebra_blocks l)).2.1] at k
      rw [mulVec_sub, (h.1 i).2.2.1] at k'
      exact (differential_criterion_of_chordal_bounds ⟨_, (h.1 i).1.2 _ (χ a).2⟩ _ ((congrArg _ k').trans_le (delta_le_initial_mul_pow_two a (combine_algebra_blocks l)).2) l).imp fun _ o => ⟨o.1.trans k, o.2.1⟩) a
    choose b hb using fun i => ((hψ i).mem_adjoin_iff_exists_preimage (β (z i))).2 ⟨pβ _, (determinant_product_equations_of_fintype i).1⟩
    refine ⟨b, by rw [hb, hb, μβ, μβ, map_zeta_ratio_inv_action], fun i => (exists_polynomial_of_unit_derivative (.id ℂ _) (μ.comp (B i)) (fun b l => (power_bounds_of_rank_le i b l).2) _).trans ?_⟩
    rw [ContinuousLinearMap.comp_apply, hb, μβ]
    exact (determinant_product_equations_of_fintype i).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg a))
  have auxiliary_polynomial_substitution_1 : ∀ x z : D.X, deriv_div_sub_of_eigenvectors D x z = deriv_div_sub_of_eigenvectors D z x := fun x z => ((norm_lt_one_of_trace_bounds D _ x.2).2.2.1 _ z.2).2.2.1
  have commute_of_mem_integral_span : ∀ (x z : D.X) r, √(deriv_div_sub_of_eigenvectors D z x) ≤ r → ∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ (1 + r) ^ c * quadratic_forms_eq_sum_embeddings D z v := fun x z r l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (quadratic_embedding_sum_nonneg z v))
  have cmp := fun x z => commute_of_mem_integral_span x z 1
  rw [one_add_one_eq_two] at cmp
  have hl : ∀ f, D.DifferentiablePointGerm f → ∀ (g : compatible_transform_monoid gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    projection_eq_of_bracket_eq_zero i _ (((tr D D _ (real_imag_entry_realizations (bounded_relation_complexity_of_section_coordinate g))).2.2.2.1 f).1 hf)
  have n0 := apply_nonneg ν
  have sl : ∀ {r} {a b}, 0 ≤ r → quadratic_forms_eq_sum_embeddings D D.y₀ a ≤ r ^ 2 * quadratic_forms_eq_sum_embeddings D D.y₀ b → ν a ≤ r * ν b := fun tendsto_inv_pow_at_top_zero l =>
    (abs_le_of_sq_le_sq' (by rwa [mul_pow, hν, hν]) (mul_nonneg tendsto_inv_pow_at_top_zero (n0 _))).2
  have is : ∀ {g}, g ∈ BoundedCentralizerWitness D → g *ᵥ D.y₀ = D.y₀ → ∀ v, quadratic_forms_eq_sum_embeddings D D.y₀ (g *ᵥ v) = quadratic_forms_eq_sum_embeddings D D.y₀ v := fun m e v => by
    have := quadratic_pairing_invariant_1 ((gp D).2.2.1 _ m).1.1 D.y₀ v
    rwa [e] at this
  have is' : ∀ κ : compatible_transform_monoid gp D, κ • frame_residual D = frame_residual D → ∀ v, ν (κ.1 *ᵥ v) = ν v := fun κ e v =>
    (sq_eq_sq₀ (n0 _) (n0 _)).1 (by rw [hν, hν, is κ.2 (congrArg Subtype.val e)])
  refine ⟨e, d, {
    y := frame_residual D, q := fun x z => √(deriv_div_sub_of_eigenvectors D x z), N := fun r => {u | ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v}, Λ := fun i => {x | x.1 ∈ ThetaLevelHypotheses D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, integral_matrix_cast_eq := fun x z => ?_, qs := fun x z => congrArg _ (auxiliary_polynomial_substitution_1 x z), real_coordinate := fun g x z => ?_
    definable_chart_fiber_condition := fun x z w l => ?_, qc := ?_, cp := ?_, cn := ?_, nb := is_transcendence_basis_sum_elim (frame_residual D).2 hν _
    tr := fun x => let ⟨v, _, e, _⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
    nm := fun _ _ l u hu v => (hu v).trans (mul_le_mul_of_nonneg_right l (n0 v)), quadratic_forms_eq_sum_embeddings := fun r tendsto_inv_pow_at_top_zero u hu x l => ?_, chart_zero := x0
    section_dist_bounds := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], fun b hb => ((x1 a ha).2.2 b hb).imp_left (up · (Real.sqrt_nonneg _))⟩
    mem_chart_image_of_lt := fun x l => deformed_anticommutator x ⟨x.2, one_mulVec _⟩ (exi_145 l), psi_cast_add := p0
    local_section_bounds := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, (transpose_mul_form_eq_form_mul i a ha).imp_left (up · (Real.sqrt_nonneg _))⟩
    mem_slice_image_of_lt := fun i x m l => p2 i x m (exi_145 l)
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    lie_bracket_intertwining := fun a => let ⟨b, e, _⟩ := exists_injective_matrix_extension a; ⟨b 0, b 1, e⟩ }, μ, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, hl, ?_, maximal_valuation_difference.trans card_common_zeros_le_of_not_dvd, (Nat.cast_le.2 (exists_valuation_witnesses.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR))).trans card_common_zeros_le_of_not_dvd,
    (mul_inv_cancel₀ (show C ≠ 0 by positivity)).ge, by positivity, fun v => by simp, fun r s tendsto_inv_pow_at_top_zero r1 s0 u hu v wed_100 w => ?_,
    fun s x s0 s1 l => ?_, fun r u hu κ e v => ?_, fun v ε wed_100 p hp => ?_, exists_injective_matrix_extension,
    fun i b => up (exists_polynomial_of_unit_derivative (μ.comp (B i)) (.id ℂ _) (fun b l => (power_bounds_of_rank_le i b l).1) b) (norm_nonneg b)⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (quadratic_form_pos_1 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans (quadratic_pairing_invariant_1 (bounded_relation_complexity_of_section_coordinate g).1 _ _))
  · have a : √(deriv_div_sub_of_eigenvectors D x z) ^ 2 = quadratic_forms_eq_sum_embeddings D x (z - x) := Real.sq_sqrt (quadratic_embedding_sum_nonneg x _)
    have b : √(deriv_div_sub_of_eigenvectors D z w) ^ 2 = quadratic_forms_eq_sum_embeddings D z (w - z) := Real.sq_sqrt (quadratic_embedding_sum_nonneg z _)
    have p := exists_bounded_integral_realization x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (auxiliary_polynomial_substitution_1 x z ▸ l) (w - z)
    refine sqrt_le_of_le_mul_sq C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right exists_small_kernel_vector_3 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(deriv_div_sub_of_eigenvectors D x z) * √(deriv_div_sub_of_eigenvectors D z w)) := by positivity
    rw [add_sq, a, b, deriv_div_sub_of_eigenvectors]
    linarith [quadratic_embedding_sum_nonneg x (w - z - (z - x)), mul_le_mul_of_nonneg_right v2 (quadratic_embedding_sum_nonneg x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ compatible_transform_monoid gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert shifted_commutator_sandwich_eq_zero 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert mul_106 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · have k := pow_le_pow_left₀ (n0 _) (hu x) 2
    have p := exists_bounded_integral_realization D.y₀ (x - D.y₀) D.y₀
    have l' : quadratic_forms_eq_sum_embeddings D D.y₀ (x - D.y₀) ≤ 1 := Real.sqrt_le_one.1 l
    have z : 0 ≤ quadratic_forms_eq_sum_embeddings D D.y₀ (x - D.y₀ - D.y₀) := quadratic_embedding_sum_nonneg (frame_residual D) _
    have o := (nu _ x.2 D.y₀ (frame_residual D).2).2.2.2.2.2.2.1
    rw [sub_add_cancel] at p
    rw [mul_pow, hν, hν, sub_mulVec, one_mulVec] at k
    refine sqrt_le_of_le_mul_sq C1 tendsto_inv_pow_at_top_zero ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 2 + 2 * (R : ℝ) by linarith) (sq_nonneg r))) (by positivity)).trans ?_))
    linarith [mul_le_mul_of_nonneg_right curve_point_bound_3 (sq_nonneg r)]
  · have com_109 : exists_bounded_integer_kernel_generators D D.y₀ = 1 := by simp [exists_bounded_integer_kernel_generators, eq_zero_of_recursive_divisibility, IsHypersurfacePresentation.e2, L.ad_zero_2]
    obtain ⟨_, _, symmetric_shear_conjugation, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans           (congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · x.1) (Matrix.map_mul (f := ofRealHom))) ((analytic_matrix_data.K.automorphy_factor_action cn (bounded_relation_complexity_of_section_coordinate g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(symmetric_shear_conjugation      _ x.2).1, (symmetric_shear_conjugation _ x.2).2.1, ?_⟩, fun g => hl _ (automorphy_factor_mem cn _).1, fun g => cubic_parameter_bound _ (automorphy_factor_mem cn _).1⟩
    · have := congrArg norm (((norm_lt_one_of_trace_bounds D     _ x.2).2.2.1 _ x.2).2.2.2 _ (bounded_relation_complexity_of_section_coordinate g))
      rwa [norm_mul, norm_mul, norm_star,    mul_assoc, ← pow_two] at this
    · have := (nu _ x.2 D.y₀ (frame_residual D).2).2.2.1
      have z : 0 ≤ deriv_div_sub_of_eigenvectors D D.y₀ x := quadratic_embedding_sum_nonneg (frame_residual D) _
      have g1 : sum_100 D D.y₀ = 1 :=        by rw [analytic_on_complex_ball.sum_100, com_109, automorphy_factor_one cn (y := D.y₀) (frame_residual D).2, norm_one]
      rw [lie_representation_of_adjoint_generation, com_109, g1, automorphy_factor_one cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (symmetric_shear_conjugation _ x.2).1.le)
      change _ ≤ Real.exp (C * √(deriv_div_sub_of_eigenvectors     D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by           positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (c1.trans card_common_zeros_le_of_not_dvd) z)
  · rw [show (u * v).1 - 1 = (u.1 - 1) * (v.1 - 1) + (v.1 - 1) + (u.1 - 1) by rw [Submonoid.coe_mul]; noncomm_ring, add_mulVec,
      add_mulVec, ← mulVec_mulVec]
    refine ((map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add ((hu _).trans
      ((mul_le_of_le_one_left (n0 _) r1).trans (wed_100 w))) (wed_100 w))) (hu w))).trans_eq (by ring)
  · obtain ⟨x, m⟩ := x
    obtain ⟨v, p, rfl, -⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ m
    refine ⟨⟨_, (gp D).2.1 v⟩, fun w => sl (by positivity) ((quadratic_form_comparison_under_exp (frame_residual D).2 p ((gp D).2.2.1 _ ((gp D).2.1 v)).1.1 (fun w =>
      ⟨commute_of_mem_integral_span ⟨_, m⟩ _ _ l w, commute_of_mem_integral_span _ ⟨_, m⟩ _ (auxiliary_polynomial_substitution_1 _ _ ▸ l) w⟩) w).trans (mul_le_mul_of_nonneg_right ?_ (quadratic_embedding_sum_nonneg (frame_residual D) w))), rfl⟩
    change _ ≤ (C * s) ^ 2
    linarith [one_add_pow_add_le c (sq_nonneg s) (pow_le_one₀ s0 s1), sq_nonneg s, mul_le_mul_of_nonneg_right (exists_small_kernel_vector_3.trans (le_self_pow₀ C1
      two_ne_zero)) (sq_nonneg s)]
  · rw [← is' κ e, ← is' κ e v, mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_assoc, mul_inv_cancel_left, Submonoid.coe_mul,
      mul_one, ← sub_one_mul, ← mulVec_mulVec]
    exact hu _
  · have ex := Subtype.val_injective.extend_apply v 0
    have := hn D.n (D.exists_exponential_summability D.y₀) _ (C ^ 9)⁻¹ ε (Function.extend Subtype.val v 0) (analytic_on_complex_ball.P.field_range_le_of_ratios_generate (frame_residual D).2).2 mul_106
      (fun p m w => (is m.1 m.2 w).trans_le (by rw [one_pow, one_mul, quadratic_forms_eq_sum_embeddings])) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ C1))
      (fun p m q m' o => by
        rw [ex ⟨p, m.1⟩, ex ⟨q, m'.1⟩]
        refine wed_100 _ _ (Subtype.ext m'.2) (Subtype.ext m.2) fun w => ?_
        rw [← is' ⟨q, m'.1⟩ (Subtype.ext m'.2), mulVec_mulVec, mul_sub, ← Submonoid.coe_mul, mul_inv_cancel_left, mul_one]
        exact sl (by positivity) (o w)) p.1 ⟨p.2, congrArg Subtype.val hp⟩ (1 : compatible_transform_monoid gp D).1 ⟨(1 : compatible_transform_monoid gp D).2, one_mulVec _⟩
    rwa [ex, ex, div_inv_eq_mul] at this
end PolynomialMethods.weighted_residue_bound
