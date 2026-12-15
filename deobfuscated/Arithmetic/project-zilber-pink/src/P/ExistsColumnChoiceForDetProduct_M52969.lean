import P.ExistsFiniteFiberOffExceptionalSet_M80123
import P.AnalyticLocalSection_M21610

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.J
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.weight_submonoid.P
open finite_scale_index.W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action Int compatible_level_coordinates valuative_differential_condition bounded_presentation_embedding matrix_sequence_congruence AnalyticParametrization TaggedMatrixPreservation isi_100 WronskianValuationBounds SubspaceDivisorData ThetaLevelHypotheses theta_relation_ideal_1 polynomial_witness_bound aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over rational_matrix_bound_2)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration)
open finite_scale_index.N.AnalyticDerivatives (analytic_at_subalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelGeometry.scalar_extension_condition_1
open SiegelGeometry (ex)
variable {D : IsHypersurfacePresentation} {M k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {x y : complex_coordinate_condition D.n ℝ}

theorem sqrt_pow_of_scaled_square {g g' J : ℝ} (p : 0 ≤ J) (e : g' * J ^ 2 = g) : √(g ^ k) = J ^ k * √(g' ^ k) := by
  rw [← e, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
theorem weighted_value_action_invariant (cn : smooth_continuity_condition_2) (h : D.OrthogonalTripotentDecomposition M k f) {γ} (i : γ ∈ D.norm_kronecker_eq_mul M) (m : y ∈ D.X) : isi_100 D k f (arithmeticAction_1 γ y) = isi_100 D k f y := by
  rw [W.isi_100, W.isi_100, h.2 γ i y m, sqrt_pow_of_scaled_square (norm_nonneg _) (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) m).2.2, norm_mul, norm_pow, mul_left_comm, mul_assoc]; rfl
theorem wronskian_valuation_bounds_mono_2 {Z Z' : ℕ} (h : WronskianValuationBounds D Z y) (l : Z ≤ Z') : WronskianValuationBounds D Z' y := ⟨h.1, fun a n => (h.2 a n).trans
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) ((local_approximation_bound.matrix_pos_def_of_mem h.1).posSemidef.dotProduct_mulVec_nonneg _))⟩
theorem exists_norm_bound_on_compact_domain (ch : N.analytic_matrix_condition_17) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (h : D.OrthogonalTripotentDecomposition 3 k f) (u : SeparatingPolynomialData D k f) (a : D.CompactDomainData) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, eta_pos, O, -, o', -, H⟩ := matrix_lattice_of_coprime_level D 3 a a.K three_pos a.exists_finite_valuation_cover_2.1 a.exists_finite_valuation_cover_2.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.exists_finite_valuation_cover_2.1.image_of_continuousOn (((ch D).1 _ exists_bounded_polynomial_coefficients).1.mono a.exists_finite_valuation_cover_2.2))
  have exists_subst_hom_preserving_constant := Set.prod_mono (complex_intermediate_field_bound.fg_adjoin_and_is_transcendence_basis (m := a.m) three_pos eta_pos) o'
  obtain ⟨C, hC⟩ := cS.exists_bound_of_continuousOn (a1.continuousOn.mono exists_subst_hom_preserving_constant)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS (f := Θ) fun p hp =>
    let ⟨K, t, ht, l⟩ := (a1 p (exists_subst_hom_preserving_constant hp)).contDiffAt.exists_lipschitzOnWith
    ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨C₂, p₂, g2⟩ := automorphy_factor_norm_le (D := D) cn
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ‖fun i => (a.N j i : ℂ)‖ := ⟨_, rfl⟩
  have exists_preimage_of_mem_degree_zero : 0 ≤ A := hA ▸ by positivity
  refine ⟨(|C| + K) * (C₂ * (1 + A) ^ (D.n * 2)) ^ k * ((D.n * 2 * k).factorial * Real.exp 1), fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.complex_linear_combination_1 fun j => I * t j‖ ≤ ‖t‖ * A := by
    rw [hA, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t j) (norm_nonneg _)
  have power_growth_estimate_of_le_pow := (g2 _ x (a.exists_finite_valuation_cover_2.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.complex_linear_combination_1 fun j => I * t j‖ ≤ (1 + A) * (1 + ‖t‖) by nlinarith [norm_nonneg t]) _) p₂)
  have e := a2 x (a.exists_finite_valuation_cover_2.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 eta_pos).trans_le (z j)) tr
  have m := complex_intermediate_field_bound.ex_mem_closed_unit_ball three_pos z
  have bracket_quadratic_form_le : ∀ j, ‖(fun j => ex (I * t j / (2 * (3 : ℕ)))) j‖ ≤ Real.exp (-t j) := fun j => by
    rw [show (fun j => ex (I * t j / (2 * (3 : ℕ)))) j = exp (-(Real.pi * t j / 3) : ℝ) from congrArg exp (by
      push_cast; linear_combination Real.pi * t j / 3 * I_mul_I), norm_exp_ofReal]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)])
  generalize (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q at e m bracket_quadratic_form_le
  have n1 : ‖Θ (q, D.co D.y₀ x)‖ ≤ (|C| + K) * Real.exp (-‖t‖) := by
    rcases isEmpty_or_nonempty (Fin a.m) with _ | _
    · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
      exact (hC _ ⟨m, x, hx, rfl⟩).trans ((le_abs_self C).trans (le_add_of_nonneg_right K.2))
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
      ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (valuation_of_transcendence_basis (‖·‖ ≤ 1)
        (fun i => (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 m)) (by simp) j)), x, hx, rfl⟩
    have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simp [Function.update_of_ne n]]
    have := hK.dist_le_mul (q, D.co D.y₀ x) ⟨m, x, hx, rfl⟩ _ m'
    rw [a3 u _ (exists_subst_hom_preserving_constant m') ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
    exact this.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg C)) (d.trans ((bracket_quadratic_form_le j).trans (Real.exp_le_exp.2 (neg_le_neg
      ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (hj i)))))) dist_nonneg (by positivity))
  have polynomial_bound_by_sixth_power := mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + ‖t‖) (by positivity)
    (D.n * 2 * k))) (Real.exp_pos (-‖t‖)).le
  rw [mul_assoc (_ : ℝ), ← Real.exp_add, add_neg_cancel_right] at polynomial_bound_by_sixth_power
  rw [← e, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) power_growth_estimate_of_le_pow k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left polynomial_bound_by_sixth_power (by positivity)))
  generalize 1 + A = u, 1 + ‖t‖ = v, |C| + K = w
  ring
theorem bdd_above_of_generating_data (ch : N.analytic_matrix_condition_17) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (commuting_span_involution_bound : complex_intermediate_field_bound.filter_topology_condition) (h : D.OrthogonalTripotentDecomposition 3 k f) (u : SeparatingPolynomialData D k f) :
    BddAbove (isi_100 D k f '' D.X) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨𝒞, f1, f2, -⟩ := commuting_span_involution_bound D 3 three_pos dvd_rfl
  choose C hC using exists_norm_bound_on_compact_domain ch cn matrix_lattice_of_coprime_level h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C', Set.forall_mem_image.2 fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← weighted_value_action_invariant cn h i m]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (norm_nonneg _)
    (c0 _ (matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) m)).2.1))).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))

theorem exists_algebra_map_of_fraction_presentations (W : Submodule ℝ (complex_coordinate_condition D.n ℝ)) (h : ∀ x ∈ W, x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, ad D.L ℝ v *ᵥ x ∈ W) : W = ⊥ := by
  let S : Submodule ℝ (complex_coordinate_condition D.n ℝ) := ⨅ x ∈ W, W.comap (ad D.L ℝ x).mulVecLin
  have ms : ∀ v, v ∈ S ↔ ∀ x ∈ W, ad D.L ℝ v *ᵥ x ∈ W := fun v => by
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap v, neg_mem_iff]
  have u : IsUnit (scaled_mul_mem_filtration D.L ℝ).det := (killing_det_ne_zero D.mem).isUnit
  have frame_residual := (ms _).1 ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S D.y₀).1 fun φ q => by
    obtain ⟨z, hz⟩ : ∃ z, ∀ v, φ v = z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v := ⟨(fun i => φ (Pi.single i 1)) ᵥ* (scaled_mul_mem_filtration D.L ℝ)⁻¹, fun v => by
      rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ u, vecMul_one]
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)⟩
    have sk : ∀ a b c, a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ ad D.L ℝ b *ᵥ c = -((ad D.L ℝ b *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ c) := fun a b c => by
      rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_skew_adjoint_1 b), neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
    have auxiliary_polynomial_substitution_1 : ∀ a b, a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ b = b ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ a := fun a b => by rw [dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, trace_mul_comm]
    have e : scaled_mul_mem_filtration D.L ℝ * (ad D.L ℝ D.y₀ * ad D.L ℝ z * ad D.L ℝ D.y₀) = 0 := exists_endomorphism_of_transcendence_basis fun a b => by
      have := (Submodule.mem_dualAnnihilator φ).1 q _ ((ms (ad D.L ℝ (ad D.L ℝ D.y₀ *ᵥ b) *ᵥ ad D.L ℝ D.y₀ *ᵥ a)).2 fun x m => by
        rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        exact sub_mem ((h _ ((h x m).2 _ ⟨a, rfl⟩)).2 _ ⟨b, rfl⟩) ((h _ ((h x m).2 _ ⟨b, rfl⟩)).2 _ ⟨a, rfl⟩))
      rw [hz, sk, neg_eq_zero, auxiliary_polynomial_substitution_1] at this
      simp only [← mulVec_mulVec, zero_mulVec, dotProduct_zero]
      rw [sk, ad_mul_vec_eq_neg_swap z, mulVec_neg, dotProduct_neg, this, neg_neg]
    rw [((isUnit_iff_isUnit_det _).2 u).mul_right_eq_zero] at e
    rw [hz, dot_killing_mul_vec_eq_trace_2, ← neg_eq_zero, ← trace_neg, ← mul_neg, ← D.mem.1, pow_succ, ← mul_assoc, trace_mul_comm, pow_two, ← mul_assoc,
      ← mul_assoc, e, zero_mul, trace_zero])
  refine eq_bot_iff.2 fun x m => by_contra fun n => ((local_approximation_bound.matrix_pos_def_of_mem (exists_bounded_polynomial_coefficients (D := D))).dotProduct_mulVec_pos n).ne' ?_
  have m' : L.affine_map_intertwines D.L D.y₀ *ᵥ x ∈ W := by
    rw [L.affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem m (W.smul_mem _ (frame_residual _ (frame_residual x m)))
  have := (h _ (add_mem m m')).1
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, (h _ m).1, (h _ m').1, dot_killing_mul_vec_eq_trace_2, trace_mul_comm, ← dot_killing_mul_vec_eq_trace_2] at this
  rw [star_trivial, local_approximation_bound.bilinear_form_eq_trace]
  linarith
theorem exists_scaled_difference (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (group_action_of_lie_data : polynomial_extension_criterion) (nd : polynomial_witness_bound) {D₀ : IsHypersurfacePresentation} (s₀ : valuative_differential_condition D₀) (n : ℕ) : ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) ι (X Z k : ℕ) f, valuative_differential_condition D →
    D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → 0 < k → f ∈ D.affine_pullback_mem → (∀ y ∈ D.X, isi_100 D k f y ≤ 1) → ∀ x, WronskianValuationBounds D Z x →
      ∃ y, WronskianValuationBounds D ((X + 2) ^ c) y ∧ isi_100 D k f x ≤ (X + Z + 2) ^ (c * k) * isi_100 D k f y := by
  suffices H : ∀ m, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) ι (X Z k : ℕ) f, valuative_differential_condition D → D.n = m → bounded_presentation_embedding D₀ D ι X X → 0 < k → f ∈ D.affine_pullback_mem →
      (∀ y ∈ D.X, isi_100 D k f y ≤ 1) → ∀ x, WronskianValuationBounds D Z x →
        ∃ y, WronskianValuationBounds D ((X + 2) ^ c) y ∧ isi_100 D k f x ≤ (X + Z + 2) ^ (c * k) * isi_100 D k f y by
    choose c hc using H
    obtain ⟨e, he⟩ := Finite.exists_le fun m : Fin (n + 1) => c m
    refine ⟨e, fun D ι X Z k f a b d p q r x t => (hc _ D ι X Z k f a rfl d p q r x t).imp fun y o => ?_⟩
    have l : c D.n ≤ e := he ⟨_, Nat.lt_succ_of_le b⟩
    exact ⟨wronskian_valuation_bounds_mono_2 o.1 (Nat.pow_le_pow_right (by omega) l), o.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_cast; omega) (Nat.mul_le_mul_right _ l)) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))⟩
  intro m
  by_cases q : ∃ (D₁ : IsHypersurfacePresentation) (ι₁ : _) (X₁ : ℕ), valuative_differential_condition D₁ ∧ D₁.n = m ∧ bounded_presentation_embedding D₀ D₁ ι₁ X₁ X₁
  swap
  · exact ⟨0, fun D ι X _ _ _ a b d => (q ⟨D, ι, X, a, b, d⟩).elim⟩
  obtain ⟨D₁, ι₁, X₁, s₁, rfl, b₁⟩ := q
  have fx : ThetaLevelHypotheses D₁ 1 = D₁.X := Set.ext fun y => and_iff_left (one_mulVec y)
  obtain ⟨c, hc⟩ := nd D₁ 1 1 ⟨⟨by simp, by simp⟩, by simp⟩ (mul_one _) (one_mulVec _) (fun W h => exists_algebra_map_of_fraction_presentations W fun x m =>
    ⟨(h x m).2.1, fun v p => (h x m).2.2 v p (one_mulVec v)⟩) (fun z => s₁.1 (by rw [← one_mulVec D₁.y₀, z, zero_mulVec]))
    (mul_one _) (by simp)
  refine ⟨c, fun D ι X Z k f a b d p o r x t => ?_⟩
  obtain ⟨g, real_imag_entry_realizations, -⟩ := group_action_of_lie_data D₀ D₁ ι₁ D ι _ _ _ _ s₀ s₁ a b₁ d b.symm
  obtain ⟨t1, -, -, t2, j, derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := tr D₁ D g real_imag_entry_realizations
  obtain ⟨_, _, c0, -⟩ := (cn D₁).2.2.2.2
  have eventually_eq_of_equal_invariants : ∀ y ∈ D₁.X, j y ≠ 0 := fun y m z => (c0 y m).1.ne' (by rw [← (deriv_eq_sub_base_value y m).1, z]; simp)
  have e : ∀ y ∈ D₁.X, isi_100 D₁ k (fun y => f (g *ᵥ y) / j y ^ k) y = isi_100 D k f (g *ᵥ y) := fun y m => by
    rw [W.isi_100, W.isi_100, sqrt_pow_of_scaled_square (norm_nonneg _) ((mul_comm _ _).trans (deriv_eq_sub_base_value y m).1), norm_div, norm_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (eventually_eq_of_equal_invariants y m)))]
  obtain ⟨x, m, rfl⟩ := t1.surjOn t.1
  rw [fx] at hc
  obtain ⟨y, m', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hc D g X Z k _ a real_imag_entry_realizations (fun ω q => Submodule.subset_span ⟨1, by simp [matrix_sequence_congruence], ext_iff_mulVec.2 fun v => by
    obtain ⟨v, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (real_imag_entry_realizations.1.trans (real_imag_entry_realizations.2.1.trans (Module.finrank_fin_fun ℝ).symm))).ge (Submodule.mem_top (x := v))
    rw [bifiltration_and_deriv_compatibility_of_over, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec, mulVecLin_apply, mulVec_mulVec, q, Matrix.mul_one]⟩)
    d.2.2.2.2.1 p (differentiable_germ_div_pow ((t2 f).1 o.1) derivation_coordinate_eq_sum.1 eventually_eq_of_equal_invariants k) (fun y m => (e y m).trans_le (r _ (t1.mapsTo m))) x m t
  exact ⟨_, bracket_quadratic_form_le, e x m ▸ e y m' ▸ definable_formula_exists_arrays⟩

theorem eq_zero_of_grid_vanishing (iterate_ack_le_higher_ack : SiegelGeometry.local_analytic_sublevel_bound_1) (n : ℕ) : ∃ C : ℕ, ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := by
  choose C hC using fun e => iterate_ack_le_higher_ack e (ball 0 1) (closedBall 0 (1 / 2)) (fun x => max (1 / 2) (2 * ‖x‖)) isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball one_half_lt_one) (by fun_prop) fun _ _ => lt_max_of_lt_left one_half_pos
  obtain ⟨c, hc⟩ := Finite.exists_le fun e : Fin (n + 1) => C e
  refine ⟨c, fun e l m => (hC e m).imp fun E ⟨a, b, h⟩ => ⟨a, b.trans (Nat.mul_le_mul_right _ (hc ⟨e, Nat.lt_succ_of_le l⟩)),
    fun f s d z q x p => ?_⟩⟩
  have s0 := (norm_nonneg _).trans (q 0 (mem_ball_self one_pos))
  have : ∀ j : ℕ, (∀ x ∈ ball 0 1, ‖f x‖ ≤ s * 2 ^ j * max (1 / 2) (2 * ‖x‖) ^ m) →
      ‖f x‖ ≤ s * 2 ^ 0 * max (1 / 2) (2 * ‖x‖) ^ m := fun j => by
    induction j with
    | zero => exact fun h => h x (mem_ball_zero_iff.2 (by linarith))
    | succ j ih => exact fun r => ih fun y o => (le_total ‖y‖ (1 / 2)).elim (fun l => (h f _ d z r y
        (mem_closedBall_zero_iff.2 l)).trans_eq (by ring)) fun l => (q y o).trans (by
          rw [mul_assoc]
          exact le_mul_of_one_le_right s0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
            (one_le_pow₀ (le_max_of_le_right (by linarith)))))
  have := this m fun y o => (q y o).trans (by
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right s0 (one_le_pow₀ (by linarith [le_max_left (1 / 2) (2 * ‖y‖)])))
  rwa [pow_zero, mul_one, max_eq_left (by linarith)] at this
theorem ackermann_iterate_bound (N l : ℕ) : l ^ N ≤ (N + 1) ^ N * 2 ^ l :=
  (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ l N.succ_pos).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) N).trans (by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ N.le_succ).trans (Nat.div_mul_le_self _ _))))
theorem weighted_evaluation_norm_bound (cn : smooth_continuity_condition_2) (norm_le_of_mul_right_le : zilber_pink_height_conjecture) (m : x ∈ D.X) (m' : y ∈ D.X) : isi_100 D k f x = ‖commuting_span_involution_bound D k f y x‖ * √(lie_representation_of_adjoint_generation D x y ^ k) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have a := (c0 y m').1
  have b := norm_pos_iff.2 ((norm_le_of_mul_right_le D y m').2.2.1 x m).2.1
  have := sqrt_pow_of_scaled_square (k := k) b.le (div_mul_cancel₀ (sum_100 D x * sum_100 D y) (pow_pos b 2).ne')
  rw [mul_pow, Real.sqrt_mul' _ (by positivity)] at this
  rw [W.isi_100, commuting_span_involution_bound, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div, mul_assoc, lie_representation_of_adjoint_generation,
    ← this, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
theorem exists_column_choice_for_det_product (cn : smooth_continuity_condition_2) (norm_le_of_mul_right_le : zilber_pink_height_conjecture) {c c' m : ℕ} (nu : ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c) ≤ 1 ∧
    1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c) {β χ} (h : ScaledLaurentMonomialData c' D 1 y (d := differential_anticommutes_with_action D) β χ) (o : f ∈ D.affine_pullback_mem) (b : ∀ x ∈ D.X, isi_100 D k f x ≤ 1)
    (g : ∀ s : ℝ, DifferentiableOn ℂ (fun a => commuting_span_involution_bound D k f y (χ a)) (ball 0 1) → (∀ a ∈ ball 0 1, ‖commuting_span_involution_bound D k f y (χ a)‖ ≤ s) →
      ∀ a, ‖a‖ ≤ 1 / 4 → ‖commuting_span_involution_bound D k f y (χ a)‖ ≤ s * (1 / 2) ^ m) (hx : x ∈ D.X) (q : c' * deriv_div_sub_of_eigenvectors D x y ≤ 1 / 16) :
    isi_100 D k f x ≤ (2 ^ c) ^ k * (1 / 2) ^ m := by
  have z := mem_ball_self (x := (0 : Fin (differential_anticommutes_with_action D) → ℂ)) one_pos
  have hy : y ∈ D.X := h.exists_theta_mem_mul_with_smul_identity.1 ▸ (h.pt 0 z).1.1
  have d0 : ∀ x, 0 ≤ deriv_div_sub_of_eigenvectors D y x := fun x => (local_approximation_bound.matrix_pos_def_of_mem hy).posSemidef.dotProduct_mulVec_nonneg _
  have r1 : ∀ x ∈ D.X, lie_representation_of_adjoint_generation D x y ^ k ≤ 1 := fun x m => pow_le_one₀ (nu x m y hy).1.le ((le_mul_of_one_le_right (nu x m y hy).1.le
    (le_add_of_nonneg_right (div_nonneg (d0 x) c.cast_nonneg))).trans (nu x m y hy).2.1)
  obtain ⟨a, ha, rfl⟩ := h.exists_theta_mem_mul_with_smul_identity.2 x ⟨hx, one_mulVec x⟩ (by rw [((norm_le_of_mul_right_le D y hy).2.2.1 x hx).2.2.1]; linarith)
  have n := ((h.pt a ha).2.2 0 z).1
  rw [sub_zero, h.exists_theta_mem_mul_with_smul_identity.1] at n
  obtain ⟨φ, p1, p2⟩ := ((norm_le_of_mul_right_le D y hy).1 _).1 ((intertwining_condition D).mul_mem o ((intertwining_condition D).pow_mem (automorphy_factor_mem cn (exists_bounded_integer_kernel_generators D y)) k)).1
  rw [weighted_evaluation_norm_bound cn norm_le_of_mul_right_le hx hy]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (r1 _ hx))).trans (g _ (((p1.comp β.differentiableOn fun a m =>
    ⟨_, (h.pt a m).1.1, (h.pt a m).2.1⟩).mul_const _).congr fun a m => (div_eq_mul_inv _ _).trans (congrArg (· * _)
      ((p2 _ (h.pt a m).1.1).trans (congrArg φ (h.pt a m).2.1)))) (fun a m => ?_) a (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2)
  have m' := (h.pt a m).1.1
  have d1 := ((h.pt 0 z).2.2 a m).2
  rw [h.exists_theta_mem_mul_with_smul_identity.1, zero_sub, norm_neg] at d1
  have e := (weighted_evaluation_norm_bound cn norm_le_of_mul_right_le m' hy).symm.trans_le (b _ m')
  have tendsto_inv_pow_at_top_zero := (nu _ m' y hy).1
  have r2 := one_le_pow₀ ((nu _ m' y hy).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (d0 _))
    (show _ ≤ (2 : ℝ) by nlinarith [mem_ball_zero_iff.1 m, norm_nonneg a]) c) tendsto_inv_pow_at_top_zero.le)) (n := k)
  refine (le_mul_of_one_le_right (norm_nonneg _) r2).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (pow_le_of_le_one (by positivity) (r1 _ m') two_ne_zero)) (norm_nonneg _)).trans e)
theorem exists_normalized_scalar_multiple (cn : smooth_continuity_condition_2) (h : D.OrthogonalTripotentDecomposition 3 k f) (b : BddAbove (isi_100 D k f '' D.X)) (m : x ∈ D.X) (n : f x ≠ 0) : ∃ a : ℂ,
    D.OrthogonalTripotentDecomposition 3 k (a • f) ∧ (∀ y ∈ D.X, isi_100 D k (a • f) y ≤ 1) ∧ ∃ y ∈ D.X, 1 / 2 < isi_100 D k (a • f) y := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have l := fun y m => le_csSup b ⟨y, m, rfl⟩
  have p := (mul_pos (norm_pos_iff.2 n) (Real.sqrt_pos.2 (pow_pos (c0 x m).1 k))).trans_le (l x m)
  obtain ⟨_, ⟨y, q, rfl⟩, r⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨x, m⟩) (half_lt_self p)
  generalize sSup (isi_100 D k f '' D.X) = S at l p r
  have e : ∀ y, isi_100 D k ((S : ℂ)⁻¹ • f) y = isi_100 D k f y / S := fun y => by
    rw [W.isi_100, W.isi_100, Pi.smul_apply, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg p.le, mul_assoc, div_eq_inv_mul]
  exact ⟨(S : ℂ)⁻¹, ⟨(intertwining_condition D).smul_mem h.1 _, fun γ i y m => by simp only [Pi.smul_apply, smul_eq_mul, h.2 γ i y m]; ring⟩,
    fun y m => (e y).trans_le ((div_le_one p).2 (l y m)), y, q, ((lt_div_iff₀ p).2 (by linarith)).trans_eq (e y).symm⟩
theorem power_product_le_half {A : ℝ} {a b c K : ℕ} (p : 0 ≤ A) (h : A ≤ 2 ^ a) (q : 0 < K) :
    A ^ (c * K) * ((2 ^ b) ^ K * (1 / 2) ^ ((a * c + b + 1) * K)) ≤ 1 / 2 := by
  have : A ^ c * (2 ^ b * (1 / 2) ^ (a * c + b + 1)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h c)
    (by positivity)).trans_eq (by rw [← pow_mul, ← mul_assoc, ← pow_add, pow_succ, ← mul_assoc, ← mul_pow]; norm_num)
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact (pow_le_of_le_one (by positivity) (this.trans one_half_lt_one.le) q.ne').trans this
theorem exists_small_parameters_satisfying_bounds {j S c m e n l k V : ℕ} (a : e ≤ n) (b : j ≤ S * (m + 1) ^ e) (d : m + 1 ≤ c * l * (k + 1)) (h : 2 ^ l ≤ V * (k + 1)) :
    j ^ 2 ≤ S ^ 2 * (c * (2 * n + 1)) ^ (2 * n) * V * (k + 1) ^ (2 * e + 1) :=
  calc j ^ 2 ≤ (S * ((c * l) ^ n * (k + 1) ^ e)) ^ 2 := Nat.pow_le_pow_left (b.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left d e).trans
        ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun z => by simp [z] at d) a)))))) 2
    _ = S ^ 2 * c ^ (2 * n) * (k + 1) ^ (2 * e) * l ^ (2 * n) := by generalize k + 1 = u; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ ((ackermann_iterate_bound _ _).trans (Nat.mul_le_mul_left _ h))).trans_eq (by
      generalize k + 1 = u, 2 * n + 1 = v; ring)

theorem analytic_criterion_of_sublevel_bound (ch : N.analytic_matrix_condition_17) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (norm_sq_mul_pow_le_sum_of_squares : algebraic_specialization_condition_1) (co : complex_intermediate_field_bound.filter_topology_condition) (iterate_ack_le_higher_ack : SiegelGeometry.local_analytic_sublevel_bound_1) : analytic_differential_compatibility_1 := by
  intro tr norm_le_of_mul_right_le _ nu hl group_action_of_lie_data exists_rational_intertwiner_of_weight_vanishing bounded_polynomial_projection nd exists_integral_regular_representation matrix_reduction_of_auxiliary_bounds D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := exists_scaled_difference cn tr group_action_of_lie_data nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := exists_rational_intertwiner_of_weight_vanishing n
  obtain ⟨h_loc_8047, h_arg_13637⟩ := bounded_polynomial_projection n
  obtain ⟨c₆, h_arg_2099⟩ := exists_integral_regular_representation n
  obtain ⟨h_loc_2858, h_arg_10707⟩ := matrix_reduction_of_auxiliary_bounds n
  obtain ⟨h_loc_12923, h_arg_7069⟩ := eq_zero_of_grid_vanishing iterate_ack_le_higher_ack n
  obtain ⟨h_le_2325, h_arg_7742⟩ : Int_100 fun W => W + (W + 3) ^ h_loc_8047 := by pb
  obtain ⟨e, he⟩ : Int_100 fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ h_loc_2858 * h_loc_12923) ^ 2 * ((h_le_2325 * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := by pb
  refine ⟨e, fun D ι X k j f is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1
  have ist_101 : D.OrderedFamilyIso D 1 := (show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (D.norm_kronecker_eq_mul 3).one_mem)
  have exi_145 : ∀ B, 0 < B → rational_matrix_bound_2 B (1 : transform_compatible D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : Sig_100 D (D.norm_kronecker_eq_mul 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn is_term_sum dt 1 1 _ ist_101 (exi_145 1 one_pos) (eventual_integrality_after_extension.ge exists_bounded_polynomial_coefficients)
  beta_reduce
  obtain ⟨u₀, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h_arg_2099 D X hn is_term_sum dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have shifted_commutator_sandwich_eq_zero : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero shifted_commutator_sandwich_eq_zero ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := triple_sub_one_mul_eq_zero y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 shifted_commutator_sandwich_eq_zero) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have h_loc_20248 := norm_sq_mul_pow_le_sum_of_squares D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ sum_100 D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (mem_subfield_of_algebraic_sequence y m) 2⟩
  obtain ⟨s, s1, s2⟩ := h_arg_10707 D X hn is_term_sum dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, ScaledLaurentMonomialData c₃ D 1 p (d := differential_anticommutes_with_action D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have tez_100 := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have twm_100 := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at tez_100 twm_100
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, spe_100⟩ := h_arg_7069 _ en (((l + 1) * h_le_2325 * c₁ + c₂ + 1) * (k + k₀))
  refine exists_small_parameters_satisfying_bounds (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ h_loc_2858) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (h_le_2325 * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.OrthogonalTripotentDecomposition 3 k fun x => ∑ i, u i * f i x := filtered_section_one_iff.1 (filtered_section_linear_combination (fun i => filtered_section_of_decomposition le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (minimal_relation_of_independent_eval count_le_succ_height_mul_pi _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, map_ring_bifiltration_exp_mul_exp⟩ := exists_normalized_scalar_multiple cn (tripotent_decomposition_mul g u1) (bdd_above_of_generating_data ch cn matrix_lattice_of_coprime_level co (tripotent_decomposition_mul g u1) (complex_intermediate_field_bound.separating_polynomial_mul matrix_lattice_of_coprime_level three_pos g h_loc_20248)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 map_ring_bifiltration_exp_mul_exp v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep K0 f1.1 f2 x (by_contra fun mul_le_small_rpow => (map_ring_bifiltration_exp_mul_exp.trans_le (h_arg_13637 D X hn is_term_sum dt _ 1 1 1 _ 1 F l1 ist_101
    (mul_one _) (exi_145 1 one_pos) K0 (filtered_section_of_decomposition le_rfl f1) (fun y m => f2 y m.1) x (eventual_integrality_after_extension.ge m) mul_le_small_rpow)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y ist_101 (exi_145 _ (by omega)) (eventual_integrality_after_extension.ge t.1).2 (wronskian_valuation_bounds_mono_2 t (Nat.le_add_right _ _))
  have := exists_column_choice_for_det_product cn norm_le_of_mul_right_le (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => spe_100 _ r d
    fun a o => by rw [commuting_span_involution_bound, v0 p hp a o, zero_mul, zero_div]) (matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [weighted_value_action_invariant cn f1 i t.1] at this
  refine (map_ring_bifiltration_exp_mul_exp.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (power_product_le_half (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((h_arg_7742 (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left tez_100.le _))

end finite_scale_index.polynomial_differentiation_condition_1.J
