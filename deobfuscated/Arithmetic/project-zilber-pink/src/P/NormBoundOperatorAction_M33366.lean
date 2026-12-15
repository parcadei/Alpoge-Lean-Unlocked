import P.ExistsEmbeddingTensorRetraction_M94276
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticLinearRelations
open finite_scale_index finite_scale_index.L Matrix Complex Metric
open indexed_polynomial_row.GeometricallyPrimeLinearPresentation (fif_100 norm_mul_vec_le_card_mul)
variable {D : IsHypersurfacePresentation} {b : ℕ}

theorem dimension_bound_of_pointwise (definable_vector_combination : 4 ≤ b) (l : D.n ≤ b) (h : ∀ y ∈ D.X, let T := b * (1 + ‖y‖) ^ 2
    (∀ x, ‖x‖ ^ 2 ≤ T * (x ⬝ᵥ D.exists_exponential_summability y *ᵥ x)) ∧ ∀ i j, |D.exists_exponential_summability y i j| ≤ T) (U y N v) (o : D.lie_subspace_compatible U y) (p : D.HomogeneousMetricData U N v) (i j) :
    |(v i j : ℝ)| ≤ N * (b * (1 + ‖y‖)) ^ b := by
  obtain ⟨h1, h2⟩ := h y o.1
  obtain ⟨m, z⟩ := p.2 (Pi.single j 1)
  have k := local_approximation_bound.map_mem_of_generators_mem (toLinearMap₂' ℝ (scaled_mul_mem_filtration D.L ℝ) (cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1)))) ⊥ (fun a ha => by
    rw [toLinearMap₂'_apply', local_approximation_bound.real_cast_bilinear_form, z a ha]; simp) (local_approximation_bound.mul_vec_mem_residue_set o (local_approximation_bound.mem_real_span_of_rational_duals m))
  have e : |(v i j : ℝ)| ≤ ‖cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1))‖ := le_of_eq_of_le (by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]) (norm_le_pi_norm _ i)
  rw [toLinearMap₂'_apply', Submodule.mem_bot, ← neg_eq_zero, ← local_approximation_bound.bilinear_form_eq_trace, show cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) -
    prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1)) = Pi.single j (N : ℝ) - cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1)) from funext fun a => by
      by_cases c : a = j <;> simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, c], sub_dotProduct, single_dotProduct, sub_eq_zero] at k
  generalize cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1)) = w at k e
  have evr_100 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by decide) definable_vector_combination)
  have n : (D.n : ℝ) ≤ b ^ 2 := (Nat.cast_le.2 l).trans (le_self_pow₀ evr_100 two_ne_zero)
  have q : D.n * (b * (1 + ‖y‖) ^ 2) ^ 2 ≤ (b * (1 + ‖y‖)) ^ b := ((mul_le_mul_of_nonneg_right n (by positivity)).trans_eq (by ring)).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le evr_100 (le_add_of_nonneg_right (norm_nonneg y))) definable_vector_combination)
  have adjoint_relation_of_local_coordinates : 0 ≤ b * (1 + ‖y‖) ^ 2 := by positivity
  replace h1 := h1 w
  generalize b * (1 + ‖y‖) ^ 2 = T at h1 h2 q adjoint_relation_of_local_coordinates
  have s : (D.exists_exponential_summability y *ᵥ w) j ≤ D.n * (T * ‖w‖) := (Finset.sum_le_card_nsmul Finset.univ (fun a => D.exists_exponential_summability y j a * w a) _ fun a _ =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (h2 j a) (norm_le_pi_norm w a) (abs_nonneg _) adjoint_relation_of_local_coordinates))).trans_eq (by simp)
  have t := h1.trans (mul_le_mul_of_nonneg_left (k.symm.trans_le (mul_le_mul_of_nonneg_left s N.cast_nonneg)) adjoint_relation_of_local_coordinates)
  refine e.trans (le_trans (le_of_not_gt fun c => ?_) (mul_le_mul_of_nonneg_left q N.cast_nonneg))
  linarith [mul_pos (lt_of_le_of_lt (by positivity) c) (sub_pos.2 c)]

theorem norm_bound_operator_action {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (a : E →L[ℂ] V →L[ℂ] V) (F : V →L[ℂ] W) {e : E} {y : V} {x b : ℝ} (x1 : 1 ≤ x)
    (ha : ‖a‖ ≤ x) (he : ‖e‖ ≤ 1) (hF : ‖F‖ ≤ x) (hy : ‖y‖ ≤ x) (hb : 200 * x ^ 4 ≤ b) (z : a e y = 0) {q M : E → V →L[ℂ] V}
    (hq : ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g)) (hM : ∀ g, M g = q g * a g * (q e * a e) + (1 - q g * a g) * (1 - q e * a e))
    (m1 : M e = 1) {Φ : E → W} (hΦ : ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g y)))) : DifferentiableOn ℂ Φ (ball e b⁻¹) ∧
      (∀ g ∈ ball e b⁻¹, IsUnit (M g) ∧ ‖Φ g‖ ≤ b * ‖g - e‖) ∧ ∀ d, fderiv ℂ Φ e d = F (I • q e (a d y)) := by
  have delta_le_initial_mul_pow_two : 1 ≤ x ^ 4 := one_le_pow₀ x1
  have deformed_anticommutator : 1 ≤ x ^ 2 := one_le_pow₀ x1
  have exi_122 : 0 < b := by linarith
  have n1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have adjoin_bound_of_polynomial_relation := a.differentiable
  have dq : Differentiable ℂ q := by rw [funext hq]; fun_prop
  have matrix_directional_derivative : Differentiable ℂ M := by rw [funext hM]; fun_prop
  have evr_100 : ∀ g ∈ ball e 1, ‖q g‖ ≤ 2 * x ∧ ‖q g * a g‖ ≤ 4 * x ^ 2 ∧ ‖1 - q g * a g‖ ≤ 5 * x ^ 2 := fun g m => by
    have u : ‖a g‖ ≤ x * 2 := a.le_of_opNorm_le_of_le ha (by linarith [norm_sub_norm_le g e, mem_ball_iff_norm.1 m])
    have v : ‖q g‖ ≤ 2 * x := by
      have := norm_sub_le (I • (1 : V →L[ℂ] V)) (a g)
      rw [norm_smul, norm_I] at this
      rw [hq, norm_smul, norm_inv, Complex.norm_two]
      linarith
    have w : ‖q g * a g‖ ≤ 4 * x ^ 2 := (norm_mul_le_of_le v u).trans_eq (by ring)
    exact ⟨v, w, (norm_sub_le _ _).trans (by linarith)⟩
  have blm_100 : ∀ g ∈ ball e b⁻¹, g ∈ ball e 1 ∧ ‖1 - M g‖ ≤ 2⁻¹ := fun g m => by
    have u := ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) m
    have o := evr_100 e (mem_ball_self one_pos)
    have v := indexed_polynomial_row.GeometricallyPrimeLinearPresentation.filtered_section_of_local_factorization (B := 41 * x ^ 4) one_pos matrix_directional_derivative.differentiableOn (fun g m => (congrArg _ (hM g)).trans_le ((norm_add_le_of_le
      (norm_mul_le_of_le (evr_100 g m).2.1 o.2.1) (norm_mul_le_of_le (evr_100 g m).2.2 o.2.2)).trans_eq (by ring))) u
    have w := mem_ball_iff_norm.1 m
    rw [← mul_one b⁻¹, lt_inv_mul_iff₀ exi_122] at w
    rw [m1, norm_sub_rev (M g)] at v
    exact ⟨u, by linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e))]⟩
  have def_100 : ∀ g ∈ ball e b⁻¹, IsUnit (M g) := fun g m =>
    sub_sub_cancel 1 (M g) ▸ isUnit_one_sub_of_norm_lt_one ((blm_100 g m).2.trans_lt (by norm_num))
  have bounded_relation_complexity_of_projection : ∀ g ∈ ball e b⁻¹, DifferentiableAt ℂ (fun g => F ∘L (I • (Ring.inverse (M g) * q g))) g := fun g m =>
    (differentiableAt_const F).clm_comp ((((matrix_directional_derivative g).inverse (def_100 g m)).mul (dq g)).const_smul I)
  have frame_equiv : Φ = fun g => (F ∘L (I • (Ring.inverse (M g) * q g))) (a.flip y g) := funext hΦ
  refine ⟨fun g m => frame_equiv ▸ ((bounded_relation_complexity_of_projection g m).clm_apply (a.flip y).differentiableAt).differentiableWithinAt, fun g m => ⟨def_100 g m, ?_⟩, fun d => ?_⟩
  · have u : ‖Ring.inverse (M g)‖ ≤ 2 := by
      have := norm_add_le_of_le n1 (norm_mul_le_of_le (blm_100 g m).2 (le_refl ‖Ring.inverse (M g)‖))
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (def_100 g m), add_sub_cancel] at this
      linarith
    have v := (a (g - e)).le_of_opNorm_le_of_le (a.le_of_opNorm_le ha (g - e)) hy
    rw [map_sub, _root_.sub_apply, z, sub_zero] at v
    have w := ContinuousLinearMap.le_of_opNorm_le_of_le _ u ((q g).le_of_opNorm_le_of_le (evr_100 g (blm_100 g m).1).1 v)
    rw [hΦ]
    refine (F.le_of_opNorm_le_of_le hF (le_of_eq_of_le (by rw [norm_smul, norm_I, one_mul]) w)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e)), mul_nonneg (zero_le_one.trans delta_le_initial_mul_pow_two) (norm_nonneg (g - e))]
  · rw [frame_equiv, ((bounded_relation_complexity_of_projection e (mem_ball_self (inv_pos.2 exi_122))).hasFDerivAt.clm_apply (a.flip y).hasFDerivAt).fderiv]
    simp [z, m1]

theorem bounded_left_inverse_estimate (c : holds_after_finite_extension.HomogeneousConePresentation D) {G : Matrix (Fin c.N) (Fin D.n) ℂ} {R R' X b : ℝ} (matrix_submodule_bound_combined : 0 ≤ R) (integral_base_of_positive_level : 0 ≤ R') (s : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R)
    (mixed_anticommutator_eq_scaled_delta : ‖block_mem_lie_algebra_iff D.y₀‖ ≤ R + 1) (extend_with_witnesses : G * c.B = 1) (G2 : ∀ i j, ‖G i j‖ ≤ R') (hX : X = D.n * (D.n * R * (D.n * (R + 1))) + D.n * R' + (R + 1))
    (hb : 200 * X ^ 4 ≤ b) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ), 0 < b⁻¹ ∧ 0 < b ∧
    DifferentiableOn ℂ Φ (ball (fif_100 1) b⁻¹) ∧ (∀ h ∈ ball (fif_100 1) b⁻¹, ‖Φ h - c.cd D.y₀‖ ≤ b * ‖h - fif_100 1‖) ∧
    (∀ Z, fderiv ℂ Φ (fif_100 1) (fif_100 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, analytic_on_complex_ball.differential_height_family_condition D h → fif_100 (h.map ofReal) ∈ ball (fif_100 1) b⁻¹ → c.pt (Φ (fif_100 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D)
  have t1 : (0 : ℝ) ≤ D.n * (D.n * R * (D.n * (R + 1))) := by positivity
  have t2 : (0 : ℝ) ≤ D.n * R' := by positivity
  have first_variable_not_mem_ideal : 0 < X := by linarith
  have exi_122 : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨f, hf⟩ : ∃ f : (Fin D.n → Fin D.n → ℂ) →ₗ[ℂ] complex_coordinate_condition D.n ℂ →ₗ[ℂ] complex_coordinate_condition D.n ℂ, ∀ g v, f g v = ad D.L ℂ (of g *ᵥ block_mem_lie_algebra_iff D.y₀) *ᵥ v :=
    ⟨toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L ℂ ∘ₗ LinearMap.applyₗ (block_mem_lie_algebra_iff D.y₀) ∘ₗ toLin'.toLinearMap ∘ₗ (ofLinearEquiv ℂ).toLinearMap, fun _ _ => rfl⟩
  have fb : ∀ g v, ‖f g v‖ ≤ X * ‖g‖ * ‖v‖ := fun g v => by
    have u := (norm_mul_vec_le_card_mul (M := of g) (norm_nonneg g) (fun i j => (norm_le_pi_norm (g i) j).trans (norm_le_pi_norm g i)) _).trans
      (mul_le_mul_of_nonneg_left mixed_anticommutator_eq_scaled_delta (by positivity))
    rw [hf]
    generalize of g *ᵥ block_mem_lie_algebra_iff D.y₀ = w at u
    have := norm_mul_vec_le_card_mul (M := ad D.L ℂ w) (by positivity) (fun i j => le_of_eq_of_le (by
      simp [ad, Matrix.sum_apply, mulVec, dotProduct, mul_comm]) ((norm_le_pi_norm _ ()).trans ((norm_mul_vec_le_card_mul (M := of fun _ k =>
        (D.L.c k i j : ℂ)) matrix_submodule_bound_combined (fun _ k => (norm_intCast _).trans_le (s k i j)) w).trans
          (mul_le_mul_of_nonneg_left u (by positivity))))) v
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (show
      D.n * (D.n * R * (D.n * (R + 1))) ≤ (X : ℝ) by linarith) (norm_nonneg g))) (norm_nonneg v))
  obtain ⟨a, a1, a2⟩ : ∃ a : (Fin D.n → Fin D.n → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ →L[ℂ] complex_coordinate_condition D.n ℂ, ‖a‖ ≤ X ∧ ∀ g v,
      a (fif_100 g) v = ad D.L ℂ (g *ᵥ block_mem_lie_algebra_iff D.y₀) *ᵥ v := ⟨f.mkContinuous₂ X fb, f.mkContinuous₂_norm_le first_variable_not_mem_ideal.le fb, fun g => hf _⟩
  obtain ⟨F, f1, f2⟩ : ∃ F : complex_coordinate_condition D.n ℂ →L[ℂ] Fin c.N → ℂ, ‖F‖ ≤ X ∧ ∀ v, F v = G *ᵥ v := ⟨_, G.mulVecLin.mkContinuous_norm_le first_variable_not_mem_ideal.le
    fun v => (norm_mul_vec_le_card_mul integral_base_of_positive_level G2 v).trans (mul_le_mul_of_nonneg_right (by rw [Fintype.card_fin]; linarith) (norm_nonneg v)), fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : _ → complex_coordinate_condition D.n ℂ →L[ℂ] complex_coordinate_condition D.n ℂ, ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : _ → complex_coordinate_condition D.n ℂ →L[ℂ] complex_coordinate_condition D.n ℂ, ∀ g, M g = q g * a g * (q (fif_100 1) * a (fif_100 1)) +
    (1 - q g * a g) * (1 - q (fif_100 1) * a (fif_100 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → Fin c.N → ℂ, ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g (block_mem_lie_algebra_iff D.y₀)))) := ⟨_, fun _ => rfl⟩
  have bracket_quadratic_form_le : ∀ g v, q g v = (2 : ℂ)⁻¹ • (I • v - a g v) := fun g v => by rw [hq]; rfl
  have e1 : (1 : transform_compatible D.n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
  have p1 : ∀ (g : transform_compatible D.n ℝ) v, q (fif_100 (g.map ofReal)) (a (fif_100 (g.map ofReal)) v) = D.pm (g *ᵥ D.y₀) *ᵥ v := fun g v => by
    rw [bracket_quadratic_form_le, a2, a2, ← complexify_mul_vec_1, IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  have p0 := p1 1
  rw [e1, one_mulVec] at p0
  have p2 : ∀ (g : transform_compatible D.n ℝ) v, M (fif_100 (g.map ofReal)) v = (D.pm (g *ᵥ D.y₀) * D.pm D.y₀ + (1 - D.pm (g *ᵥ D.y₀)) * (1 - D.pm D.y₀)) *ᵥ v :=
    fun g v => by
      simp only [hM, _root_.add_apply, ContinuousLinearMap.mul_apply, _root_.sub_apply,
        ContinuousLinearMap.one_apply, p0, p1, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨d1, d2, d3⟩ := norm_bound_operator_action a F (e := fif_100 1) (show (1 : ℝ) ≤ X by linarith) a1 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by rw [fif_100, one_apply]; split_ifs <;> simp) f1 (by linarith) hb
    (by rw [a2, one_mulVec, ad_mul_vec_self_1]) hq hM (ContinuousLinearMap.ext fun v => by
      rw [← e1, p2]
      simp only [add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, fib_100.Ab.projection_mul_vec_idempotent m0, ContinuousLinearMap.one_apply]
      abel) hΦ
  have projection_eq_of_bracket_eq_zero : ∀ g : transform_compatible D.n ℝ, g *ᵥ D.y₀ ∈ D.X → fif_100 (g.map ofReal) ∈ ball (fif_100 1) (b : ℝ)⁻¹ → Φ (fif_100 (g.map ofReal)) = c.cd (g *ᵥ D.y₀) :=
    fun g u m => by
      have k := fun w => (p2 g _).symm.trans (ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (d2 _ m).1) w)
      have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w => ⟨_, k w⟩))
      rw [hΦ, p1, f2, ← one_mulVec (c.cd _), ← extend_with_witnesses, ← mulVec_mulVec, (c.bij.2 _ u).2.2]
      exact congrArg (fun w => G *ᵥ I • w) ((one_mulVec _).symm.trans ((congrArg (· *ᵥ _) i.symm).trans ((mulVec_mulVec _ _ _).symm.trans
        (congrArg _ (k _)))))
  have transpose_mul_form_eq_form_mul := projection_eq_of_bracket_eq_zero 1 (by rwa [one_mulVec]) (e1.symm ▸ mem_ball_self (inv_pos.2 exi_122))
  have closed_pair_orbit_bound := (d2 _ (mem_ball_self (inv_pos.2 exi_122))).2
  rw [e1, one_mulVec] at transpose_mul_form_eq_form_mul
  rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, transpose_mul_form_eq_form_mul] at closed_pair_orbit_bound
  refine ⟨Φ, G.mulVecLin ∘ₗ (D.pm D.y₀).mulVecLin, inv_pos.2 exi_122, exi_122, d1, fun g m => by rw [closed_pair_orbit_bound, sub_zero]; exact (d2 g m).2,
    fun Z => ⟨?_, ?_⟩, fun g r m => (congrArg c.pt (projection_eq_of_bracket_eq_zero g (r.2 _ m0) m)).trans (c.bij.2 _ (r.2 _ m0)).2.1⟩
  · have j := congrArg (· *ᵥ Z) (ad_cube_eq_neg D.mem)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec] at j
    rw [d3, f2, bracket_quadratic_form_le, a2, a2, one_mulVec, ad_mul_vec_eq_neg_swap _ (block_mem_lie_algebra_iff D.y₀), ad_mul_vec_eq_neg_swap Z, mulVec_neg, neg_neg, j, sub_neg_eq_add, smul_comm, smul_add, smul_smul,
      I_mul_I, neg_one_smul, neg_add_eq_sub]
    refine congrArg (G *ᵥ ·) ?_
    rw [mulVecLin_apply, IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  · obtain ⟨w, hw⟩ := holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c lie_norm_bound lie_matrix_norm_bound Z
    show c.B *ᵥ G *ᵥ D.pm D.y₀ *ᵥ Z = _
    rw [← hw, mulVec_mulVec w G, extend_with_witnesses, one_mulVec]

end PolynomialMethods.ArithmeticLinearRelations
