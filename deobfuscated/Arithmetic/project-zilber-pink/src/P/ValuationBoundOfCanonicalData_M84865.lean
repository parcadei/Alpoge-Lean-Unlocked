import P.ExistsKernelVectorOrBoundedMultiplier_M47783
import P.ExistsMaximalIdealOfValuation_M37331
import P.HypersurfaceQuadraticFormNonneg_M99484

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.E
open Matrix Complex finite_scale_index.L Metric Finset
open W (valuative_differential_condition matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over WronskianValuationBounds theta_relation_ideal_1 ThetaLevelHypotheses isi_100)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
variable {D₁ D : IsHypersurfacePresentation} {g : Matrix (Fin D.n) (Fin D₁.n) ℝ} {g' : Matrix (Fin D₁.n) (Fin D.n) ℝ} {t P : transform_compatible D₁.n ℝ} {j : ℕ}
theorem inverse_exists_of_full_rank {m n : ℕ} (e : m = n) {g : Matrix (Fin n) (Fin m) ℝ} (r : g.rank = m) :
    ∃ g' : Matrix (Fin m) (Fin n) ℝ, g * g' = 1 ∧ g' * g = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (mul_vec_injective_of_full_column_rank g r)
  exact ⟨_, u.mul_inv, u.inv_mul⟩
theorem homogeneous_relation_matrix {d : ℕ} {G : (Fin d → ℂ) → ℂ} (h : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (r1 : r < 1) : ∃ ζ : ℂ, ‖ζ‖ = r ∧
    ‖G 0‖ ^ Fintype.card (Fin d × Fin 4) ≤ ∏ p : Fin d × Fin 4, ‖G (Pi.single p.1 (I ^ p.2.1 * ζ))‖ := by
  obtain ⟨ζ, m, k⟩ := exists_mem_frontier_isMaxOn_norm (f := fun ζ : ℂ => ∏ p : Fin d × Fin 4, G (Pi.single p.1 (I ^ p.2.1 * ζ)))
    isBounded_ball ⟨0, mem_ball_self tendsto_inv_pow_at_top_zero⟩ (DifferentiableOn.diffContOnCl_ball (U := ball 0 1) (.fun_finset_prod fun p _ => h.comp
      ((ContinuousLinearMap.single ℂ (fun _ => ℂ) p.1).differentiable.comp (differentiable_id.const_mul _)).differentiableOn
        fun ζ m => by simpa [Pi.norm_single] using m) (closedBall_subset_ball r1))
  rw [frontier_ball _ tendsto_inv_pow_at_top_zero.ne'] at m
  exact ⟨ζ, mem_sphere_zero_iff_norm.1 m, by simpa [norm_prod] using k (subset_closure (mem_ball_self tendsto_inv_pow_at_top_zero))⟩
theorem eq_zero_of_commuting_and_kernel (s : valuative_differential_condition D) {ω : transform_compatible D.n ℝ} (c : ∀ x, ω * ad D.L ℝ x = ad D.L ℝ x * ω) {v} (v0 : v ≠ 0) (e : ω *ᵥ cartier_operator_of_perfect_field v = 0) : ω = 0 := by
  have := (s.2 (LinearMap.ker (ω.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _)) fun x y (m : ω *ᵥ cartier_operator_of_perfect_field y = 0) =>
    show ω *ᵥ cartier_operator_of_perfect_field _ = 0 by
      rw [show cartier_operator_of_perfect_field (ad D.L ℚ x *ᵥ y) = ad D.L ℝ (cartier_operator_of_perfect_field x) *ᵥ cartier_operator_of_perfect_field y from funext fun i => by simp [cartier_operator_of_perfect_field, ad, mulVec, dotProduct, Matrix.sum_apply],
        mulVec_mulVec, c, ← mulVec_mulVec, m, mulVec_zero]).resolve_left fun z => v0 (z.le e)
  ext a b
  have k : ω *ᵥ cartier_operator_of_perfect_field (Pi.single b 1) = 0 := this.ge Submodule.mem_top
  rw [show cartier_operator_of_perfect_field (Pi.single b 1) = Pi.single b 1 from funext fun i => by by_cases o : i = b <;> simp [cartier_operator_of_perfect_field, o], mulVec_single_one] at k
  exact congrFun k a
theorem eventually_analytic_orbit_relation (gp : prime_power_residue_ring) (hI : PositiveTraceInvolution D₁ t D₁.y₀) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) {y} (m : y ∈ ThetaLevelHypotheses D₁ t) :
    ∃ h, theta_relation_ideal_1 D₁ D₁ h ∧ IsUnit h ∧ h *ᵥ D₁.y₀ = y ∧ P * h = h * P ∧ ∀ x ∈ ThetaLevelHypotheses D₁ t, h *ᵥ x ∈ ThetaLevelHypotheses D₁ t := by
  obtain ⟨v, -, e, f⟩ := ((gp D₁).2.2.2.2 _ hI.2.2.2).2.2.1 y m.1
  have a := ((gp D₁).2.2.1 _ ((gp D₁).2.1 v)).1
  have u := (isUnit_iff_isUnit_det _).2 a.1.1
  have c : Commute t (ad D₁.L ℝ v) := (hI.1.1.2 v).trans (by rw [f t hI.1 m.2 hI.2.2.1])
  exact ⟨_, ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, a.1.2, e ▸ m.1⟩, u, e.symm, Commute.exp_right (pc v),
    fun x k => ⟨a.2 x k.1, by rw [mulVec_mulVec, c.exp_right.eq, ← mulVec_mulVec, k.2]⟩⟩
section
variable (a : theta_relation_ideal_1 D₁ D g) (i : g * g' = 1) (i' : g' * g = 1)
include a i
theorem adjoint_conjugation (x) : ad D.L ℝ (g *ᵥ x) = g * ad D₁.L ℝ x * g' := by rw [a.2.2.1, Matrix.mul_assoc, i, mul_one]
omit a in
theorem congruence_inverse_cancel_1 (Q : transform_compatible D.n ℝ) (B : Matrix (Fin D.n) (Fin j) ℝ) : (g' * B)ᵀ * (gᵀ * Q * g) * (g' * B) = Bᵀ * Q * B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.mul_assoc g, Matrix.mul_assoc _ g, i,
    Matrix.one_mul, Matrix.mul_one]
include i'
theorem pullback_preserves_killing_matrix : gᵀ * scaled_mul_mem_filtration D.L ℝ * g = scaled_mul_mem_filtration D₁.L ℝ := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← bilinear_form_pullback, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, adjoint_conjugation a i v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.2.2.1, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, i', one_mul]
theorem pullback_preserves_metric (x) : gᵀ * D.exists_exponential_summability (g *ᵥ x) * g = D₁.exists_exponential_summability x := by
  rw [IsHypersurfacePresentation.exists_exponential_summability, IsHypersurfacePresentation.exists_exponential_summability, ← pullback_preserves_killing_matrix a i i', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add g, Matrix.smul_mul, Matrix.mul_smul, sq, sq, Matrix.mul_assoc, ← a.2.2.1,
    ← Matrix.mul_assoc (ad _ _ _), ← a.2.2.1, Matrix.mul_assoc g, Matrix.one_mul, Matrix.mul_one]
theorem valuation_bound_of_canonical_data (s : valuative_differential_condition D) (P0 : P ≠ 0) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) (w : g * P * g' ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D))
    {S : Set (transform_compatible D.n ℤ)} (hS : (Submodule.span ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le '' S) : Set (transform_compatible D.n ℚ)) = matrix_sequence_congruence D) {y} {H : ℝ} (m : y ∈ D.X)
    (b : ∀ ω ∈ S, ∀ v, quadratic_forms_eq_sum_embeddings D y (ω.map Int.cast *ᵥ v) ≤ H * quadratic_forms_eq_sum_embeddings D y v) (k : ∀ v w, (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w) ^ 2 ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w)
    {B : Matrix (Fin D.n) (Fin (j + 1)) ℤ} (r : (B.map (Int.cast : ℤ → ℝ)).rank = j + 1)
    (h : ∀ l, integral_matrix_cast_eq (D.exists_exponential_summability y) (Bᵀ l) < 1 ∧ ∀ w, integral_matrix_cast_eq (D.exists_exponential_summability y) w ≤ H * integral_matrix_cast_eq (D.exists_exponential_summability y) (Bᵀ l) → ∃ z, w = B *ᵥ z) :
    let B' := g' * B.map (Int.cast : ℤ → ℝ)
    B'.rank = j + 1 ∧ B'ᵀ * scaled_mul_mem_filtration D₁.L ℝ * B' = 0 ∧ (∃ A : transform_compatible (j + 1) ℝ, P * B' = B' * A) ∧ P * B' ≠ 0 := by
  have c : ∀ l, (B.map (Int.cast : ℤ → ℝ))ᵀ l = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Bᵀ l)) := fun l => funext fun _ => (Rat.cast_intCast _).symm
  have e : P * g' = g' * (g * P * g') := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i', one_mul]
  refine ⟨(rank_le_width _).antisymm ?_, ?_, ?_, fun z => P0 ?_⟩
  · have := rank_mul_le_right g (g' * B.map (Int.cast : ℤ → ℝ))
    rwa [← Matrix.mul_assoc, i, Matrix.one_mul, r] at this
  · rw [← pullback_preserves_killing_matrix a i i', congruence_inverse_cancel_1 i]
    ext l l'
    have := (k _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (hypersurface_quadratic_form_nonneg D m _) (h l).1 (h l').1.le)
    refine (dotProduct_mulVec ((B.map Int.cast)ᵀ l) (scaled_mul_mem_filtration D.L ℝ) ((B.map Int.cast)ᵀ l')).symm.trans ?_
    rw [c, c]
    rw [show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Bᵀ l)) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Bᵀ l')) = (Bᵀ l ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ Bᵀ l' : ℤ) by
      simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, dotProduct, mulVec, scaled_mul_mem_filtration]] at this ⊢
    exact Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ((sq_lt_one_iff_abs_lt_one _).1 (by exact_mod_cast this)))
  · let V := (LinearMap.range (mulLeftLinearMap (Fin (j + 1)) ℝ (B.map (Int.cast : ℤ → ℝ)))).comap
      (mulRightLinearMap (Fin D.n) ℝ (B.map (Int.cast : ℤ → ℝ)))
    have : Submodule.span ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le '' S) ≤ (V.restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix := Submodule.span_le.2 (by
      rintro _ ⟨ω, o, rfl⟩
      choose z hz using fun l => (h l).2 (ω *ᵥ Bᵀ l) (by rw [integral_matrix_cast_eq, cast_mul_vec]; exact b ω o _)
      refine ⟨(of z)ᵀ.map Int.cast, Matrix.ext fun l l' => ?_⟩
      simpa [mul_apply, mulVec, dotProduct, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le] using congrArg (fun v => ((v l : ℤ) : ℝ)) (hz l').symm)
    obtain ⟨A, hA⟩ := Submodule.span_le (p := V).2 (by rintro _ ⟨ω, o, rfl⟩; exact this (hS.ge o)) w
    exact ⟨A, by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc g']; exact congrArg _ hA.symm⟩
  have := eq_zero_of_commuting_and_kernel s (ω := g * P * g') (fun x => by
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, adjoint_conjugation a i]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g' g, i', Matrix.one_mul]
    rw [← Matrix.mul_assoc P, pc, Matrix.mul_assoc]) (v := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Bᵀ 0)) (fun o => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun
      (mul_vec_injective_of_full_column_rank _ r (a₁ := Pi.single 0 1) (a₂ := 0) (by
        rw [mulVec_single_one, mulVec_zero]; exact (c 0).trans (o ▸ funext fun _ => Rat.cast_zero))) 0))) (by
    rw [← c, show _ *ᵥ _ = (g * P * g' * B.map (Int.cast : ℤ → ℝ))ᵀ 0 from rfl, Matrix.mul_assoc, Matrix.mul_assoc, z, Matrix.mul_zero]
    rfl)
  rw [← mul_one P, ← i', ← Matrix.mul_assoc, e, this, Matrix.mul_zero, Matrix.zero_mul]
end
theorem faithful_killing_representation : measure_regularity_condition_2 := fun tr norm_le_of_mul_right_le gp nu uniform_points_aux scaled_observable_preserves_invariant_tensors exists_maximal_ideal_of_valuation prime_dvd_of_deriv_eq_zero_of_residue_eq_zero D₁ t P bounded_relation_complexity_of_section_coordinate tt ty hW P0 PP pc => by
  have hI : PositiveTraceInvolution D₁ t D₁.y₀ := ⟨bounded_relation_complexity_of_section_coordinate, tt, ty, mem_connectedComponentIn D₁.mem⟩
  obtain ⟨c₁, -, nu⟩ := nu D₁.n
  obtain ⟨c₂, -, uniform_points_aux⟩ := uniform_points_aux D₁.n
  obtain ⟨d, -, -, β, χ, ch⟩ := uniform_points_aux D₁ le_rfl t _ hI
  obtain ⟨r, s, h_loc_230, tendsto_inv_pow_at_top_zero, r1, s0, eta_pos, matrix_reduction_of_auxiliary_bounds⟩ := exists_maximal_ideal_of_valuation D₁ t P hI hW PP pc c₂ d β χ ch
  obtain ⟨η, h_le_2666, h_le_4011, eta_pos⟩ : ∃ η ≤ h_loc_230, η ≤ 1 ∧ 0 < η := ⟨_, min_le_left _ _, min_le_right _ _, lt_min eta_pos one_pos⟩
  obtain ⟨c₃, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero D₁.n
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  choose K K1 lt using fun n => exists_kernel_vector_or_bounded_multiplier scaled_observable_preserves_invariant_tensors n s0 eta_pos h_le_4011 T1
  choose m hm using fun n => exists_uniform_power_bound_1 scaled_observable_preserves_invariant_tensors n s0
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (K D₁.n) one_lt_two
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * 2 ^ c₁ : ℝ) (Real.one_lt_exp_iff.2 (half_pos eta_pos))
  obtain ⟨c, hc⟩ : ∃ c, c = (a + c₃) * (D₁.n + 1) + m D₁.n * C * 2 := ⟨_, rfl⟩
  refine ⟨c, fun D g X Z k f h_loc_14320 real_imag_entry_realizations w dt com_109 hf b x h_loc_10280 exists_rational_intertwiner_of_weight_vanishing => ?_⟩
  rw [real_imag_entry_realizations.2.1] at ha hc
  obtain ⟨-, S, hS, cont_diff_at_smul_fderiv_apply⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero D X real_imag_entry_realizations.2.1.ge h_loc_14320 dt
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have extend_with_witnesses := one_le_mul_of_one_le_of_one_le (K1 D.n) H1
  have coordinate_variable := (tr D₁ D g real_imag_entry_realizations).1.1
  have pd := fun y (u : y ∈ ThetaLevelHypotheses D₁ t) => domain_matrix_pos_def D (coordinate_variable u.1)
  let α := fun y => exists_bounded_projective_scaling s (K D.n * (X + 2) ^ c₃) (D.exists_exponential_summability (g *ᵥ y))
  have h_loc_8021 : ∀ y ∈ ThetaLevelHypotheses D₁ t, 1 ≤ α y := fun y u => one_le_projective_scaling scaled_observable_preserves_invariant_tensors (pd y u) extend_with_witnesses
  have zero_free_polydisc_iff_ring_bifiltration : ∀ x ∈ D.X, ∀ y ∈ D.X, deriv_div_sub_of_eigenvectors D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.exists_exponential_summability y - D.exists_exponential_summability x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((domain_matrix_pos_def D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (domain_matrix_pos_def D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D real_imag_entry_realizations.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (hypersurface_quadratic_form_nonneg D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have h_le_7711 : ∀ D' g, theta_relation_ideal_1 D₁ D' g → ∀ a ∈ ball 0 1, deriv_div_sub_of_eigenvectors D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ deriv_div_sub_of_eigenvectors D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g real_imag_entry_realizations a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [deriv_div_sub_of_eigenvectors, deriv_div_sub_of_eigenvectors, ← mulVec_sub, ← mulVec_sub, (tr _ _ g real_imag_entry_realizations).2.1, (tr _ _ g real_imag_entry_realizations).2.1, ← ch.exists_theta_mem_mul_with_smul_identity.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.DifferentiablePointGerm f → (∀ y ∈ ThetaLevelHypotheses D₁ t, isi_100 D₁ k f y ≤ 1) → 0 < isi_100 D₁ k f x → ∃ y ∈ ThetaLevelHypotheses D₁ t, WronskianValuationBounds D ((X + 2) ^ c) (g *ᵥ y) ∧
      isi_100 D₁ k f x / α x ^ (C * (k + 1)) ≤ isi_100 D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ isi_100 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine exists_uniform_bound_of_induction (Φ := fun y => isi_100 D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (h_loc_8021 y u))).trans
      (b y u)) (fun y u mul_le_small_rpow => ?_) h_loc_10280 (div_pos p (pow_pos (one_pos.trans_le (h_loc_8021 x h_loc_10280)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, exists_residue_hom, h_loc_8808, rfl, normalized_coordinate_ratio, exists_support_pairing⟩ := eventually_analytic_orbit_relation gp hI pc u
    have h_loc_1158 : theta_relation_ideal_1 D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 h_loc_8808)).trans real_imag_entry_realizations.1, real_imag_entry_realizations.2.1, fun x => by
      rw [Matrix.mul_assoc, exists_residue_hom.2.2.1, ← Matrix.mul_assoc, real_imag_entry_realizations.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ coordinate_variable u.1⟩
    obtain ⟨g', i, i'⟩ := inverse_exists_of_full_rank real_imag_entry_realizations.2.1 h_loc_1158.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := h_loc_8808.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← normalized_coordinate_ratio, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => exists_support_pairing _ (ch.pt a v).1
    have paired_bounds_of_monomial_circuit : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), g_of_lefschetz_and_symmetric_operators (D₁.exists_exponential_summability x) (g' * B) = g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [g_of_lefschetz_and_symmetric_operators, ← pullback_preserves_metric h_loc_1158 i i', congruence_inverse_cancel_1 i, mulVec_mulVec, g_of_lefschetz_and_symmetric_operators]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt D.n _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => mul_le_small_rpow ⟨coordinate_variable u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.le.trans (pow_le_pow_left₀ two_pos.le log_product_ratio_le_matrix_bound a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (hypersurface_quadratic_form_nonneg D (coordinate_variable u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := valuation_bound_of_canonical_data (j := j) (B := B) h_loc_1158 i i' h_loc_14320 P0 pc w' hS (coordinate_variable u.1) (fun ω o => cont_diff_at_smul_fderiv_apply ω o _ (coordinate_variable u.1))
        (fun v w => ((nu D real_imag_entry_realizations.2.1.ge _ (coordinate_variable u.1) _ (coordinate_variable u.1)).2.2.2.2.2.2.2 v w).2) r l
      matrix_reduction_of_auxiliary_bounds ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (h_loc_8021 y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := zero_free_polydisc_iff_ring_bifiltration _ (coordinate_variable u.1) _ (coordinate_variable u.1) (by simp [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [tendsto_inv_pow_at_top_zero.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos eta_pos (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have integral_of_derivation_valuation_bounds : ∀ F, D₁.DifferentiablePointGerm F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, def_101, ist_100⟩ := ((norm_le_of_mul_right_le D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h exists_residue_hom).2.2.2.1 F).1 o)
      exact (def_101.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (ist_100 _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have eventually_eq_of_equal_invariants := fun x v => ((norm_le_of_mul_right_le D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => kernel_power_estimate D₁ k f x _ (eventually_eq_of_equal_invariants x v) (norm_pos_iff.2 (eventually_eq_of_equal_invariants _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := homogeneous_relation_matrix (((integral_of_derivation_valuation_bounds f hf).fun_mul ((integral_of_derivation_valuation_bounds _ (differentiable_germ_automorphy_factor D₁ (exists_bounded_integer_kernel_generators D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(sum_100 D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) tendsto_inv_pow_at_top_zero r1
    obtain ⟨p, l'⟩ := specializes_of_normalized_monomials (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := h_le_7711 D _ h_loc_1158 _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), zero_free_polydisc_iff_ring_bifiltration _ (coordinate_variable (fx _ (ms p ζ e)).1) _ (coordinate_variable u.1) (by simpa only [mulVec_mulVec] using o.1),
          zero_free_polydisc_iff_ring_bifiltration _ (coordinate_variable u.1) _ (coordinate_variable (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [paired_bounds_of_monomial_circuit] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pos_def_congruence_of_full_rank (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show lie_representation_of_adjoint_generation D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (eventually_eq_of_equal_invariants _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.exists_theta_mem_mul_with_smul_identity.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨def_101, -, ist_100, -⟩ := nu D₁ le_rfl _ v _ u.1
        have matrix_criterion_of_valuation_reduction := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (ist_100.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (hypersurface_quadratic_form_nonneg D₁ u.1 _)) ((add_le_add le_rfl
            (h_le_7711 _ h exists_residue_hom _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) def_101.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) matrix_criterion_of_valuation_reduction k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ isi_100 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((norm_le_of_mul_right_le D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [isi_100])
      (by simp [isi_100])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have ScaledDerivationConditions := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (h_loc_8021 x h_loc_10280)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (h_loc_8021 y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (h_loc_8021 x h_loc_10280))
      (hm D.n _ Z (X + Z + 2) _ (pd x h_loc_10280) extend_with_witnesses (by linarith) ScaledDerivationConditions (by linarith) exists_rational_intertwiner_of_weight_vanishing.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))

end finite_scale_index.polynomial_differentiation_condition_1.E
