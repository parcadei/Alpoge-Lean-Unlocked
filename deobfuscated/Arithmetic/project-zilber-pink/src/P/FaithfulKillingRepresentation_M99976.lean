import P.ValuationBoundOfCanonicalData_M84865
import P.ExistsUniformPolynomialExponent_M65894

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.E
open Matrix Complex finite_scale_index.L Metric Finset
open W (valuative_differential_condition matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over WronskianValuationBounds theta_relation_ideal_1 ThetaLevelHypotheses isi_100)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
theorem period_estimate_of_positive_trace (tr : monomial_parameter_count_condition) (norm_le_of_mul_right_le : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (scaled_observable_preserves_invariant_tensors : ReducedPeriodMatrixBounds) (exists_maximal_ideal_of_valuation : PolynomialMethods.weighted_residue_bound.iterate_continuity_condition) (D₁ D : IsHypersurfacePresentation) {t P : transform_compatible D₁.n ℝ} {R c c₃ X Z k : ℕ} {μ : ℝ} {g f}
    (hI : PositiveTraceInvolution D₁ t D₁.y₀) (hP : PolynomialMethods.weighted_residue_bound.OrthogonalIdempotentDecomposition D₁ P) (ir : PolynomialMethods.weighted_residue_bound.polynomial_level_ideal R D₁ D₁.y₀ t P) (not_countable_image_ball : PolynomialMethods.weighted_residue_bound.UnitRatioConditions R D₁.n) (mem_theta_addition_law_iff : μ ≤ R)
    (hμ : PolynomialMethods.weighted_residue_bound.preserves_invariant_tensors μ D.n) (exi_119 : c₃ ≤ R) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : PolynomialMethods.weighted_residue_bound.FiniteReductionBounds c₃ D X) (definable_exists_of_reindexing : PolynomialMethods.weighted_residue_bound.X 4 R ≤ c) (h_loc_14320 : valuative_differential_condition D) (real_imag_entry_realizations : theta_relation_ideal_1 D₁ D g)
    (w : ∀ ω : transform_compatible D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D)) (com_109 : 0 < k) (hf : D₁.DifferentiablePointGerm f)
    (b : ∀ y ∈ ThetaLevelHypotheses D₁ t, isi_100 D₁ k f y ≤ 1) {x} (h_loc_10280 : x ∈ ThetaLevelHypotheses D₁ t) (exists_rational_intertwiner_of_weight_vanishing : WronskianValuationBounds D Z (g *ᵥ x)) :
    ∃ y ∈ ThetaLevelHypotheses D₁ t, WronskianValuationBounds D ((X + 2) ^ c) (g *ᵥ y) ∧ isi_100 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * isi_100 D₁ k f y := by
  obtain ⟨local_pair_relation, nR, c₁, l1, c₂, exists_square_decomposition_of_quartic, -, value_group_bound_le⟩ := id not_countable_image_ball
  obtain ⟨d, exists_continuous_polynomial_divided_difference, -, β, χ, ch⟩ := (value_group_bound_le D₁ le_rfl).2 t _ hI
  obtain ⟨r, s, η, tendsto_inv_pow_at_top_zero, r1, s1, s2, h_le_2666, h_le_4011, matrix_reduction_of_auxiliary_bounds⟩ := exists_maximal_ideal_of_valuation D₁ t P R c₂ d β χ not_countable_image_ball hI hP ir exists_square_decomposition_of_quartic
    (exists_continuous_polynomial_divided_difference.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR)) ch
  obtain ⟨P0, -, pc⟩ := hP
  have nu := fun D l x u y v => (value_group_bound_le D l).1 x u y v
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  obtain ⟨s0, eta_pos, a, C, ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩, hC, hc⟩ := exists_uniform_polynomial_exponent_1 local_pair_relation (real_imag_entry_realizations.2.1.ge.trans nR) l1 exi_119 s1 s2 h_le_2666 definable_exists_of_reindexing
  obtain ⟨K, K1, ha, lt⟩ := exists_scale_for_lower_bound_or_sum_decay scaled_observable_preserves_invariant_tensors hμ s0 eta_pos h_le_4011 T1 u1 (mem_theta_addition_law_iff.trans mem_subfield_of_algebraic_sequence) triple_sub_one_mul_eq_zero u4
  have hm := projective_scaling_le_pow scaled_observable_preserves_invariant_tensors hμ (a := R) (mem_theta_addition_law_iff.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)) s0
  rw [← pow_mul] at ha
  generalize D.n + (R + (R + 1) * D.n) * ⌈s⌉₊ = m at hm hc
  clear u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 value_group_bound_le not_countable_image_ball ir exists_maximal_ideal_of_valuation s1 h_le_2666 definable_exists_of_reindexing hμ mem_theta_addition_law_iff
  generalize a * 13 = a at ha hc
  obtain ⟨-, S, hS, cont_diff_at_smul_fderiv_apply⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have extend_with_witnesses := one_le_mul_of_one_le_of_one_le (K1) H1
  have coordinate_variable := (tr D₁ D g real_imag_entry_realizations).1.1
  have pd := fun y (u : y ∈ ThetaLevelHypotheses D₁ t) => domain_matrix_pos_def D (coordinate_variable u.1)
  let α := fun y => exists_bounded_projective_scaling s (K * (X + 2) ^ c₃) (D.exists_exponential_summability (g *ᵥ y))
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
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => mul_le_small_rpow ⟨coordinate_variable u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.trans (pow_le_pow_left₀ two_pos.le log_product_ratio_le_matrix_bound a))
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
      (hm _ Z (X + Z + 2) _ (pd x h_loc_10280) extend_with_witnesses (by linarith) ScaledDerivationConditions (by linarith) exists_rational_intertwiner_of_weight_vanishing.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))
theorem _root_.PolynomialMethods.weighted_residue_bound.ValuedPolynomialEvaluation.faithful_killing_representation : PolynomialMethods.weighted_residue_bound.measure_regularity_condition_2 := fun tr norm_le_of_mul_right_le gp scaled_observable_preserves_invariant_tensors exists_maximal_ideal_of_valuation D y l P R c c' Y Z k m f not_countable_image_ball mem_theta_addition_law_iff hm exi_119 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h_loc_14320 _ hI hP ir definable_exists_of_reindexing com_109 hf b x homogeneous_relation_matrix exists_rational_intertwiner_of_weight_vanishing => by
  have hy := hI.2.2.2
  have e := analytic_on_complex_ball.P.rebase_carrier hy
  have real_imag_entry_realizations : theta_relation_ideal_1 (analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy) D 1 := ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by rw [one_mulVec, Matrix.one_mul, Matrix.mul_one],
    (one_mulVec y).symm ▸ hy⟩
  have fx : ∀ x, x ∈ ThetaLevelHypotheses (analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy) l ↔ x ∈ ThetaLevelHypotheses D l := fun x => and_congr_left' (Set.ext_iff.1 e x)
  obtain ⟨-, -, -, AdjointGeneratingTriple, j, -, deriv_eq_sub_base_value, tensor_valuation_bound, -⟩ := tr _ D 1 real_imag_entry_realizations
  simp only [one_mulVec] at AdjointGeneratingTriple tensor_valuation_bound
  have galois_valuation_estimate : ∀ x ∈ (analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy).X, isi_100 (analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy) k (fun x => f x * (j x)⁻¹ ^ k) x = isi_100 D k f x := fun x m => by
    have z : ‖j x‖ ≠ 0 := fun z => ((norm_le_of_mul_right_le _ x m).2.2.1 x m).2.1 ((norm_le_of_mul_right_le _ x m).2.1.trans (by rw [← (tensor_valuation_bound x m).1, z]; simp))
    rw [isi_100, isi_100, ← (tensor_valuation_bound x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, norm_inv, mul_assoc, ← mul_assoc (_ ^ k), ← mul_pow, inv_mul_cancel₀ z, one_pow, one_mul]
  obtain ⟨x', u, v, l⟩ := period_estimate_of_positive_trace tr norm_le_of_mul_right_le gp scaled_observable_preserves_invariant_tensors exists_maximal_ideal_of_valuation (analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy) D (Z := Z) ⟨⟨hI.1.1, fun x m => e.ge (hI.1.2 x (e.le m))⟩, hI.2.1, hI.2.2.1,
    e.ge hy⟩ hP ir not_countable_image_ball mem_theta_addition_law_iff hm exi_119 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero definable_exists_of_reindexing h_loc_14320 real_imag_entry_realizations (fun ω o => A.mem_span_of_matrix_system fun x => by
      rw [(Matrix.mul_one ω).symm.trans (o.trans (Matrix.one_mul P)), hP.2.2 x]) com_109 (is_adjoint_weight_basis.Std.differentiable_germ_mul_pow ((AdjointGeneratingTriple f).1 hf) deriv_eq_sub_base_value.1 k)
    (fun x m => (galois_valuation_estimate x m.1).trans_le (b x ((fx x).1 m))) ((fx x).2 homogeneous_relation_matrix) ((one_mulVec x).symm ▸ exists_rational_intertwiner_of_weight_vanishing)
  exact ⟨x', (fx _).1 u, one_mulVec x' ▸ v, by rwa [galois_valuation_estimate _ u.1, galois_valuation_estimate _ (e.ge homogeneous_relation_matrix.1)] at l⟩

end finite_scale_index.polynomial_differentiation_condition_1.E
