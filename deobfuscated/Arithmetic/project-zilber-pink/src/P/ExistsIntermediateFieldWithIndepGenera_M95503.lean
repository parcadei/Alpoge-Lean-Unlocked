import P.ConvexCoordinateChart_M24587
import P.DefinableCoordinateBounds_M91345
import P.EstimateLeOfIndexLe_M72932
import P.ExistsExponentialCountingParameters_M22555
import P.ThetaLevelHypotheses_M28264

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q.ArithmeticProjectorData
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.matrix_index_condition ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial ArithmeticAlgebra.DirectSumDecomposition
open is_admissible_matrix (co is_semisimple_ad_of_commuting is_admissible_complex_matrix)
open PolynomialMatrix_4 (E Le ContainsSpecialLinear_1 con_101 exists_alg_hom_of_relations)
open PolynomialMethods.B (residue_subgroup)
open finite_scale_index.analytic_on_complex_ball (sum_100 local_parameter)

def polynomial_matrix_descent_condition : Prop := DifferentialWeierstrassCoordinates fun n D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ, 1 ≤ δ → ∀ μ₁ ∈ prime_quotient_substitution_relations D μ₀, ∃ k ≤ E 2 (δ + b),
  ∃ (χ : κ → complex_coordinate_condition n ℚ) (f : κ → ArithmeticMatrix.DifferentialGeneratingSystem D μ₀ → ℂ), (∀ i, ArithmeticAlgebra.HeightAxioms (E 2 (δ + b)) (χ i) ∧ IsForm_1 D μ₀ Γ k (χ i) (f i)) ∧
    ∀ μ Y, IntegralDifferentialBasis D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * Θ (e.σ μ) i

theorem polynomial_criterion_of_matrix_descent (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (galois_valuation_estimate : matrix_descent_1) : polynomial_matrix_descent_condition := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 map_polynomial_family_comp ab₁ ab₂ analytic_bound_of_sum sr fs sc lw δ power_image_mem_subgroup μ₁ m₁
  obtain ⟨q, s, galois_valuation_estimate⟩ := galois_valuation_estimate n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨a0, h_ne_zero_369, eventually_eq_of_equal_invariants, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.integral_of_derivation_valuation_bounds.1, sc.integral_of_derivation_valuation_bounds.2.1, galois_valuation_estimate.le.1⟩
  obtain ⟨U, general_linear_norm_condition, threshold_subspace_1, hU⟩ := fs.filtered_independent_frame _ (field_range_le_of_ratios_generate e m₁).1
  obtain ⟨k', analytic_growth_bound_of_local_estimates, h, hh, h0, hH⟩ := sc.filtered_independent_frame _ (field_range_le_of_ratios_generate e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (field_range_le_of_ratios_generate e m₁).1).1)
  obtain ⟨h_loc_21981, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (field_range_le_of_ratios_generate e m₁).2.1).1)
  have d0 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, 0 < lift_radius (e.σ μ).1 := fun μ m => (field_range_le_of_ratios_generate e m).1.2.2.det_pos
  have symmetric_shear_conjugation : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, 0 < sum_100 B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow eventually_eq_of_equal_invariants.ne' (right_ne_zero_of_mul (z₂ _ (field_range_le_of_ratios_generate e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + 1 ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ eventually_eq_of_equal_invariants).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + 1 ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ h_ne_zero_369)))
  let T := IsTerm D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (exists_common_coordinate_indexing e (is_admissible_matrix.exi_110 c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, residue_subgroup l b (is_admissible_matrix.exi_110 c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [is_admissible_matrix.exi_110], by simp [is_admissible_matrix.exi_110]⟩, .exists_exponential_counting_parameters⟩, .computable_ite _ .tendsto_of_flat_valuation_transfer]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .measure_singleton_eq_zero ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(root_action_weight_condition weighted_projectors_mul_inverse h₀ e a x M c).ho, (root_action_weight_condition weighted_projectors_mul_inverse h₀ e a x M c).reindex_sigma_of_admissible⟩, tangent_size_one_of_height_axioms fun i => residue_subgroup.con_101 (k := 0) (j := 50) map_polynomial_family_comp ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [exists_common_coordinate_indexing, div_eq_mul_inv]
    exact .mul (.exi_106 (.pol_100 map_polynomial_family_comp cr fun p => .mul (v p) (.pol_100 map_polynomial_family_comp cr fun p' => .mul (.measure_singleton_eq_zero (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, PolynomialMethods.B.exists_bounded_fraction_1.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .exists_exponential_counting_parameters⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨holomorphic_law_weight_zero a x weighted_projectors_mul_inverse h₀ e (sc.integral_of_derivation_valuation_bounds.2.2.2 c), tan_101 _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : exists_common_coordinate_indexing e (is_admissible_matrix.exi_110 none) = 0 := funext fun _ => by simp [exists_common_coordinate_indexing, show is_admissible_matrix.exi_110 (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (IsTerm.compare_compatible_matrix_images (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (IsTerm.pol_100 (tan_101 _ 0) h.support fun β m => by simpa using IsTerm.homogeneous_term_weight T₂ hh m)
  have p := fun c : _ × κ => ((T₁ c.1).mul (T₂ c.2)).mul (((T₁ c₀).pow i₁).mul ((T₂ h_loc_21981).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero, smul_zero] at p
  have blo_104 : B.D.DifferentiablePointGerm fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.integral_of_derivation_valuation_bounds.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose f f₁ f₂ using fun c => exists_homogeneous_of_bounded_polynomial a weighted_projectors_mul_inverse h₀ e galois_valuation_estimate lw (a₁ * (j * (δ + b))) (((p c).mul T₃).weierstrass_polynomial.mul (holomorphic_law_weight_zero a x weighted_projectors_mul_inverse h₀ e blo_104))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (field_range_le_of_ratios_generate e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (field_range_le_of_ratios_generate e m').2.1
      have y₁ : (e.σ μ).1 = SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ').1 := by rw [y, aeval_preserves_congruence]
      have y₂ : (e.σ μ).2 = arithmeticAction_1 δ' (e.σ μ').2 := by rw [y, aeval_preserves_congruence]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show 1 + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show 1 + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c).norm_sq_mul_pow_le_sum_of_squares
      obtain ⟨C₁, b₁⟩ := hU (1 + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (1 + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (auxiliary_power_product_bound (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (symmetric_shear_conjugation μ m).le h_ne_zero_369.ne' (by ring) (hC μ) (b₁ _ (field_range_le_of_ratios_generate e m).1 y) (b₂ _ (field_range_le_of_ratios_generate e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (symmetric_shear_conjugation μ m) q)
  have norm_sq_mul_pow_le_sum_of_squares := map_polynomial_family_comp.mono (le_add_self : b ≤ δ + b)
  have is_term_eval_section : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .measure_singleton_eq_zero (exists_alg_hom_of_relations 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (is_term_eval_section ab₁) (.mul (is_term_eval_section analytic_bound_of_sum) (.measure_singleton_eq_zero (exists_alg_hom_of_relations 1 le_rfl)))
  have tez_100 : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .measure_singleton_eq_zero (PolynomialMatrix_4.bound_mono_right 1 le_add_self)
  refine ⟨_, con_101 norm_sq_mul_pow_le_sum_of_squares (.mul (.hei_100 galois_valuation_estimate.le.2 (.add (is_term_eval_section sr.2.1) .exists_exponential_counting_parameters)) m1.mono), _, f,
    fun c => ⟨fun i => ?_, by simpa only [add_zero] using f₁ c⟩, fun μ Y c => ⟨co M (e.σ μ).1 c₀ ^ i₁ * t (e.σ μ).2 h_loc_21981 ^ i₂ *
      ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)) /
        sum_mul_map_sub_sum s (of Y) ^ (a₁ * (j * (δ + b))), ?_, fun i => (f₂ i μ Y c).trans (by rw [exists_generators_with_coordinate_ratios]; ring)⟩⟩
  · obtain ⟨z, y, w⟩ := (p c).ht i
    exact PolynomialMethods.B.exists_bounded_fraction_1.2 ⟨z, _, y.trans (con_101 norm_sq_mul_pow_le_sum_of_squares (.mul (.hei_100 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .exists_exponential_counting_parameters m1.mono)) (.mul tez_100 tez_100.norm_group_error_le))),
      Nat.factorial_pos _, con_101 norm_sq_mul_pow_le_sum_of_squares tez_100.norm_group_error_le, w⟩
  · rintro rfl
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀')) (mul_ne_zero threshold_subspace_1 h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (field_range_le_of_ratios_generate e m₁).2.1).2)))))
      (pow_ne_zero _ (galois_valuation_estimate.ne _ Y c))

theorem exists_intermediate_field_with_indep_generators (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (galois_valuation_estimate : matrix_descent_1) (commuting_span_involution_bound : analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition) (fst : analytic_locus_condition) (sr : base_point_free_affine_embedding_principle) (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance) (G : PolynomialMethods.GradedFractionGenerators F)
    (nm : PolynomialMethods.ExplicitInequalities_1 F S) : theta_valuation_condition (PolynomialMethods.mem_succ_of_bounded_iteration F) S := by
  intro n D μ₀ p g r B 𝔲 e R M Γ matrix_transform_bound_mono_1 lv mem_theta_addition_law_iff gp μ₁ m₁
  have h_loc_15100 : 65536 ≤ R := matrix_transform_bound_mono_1.2.2.1.1.1
  have ad_cube_apply_eq_ad_apply := AlgebraicPolynomials.prime_power_modulus_comparison lv
  obtain ⟨-, ⟨k, kl, bs⟩, -⟩ := nm.nm B.D M R matrix_transform_bound_mono_1.2.2.1.1 ⟨lv.1, ad_cube_apply_eq_ad_apply, mem_theta_addition_law_iff⟩
  have r1 := (lt_growth_function G R).le
  have r2 := PolynomialMatrix_4.le_expansion 1 (F R)
  obtain ⟨a₁, al, fs⟩ := fst g M r (F R) lv ⟨(PolynomialMatrix_4.bound_mono_right 95 mem_theta_addition_law_iff).trans (special_linear_of_iterate G (m := 0) h_loc_15100 le_rfl), matrix_transform_bound_mono_1.2.1.trans r1⟩
  have add_le_mul_add_div : E 3 R ≤ E 1 (F R) := (special_linear_of_iterate G (m := 0) h_loc_15100 le_rfl).trans r2
  have power_growth_estimate_of_le_pow : E 1 (F R) ≤ F^[2] R := special_linear_of_iterate G (m := 1) (h_loc_15100.trans r1) le_rfl
  generalize E 1 (F R) = b at r2 al fs add_le_mul_add_div power_growth_estimate_of_le_pow
  have map_polynomial_family_comp : 65536 ≤ b := h_loc_15100.trans (r1.trans r2)
  have l : E 2 (1 + b) ≤ PolynomialMethods.mem_succ_of_bounded_iteration F R := (special_linear_of_iterate G (m := 3) (le_add_left map_polynomial_family_comp) ((show 1 + b ≤ F b by have := lt_growth_function G b; omega).trans
    (map_le_succ_iterate G power_growth_estimate_of_le_pow))).trans (iterate_le_iterate_of_le_1 G (by norm_num) R)
  obtain ⟨j, symmetric_lift_of_box, χ, f, u, v⟩ := polynomial_criterion_of_matrix_descent a x weighted_projectors_mul_inverse galois_valuation_estimate n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ map_polynomial_family_comp al (by omega) (kl.trans r2)
    ((sr n D μ₀ p g r B 𝔲 e R matrix_transform_bound_mono_1).mono add_le_mul_add_div) fs (PolynomialSpecialization_21.valuation_bound_of_derivation_stability (b := b) x commuting_span_involution_bound lv.1 ad_cube_apply_eq_ad_apply (by omega) bs) (fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩)
    1 le_rfl μ₁ m₁
  exact ⟨j, symmetric_lift_of_box.trans l, χ, f, fun i => ⟨fun c => ⟨((u i).1 c).1.trans l, ((u i).1 c).2.trans l⟩, (u i).2⟩, v⟩
end ArithmeticAlgebra.Q.ArithmeticProjectorData
