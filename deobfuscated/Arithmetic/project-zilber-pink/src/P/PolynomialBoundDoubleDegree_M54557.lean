import P.CoreData_M05127
import P.ExistsExponentialCountingParameters_M37834
import P.HomogeneousSystemOfIntegralExtension_M79768

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Asymptotics finite_scale_index.Z.Ari_100
open multivariate_polynomial_analytic_hypothesis (valuation_neighborhood_condition polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le sum_sq_norm_inner_matrix_mul_vec_eq)
open W (Le bounded_complex_family aeval_eq_zero_iff_of_prime_relation)
open E (Equ_100)
open finite_scale_index.fib_100 (conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_refl conjugate_period_lattice_mul reverse_mul_congruent_one)
theorem polynomial_bound_double_degree (S : DerivationEmbeddingInvariance) (pf : indexed_substitution_condition) (submodule_estimate_of_analytic_bounds : uniform_projective_property) (continuous_projection_det : conjugate_theta_scaling_condition) (coordinate_dependence : polynomial_specialization_condition_7) (cls : polynomial_method_condition) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) {D : IsHypersurfacePresentation} {c : ℕ} (hc : PolynomialMethods.number_field_polynomial_bound.C.core_data_3 S D c) :
    PolynomialMethods.number_field_polynomial_bound.C.translation_index S D (2 * D.n ^ 2 + 2 * c + 4) := by
  replace hc := fun y a => hc y a
  refine fun X B N k x y p v E n w m ψ lv reindex_sigma_of_admissible h_loc_19286 ho hX constantZero_1 st h o exi_138 => by_contra fun ne => ?_
  generalize S.C D = C at hc reindex_sigma_of_admissible h_loc_19286 ho st h o
  obtain ⟨is_compatible_lie_extension, integral_block_form, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (def_100 C).full
  have aeval_mem_span_of_quotient_span : ∀ i, D.OrthogonalTripotentDecomposition N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(def_100 C).integral_of_derivation_valuation_bounds i, fun γ g => (weight_submonoid.P.coordinate_decomposition wt i).2 γ (fib_100.generated_le_of_subset integral_block_form g)⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, exists_alg_equiv_of_fixed_values⟩ := continuous_projection_det D C N k₀ is_compatible_lie_extension integral_block_form wt
  obtain ⟨e, f, e0, exists_valuation_comparison_family, hf⟩ := coordinate_dependence D _ (C.θ 3) N k₀ w n B ψ aeval_mem_span_of_quotient_span h r tendsto_inv_pow_at_top_zero
  obtain ⟨cl, s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := cls D p E N v.hp.1 cp
  have nz := (def_100 C).model.ne
  have mem_span_variables_of_constant_coeff_zero : ∀ g ∈ SubspaceDivisorData D p E N, aeval_eq_zero_iff_of_prime_relation g y ∈ D.X := fun g q => q.1.2 y h_loc_19286.1
  have ac : ∀ (γ : matrix_transformation_group D.n) g, aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le γ.1 * g) y = arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation g y) := fun γ g => (paired_matrix_action_mul (inv_height_bound_iff_mul_mem γ) g y).trans (eval_mul_arithmetic_action γ _)
  obtain ⟨-, j, -, decode_assignment, -⟩ := st 0 0 0 ⟨(analytic_on_complex_ball.P.intertwining_condition D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have inverse_matrix_relations : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le decode_assignment)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have first_variable_not_mem_ideal := ho.1
  have := pf p v k _ _ s (fun g => f (aeval_eq_zero_iff_of_prime_relation g y)) (fun g => C.θ 3 (aeval_eq_zero_iff_of_prime_relation g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) h_loc_19286.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (mem_span_variables_of_constant_coeff_zero g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (exists_exponential_counting_parameters (ρ := r * e) (by positivity) inverse_matrix_relations n.cast_nonneg w.cast_nonneg constantZero_1 d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ inverse_matrix_relations.le (by linarith) _))) ?_).not_gt exi_138
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (mem_span_variables_of_constant_coeff_zero g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (fib_100.generated_le_of_subset integral_block_form a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y h_loc_19286.1 X g _ first_variable_not_mem_ideal ⟨nz y h_loc_19286.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.IntegralLinearIndependence.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := sum_abs_log_finite_places_le C h_loc_19286 hσ
  obtain ⟨u₀, h_arg_12807⟩ := sum_abs_log_finite_places_le C reindex_sigma_of_admissible hσ
  have unit_equation_ratio_height_le := hσ _ h_loc_19286.2.2.1
  obtain ⟨f', h_loc_15331, hf'⟩ := exists_alg_equiv_of_fixed_values σ y y u _ _ f unit_equation_ratio_height_le mu exists_valuation_comparison_family fun x q => (hf x q).1
  generalize r * (e * n * w) = K at exists_valuation_comparison_family h_loc_15331 hf hf' ⊢
  obtain ⟨x', bifiltration_and_deriv_compatibility_of_over⟩ := exists_theta_mem_mul_with_smul_identity C is_compatible_lie_extension integral_block_form mu x reindex_sigma_of_admissible.1
  obtain ⟨γ, g, rfl, cg⟩ := exists_level_compatible_map C is_compatible_lie_extension bifiltration_and_deriv_compatibility_of_over h_arg_12807
  obtain ⟨v', h_mem_2556, commuting_span_involution_bound⟩ := bifiltration_and_deriv_compatibility_of_over
  obtain ⟨α, j, a1, a2, a3, le_one_sub_inv_mul, l⟩ := st K _ f' ⟨h_loc_15331.1, fun x q => by
      obtain ⟨x₁, bifiltration_and_deriv_compatibility_of_over⟩ := exists_theta_mem_mul_with_smul_identity C is_compatible_lie_extension integral_block_form mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ bifiltration_and_deriv_compatibility_of_over
      exact abs_entry_le_row_bound v ((congrArg₂ (Le _ K) t2 t1).mpr (le_smul (bound_preserved_by_automorphism (hf _ (C.wf _ _ _ _ bifiltration_and_deriv_compatibility_of_over.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [h_loc_15331.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.Moc_103.quadratic_matrix_transformation aeval_mem_span_of_quotient_span a q))]; rfl⟩
    (submodule_estimate_of_analytic_bounds D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      is_compatible_lie_extension integral_block_form unit_equation_ratio_height_le h_mem_2556 (fun i => by cases i; exacts [⟨exists_valuation_comparison_family, h_loc_15331⟩, ⟨orthogonal_decomposition_pow (aeval_mem_span_of_quotient_span _) K, orthogonal_decomposition_pow (aeval_mem_span_of_quotient_span _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, conjugate_period_lattice_trans b commuting_span_involution_bound⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (rescaled_vector_mem g reindex_sigma_of_admissible.1)).2.2 m fun δ a => by
        rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply]
        refine o _ (mul_mem (fib_100.generated_le_of_subset integral_block_form a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, h_arg_12807⟩ (conjugate_period_lattice_trans (conjugate_period_lattice_mul conjugate_period_lattice_refl ?_) cg)
        simpa using conjugate_period_lattice_mul (exists_entry_sub_one_eq_mul a) (conjugate_period_lattice_refl (A := γ.1))))
  obtain ⟨g', q, bifiltration_and_deriv_compatibility_of_over⟩ := eventually_analytic_orbit_relation D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, le_one_sub_inv_mul⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := mul_vec_eq_zero_of_det_ne_zero g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ bifiltration_and_deriv_compatibility_of_over
  have n1 := nz _ (mem_span_variables_of_constant_coeff_zero _ q)
  rw [ac, Z.Moc_103.quadratic_matrix_transformation aeval_mem_span_of_quotient_span a (mem_span_variables_of_constant_coeff_zero _ (s2 q₀))] at t1 n1
  rw [ac, exists_valuation_comparison_family.2 δ a _ (mem_span_variables_of_constant_coeff_zero _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm
end finite_scale_index.idempotent_component_hom.Q
namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex finite_scale_index.Z.Ari_100
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 valuation_neighborhood_condition SiegelGeneratorStep pairing_condition_of_abs_det_le)
open W (aeval_eq_zero_iff_of_prime_relation bounded_complex_family)
open indexed_polynomial_row (ThetaOrbitSeparation uniform_number_field_property_2 CentralFixedElement)
theorem differential_bound_of_special_linear {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (S : DerivationEmbeddingInvariance) (polynomial_evaluation_condition_holds_8 : IntegralFieldExtensions_4.subspace_divisor_intertwining_condition) (h_arg_13458 : IntegralFieldExtensions_4.valuation_neighborhood_iff_arithmetic_action) (pl : annihilator_analytic_continuation) (cls : polynomial_method_condition) (scaled_product_le : polynomial_differentiation_condition_1.differential_valuation_condition_3) {D₀ : IsHypersurfacePresentation} (cr : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D₀)
    {n c₁ c₂ c₃ : ℕ} (_ : D₀.n ≤ valuation_filtration_piece) (_ : c₁ ≤ valuation_filtration_piece) (_ : c₂ ≤ valuation_filtration_piece) (_ : c₃ ≤ valuation_filtration_piece) (theta_valuation_criterion : PolynomialMethods.number_field_polynomial_bound.C.core_data_2 S D₀ n c₁) (aux : PolynomialMethods.number_field_polynomial_bound.C.auxiliary_data S n c₂)
    (lp : PolynomialMethods.number_field_polynomial_bound.C.translation_index S D₀ c₃) : ∃ c ≤ PolynomialMethods.A 30 valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.C.core_data_witness_predicate S D₀ n c := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_arg_3438, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, _, he⟩ : ∃ e ≤ PolynomialMethods.A 20 valuation_filtration_piece, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + weighted_polynomial_value U (semiring_polynomial c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (PolynomialMethods.NumberFieldPolynomials_5.exists_power_dominating_polynomial ((4 * .X ^ 2 + .X + weighted_polynomial_value .X (semiring_polynomial c₂ .X + 1)) ^ c₂)).imp fun e h => ⟨h.1.trans (by
      simp only [weighted_polynomial_value, semiring_polynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (by with_reducible assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.up (by with_reducible assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination), fun U q => le_of_eq_of_le ?_ (h.2 U q)⟩
    simp only [weighted_polynomial_value, semiring_polynomial, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  have bounded_aeval_int : 2 * D₀.n ^ 2 ≤ PolynomialMethods.A 2 valuation_filtration_piece := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  generalize 2 * D₀.n ^ 2 = a at cls bounded_aeval_int
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 iterated_ratio_analytic_criterion base_bound_of_witness filtered_coefficient_height_estimate h_loc_6442 _ cp hX st st' norm_bound_operator_action eventually_mem_span_over_subring
  obtain ⟨h_loc_14320, exi_145, lv, log_product_ratio_le_matrix_bound, exists_uniform_length_of_degree_growth, legendre_parameter, ι, Y₀, h_arg_3978, prime_exponent, hA⟩ := id s0
  have transport_pow_eq_half_pow : ∀ q, M.Coprime q → Ari_100 q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have forall_image_iff := transport_pow_eq_half_pow p (Nat.coprime_mul_iff_right.1 cp).1
  have h_loc_6489 := transport_pow_eq_half_pow p' (Nat.coprime_mul_iff_right.1 cp).2
  have inverse_matrix_relations := generator_step_exponent_pos st
  obtain ⟨uni_109, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨word_pairs, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 forall_image_iff.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 h_loc_6489.2.2
  have fin : ∀ Q : complex_coordinate_condition D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (aeval_eq_zero_iff_of_prime_relation (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ uniform_number_field_property_2 D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ homogeneous_system_of_integral_extension A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (eventually_mem_span_over_subring (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [exists_uniform_valuation_constant_1 (m₁ (a α i)) (m₂ (a' α i)), exists_uniform_valuation_constant_1 (one_add_sqrt_le_two inverse_matrix_relations) (one_add_sqrt_le_two inverse_matrix_relations)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, mem_homogeneous_system_iff.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! exi_138
  have eva_110 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (uniform_polynomial_relations log_product_ratio_le_matrix_bound (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans log_product_ratio_le_matrix_bound)) l')
  rw [pow_mul, pow_mul] at exi_138
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at exi_138 eva_110
  push_cast at eva_110
  have torsion_x_mem_valuation_subring : 0 ≤ a * X := by positivity
  have rat_func_unit : X ≤ U := (pow_one X).symm.trans_le (eva_110 X 1 (by linarith) (by linarith) (by omega))
  have matrix_inv_and_det_derivative_formulas := log_product_ratio_le_matrix_bound.trans rat_func_unit
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, bounded_complexity_polynomial_locus, ch, w₁, w₂, lw, pb⟩ := theta_valuation_criterion D ι Y₀ h_loc_14320 exi_145 h_arg_3978
  have number_field_pair_height : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (eva_110 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have differential_height_of_truncation := number_field_pair_height w (le_self_add.trans em.pos.2.2.2.2)
  have derivation_submodule := number_field_pair_height r (le_add_self.trans em.pos.2.2.2.2)
  have h_loc_10804 := number_field_pair_height w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ SubspaceDivisorData D₀ p E (M ^ 3), Int_100 ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨evr_100, blm_100⟩ := bounded_embedding_mul_1 (hA α i).1 lv.1 (hA α i).2.1 (ordered_iso_of_subspace_divisor q) dg
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, -, f, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem⟩ := pb _ _ evr_100 blm_100 (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, projection_eq_of_bracket_eq_zero, by linarith, f, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, fun i => bounded_arithmetic_theta_mono_congr_1 (mul_vec_mem i) (eva_110 _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have elimination_ideal : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ SubspaceDivisorData D₀ p E (M ^ 3) → ↑t ⊆ SubspaceDivisorData D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(homogeneous_system_of_integral_extension A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := mem_homogeneous_system_iff.1 m
    rw [rational_action_mul]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have def_101 : ↑({1} : Finset (transform_compatible D₀.n ℚ)) ⊆ SubspaceDivisorData D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ one_add_sqrt_le_two inverse_matrix_relations
  obtain ⟨Ξ, h_subset_121, i0, ist_101, ite_101, h_loc_16337⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (aeval_eq_zero_iff_of_prime_relation · x) ⊆ Ξ ∧ homogeneous_system_of_integral_extension A {1} s₁ y ⊆ Ξ ∧ homogeneous_system_of_integral_extension A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (aeval_eq_zero_iff_of_prime_relation · x) ∪ homogeneous_system_of_integral_extension A {1} s₁ y ∪ homogeneous_system_of_integral_extension A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x base_bound_of_witness.1.1) fun m => elimination_ideal def_101 m₁ filtered_coefficient_height_estimate.1.1 m) fun m => elimination_ideal m₁ m₂ h_loc_6442.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, log_one_add_le_of_exp_bounds log_product_ratio_le_matrix_bound legendre_parameter uni_109 n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (card_homogeneous_system_le _ _ _ _))) (card_homogeneous_system_le _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, matrix_reduction_of_auxiliary_bounds, wr⟩ := ch Ξ h_subset_121
  have analytic_at_of_local_condition : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at h_loc_16337
  replace matrix_reduction_of_auxiliary_bounds := analytic_local_section_mono matrix_reduction_of_auxiliary_bounds (eva_110 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := bounded_family_of_local_bound matrix_reduction_of_auxiliary_bounds
  have hp : ∀ b ∈ A.image (aeval_eq_zero_iff_of_prime_relation · x), bounded_complex_family (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (one_add_sqrt_le_two inverse_matrix_relations))).1 x base_bound_of_witness.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact coordinate_bound_mono_1 (hs _ (h_subset_121 (i0 m)) _ (this (tagged_coordinates_ne_zero em (h_subset_121 (i0 m))) (bounded_family_of_arithmetic_point base_bound_of_witness.1.1 base_bound_of_witness.2.1)))
      (by nlinarith [mul_le_mul h_loc_10804 rat_func_unit (by linarith) (by linarith)])
  obtain ⟨K, K0, F, arithmetic_parameter_bound_3, zero_dependent_over_transport, nonproportional_of_distinct_unit_residues, aev_100, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h exi_145 ⟨⟨r, _, z, (number_field_pair_height _ le_rfl).trans UY, em, bounded_complexity_polynomial_locus,
    analytic_local_section_mono matrix_reduction_of_auxiliary_bounds UY⟩, wr, lv, by linarith, by linarith, h_subset_121, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (homogeneous_system_of_integral_extension A s₁ s₂ x') d Z R (weighted_polynomial_value w (⌊semiring_polynomial c₂ U⌋₊ + 1)) 0 hp
    (norm_bound_operator_action.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ semiring_polynomial c₂ U by rw [semiring_polynomial]; positivity)
        have := ZX.trans rat_func_unit
        have : 0 ≤ semiring_polynomial c₂ U := by rw [semiring_polynomial]; positivity
        simp only [weighted_polynomial_value]
        push_cast
        gcongr) (he U matrix_inv_and_det_derivative_formulas)) d.cast_nonneg) exi_138)
  have matrix_lattice_of_coprime_level : ∀ α ∈ A, ∀ δ ∈ D₀.norm_kronecker_eq_mul (M ^ 3), ∃ γ ∈ Γ, ∀ (g : transform_compatible D₀.n ℚ) u, aeval_eq_zero_iff_of_prime_relation (α * (pairing_condition_of_abs_det_le δ.1 * g)) u = arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation (α * g) u) :=
    fun α i δ q => ((polynomial_evaluation_condition_holds_8 D₀ D n X Γ M A h_arg_3438 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, rational_action_mul, matrix_action_eq_arithmetic_action_1]⟩
  have uniform_polynomial_criterion_bind := (h_arg_13458 D).2.2 Γ lv.2.2.2 _ F arithmetic_parameter_bound_3
  have specializes_of_normalized_monomials : ∀ {q} (u : Pad_200 q) (t₀ t₁ : Finset (transform_compatible D₀.n ℚ)) u₀ u₁ (j : ℕ), Ari_100 q (M ^ 3) → CentralFixedElement S M 𝒢 k X u₀ → CentralFixedElement S M 𝒢 k X u₁ →
      SiegelGeneratorStep (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ SubspaceDivisorData D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.norm_kronecker_eq_mul 3,
        ∃ δ ∈ D₀.norm_kronecker_eq_mul (M ^ 3), ∃ g' ∈ t₀, pairing_condition_of_abs_det_le γ.1 * g * pairing_condition_of_abs_det_le γ⁻¹.1 = pairing_condition_of_abs_det_le δ.1 * g') →
      (∀ g ∈ SubspaceDivisorData D₀ q E (M ^ 3), ∃ δ ∈ D₀.norm_kronecker_eq_mul (M ^ 3), ∃ g' ∈ t₁, g = pairing_condition_of_abs_det_le δ.1 * g') → homogeneous_system_of_integral_extension A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, valuation_neighborhood_condition D F (aeval_eq_zero_iff_of_prime_relation (α * g) u₀) ((K + j) * (⌊semiring_polynomial c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, valuation_neighborhood_condition D F (aeval_eq_zero_iff_of_prime_relation (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 exists_alg_equiv_of_fixed_values exists_finite_level_representatives sub o α i
    by_contra! no
    obtain ⟨k', G, transcendence_basis_specialization_step, evaluate_relation_family, bounded_relation_complexity_comp, h_le_391, h_mem_741⟩ := aev_100 j (homogeneous_system_of_integral_extension {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := mem_homogeneous_system_iff.1 m
      sub (mem_homogeneous_system_iff.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := mem_homogeneous_system_iff.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G evaluate_relation_family.1.1
      ((scaled_product_le _ _ _ _ _ _ _ _ _ _ z one_pos bounded_relation_complexity_comp).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊semiring_polynomial c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.IntegralLinearIndependence.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, exists_uniform_adjoint_residual_bound⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := iterated_ratio_analytic_criterion γ c (mem_submonoid_of_conjugate_period_lattice lq.1 𝒢 (exists_uniform_adjoint_residual_bound _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := exists_alg_equiv_of_fixed_values g m γ c
        obtain ⟨γ₁, c2, e1⟩ := matrix_lattice_of_coprime_level α i δ c1
        have mem_span_variables_of_constant_coeff_zero := (pb α i g' (m0 m')).1.2 _ (rescaled_vector_mem c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (rescaled_vector_mem c p0.1.1)).2 _ (h_mem_741 _ mem_span_variables_of_constant_coeff_zero _ ((uniform_polynomial_criterion_bind γ₁ c2 _ mem_span_variables_of_constant_coeff_zero _).1 ?_))
        have := (uniform_polynomial_criterion_bind γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change valuation_neighborhood_condition D F (arithmeticAction_1 γ₁ (aeval_eq_zero_iff_of_prime_relation (α * g') _)) _
        change valuation_neighborhood_condition D F (arithmeticAction_1 γ' (aeval_eq_zero_iff_of_prime_relation (β * g) _)) _ at this
        rwa [← e1, ← e', ← matrix_action_eq_arithmetic_action_1, ← rational_action_mul, Matrix.mul_assoc, Matrix.mul_assoc, inverse_factor_mul_eq_one, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, rational_action_mul, matrix_action_eq_arithmetic_action_1]) (by
        push_cast
        simp only [mul_one]
        exact dyadic_degree_bounds matrix_inv_and_det_derivative_formulas (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (eva_110 _ _ E.cast_nonneg (by linarith) (by omega)))) transcendence_basis_specialization_step
          (number_field_pair_height w₁ (le_self_add.trans lw)) h_loc_10804 (eva_110 _ _ (by positivity) (by linarith) (by omega)) derivation_submodule)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := exists_finite_level_representatives g c
    obtain ⟨δ', c2, g', m', e'⟩ := exists_alg_equiv_of_fixed_values g₀ m δ⁻¹ (fib_100.generated_le_of_subset lq.2.1 (inv_mem c1))
    obtain ⟨γ, curve_point_vanishing_of_fiber_hypotheses, e1⟩ := matrix_lattice_of_coprime_level α i _ (mul_mem c1 c2)
    have mm := mem_homogeneous_system_iff.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := aeval_eq_zero_iff_of_prime_relation (α * g' * g₁) u₁)⟩
    have e2 : aeval_eq_zero_iff_of_prime_relation (α * g₀) (aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le δ.1 * g₁) u₁) = arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation (α * g' * g₁) u₁) := by
      rw [rational_action_mul (α * g'), ← e1, coordinate_map_mul_vec, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (pairing_condition_of_abs_det_le δ.1),
        ← Matrix.mul_assoc (pairing_condition_of_abs_det_le δ.1), show pairing_condition_of_abs_det_le δ.1 * pairing_condition_of_abs_det_le δ⁻¹.1 = 1 from factor_mul_inv δ, Matrix.one_mul, rational_action_mul (pairing_condition_of_abs_det_le δ.1), ← rational_action_mul,
        Matrix.mul_assoc]
    have := evaluate_relation_family.2 γ⁻¹ (inv_mem curve_point_vanishing_of_fiber_hypotheses) _ (rescaled_vector_mem (lv.2.2.2 curve_point_vanishing_of_fiber_hypotheses) (h_subset_121 (sub (mem_homogeneous_system_iff.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [fib_100.inverse_action_action, ← e2, show G (aeval_eq_zero_iff_of_prime_relation (α * g₀) (aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact h_le_391 _ mm this
  obtain ⟨h_arg_3910, l, fr, q⟩ := fin (valuation_neighborhood_condition D F · (w * K)) (specializes_of_normalized_monomials v' s₁ s₂ y x' _ h_loc_6489 filtered_coefficient_height_estimate h_loc_6442 st' m₁ n₁
    (fun g m γ c => e₁ _ (word_pairs g (m₁ m) γ c).1) e₂ ite_101 fun α i => by
      obtain ⟨_, m, o⟩ := specializes_of_normalized_monomials v {1} s₁ x y ((K + w * K) * (⌊semiring_polynomial c₂ U⌋₊ + 1) + w * K) forall_image_iff base_bound_of_witness filtered_coefficient_height_estimate st def_101 (Nat.one_le_pow _ _ inverse_matrix_relations)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← coordinate_map_mul_vec, mul_inv_cancel, Matrix.mul_one]⟩) e₁ ist_101
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [weighted_polynomial_value]; ring)).mp (zero_dependent_over_transport _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := nonproportional_of_distinct_unit_residues h_arg_3910 (fun b m => ⟨1, one_mem _, b, (q b m).2, (analytic_on_complex_ball.P.one_matrix_action b).symm⟩) l fr
  exact o (q b m).1
end finite_scale_index.idempotent_component_hom.Q
