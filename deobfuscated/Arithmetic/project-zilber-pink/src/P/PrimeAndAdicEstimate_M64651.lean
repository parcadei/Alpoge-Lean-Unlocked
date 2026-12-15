import P.AnalyticAtOfLocalCondition_M64508
import P.BoundedGeneratedFamilyTransfer_M38170
import P.IsRelativeDerivation_M31988
import P.IsIntegralOfPrimeLocalTests_M67330
import P.CoeRestrictedAutomorphism_M13346
import P.ExistsUniformValuationBoundOfIsAlgebra_M81845
import P.ExistsAdjointKernelVector_M57045

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.E
open Pointwise
theorem exists_prime_polynomial_bounds {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {c : ℕ} (_ : c ≤ valuation_filtration_piece) : ∃ e ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family_2 c e := ⟨2 * c + 2 * ((c + 1).factorial * 2 ^ c) * c, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun P X hX h0 h => by
  classical
  obtain ⟨y', p, b⟩ := h _ (Nat.find_spec h0)
  refine ⟨_, Nat.find_spec h0, ?_⟩
  replace b := (Nat.cast_le.2 (Nat.find_min' h0 p)).trans b
  generalize Nat.find h0 = y at b
  have h_loc_19327 := Real.log_natCast_nonneg y
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := by linarith
  rcases le_total (Real.log y) X with l | l
  · refine b.trans ((pow_le_pow_left₀ (by linarith) (show _ ≤ X ^ 2 by nlinarith) c).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ exists_minor_with_bounded_coordinates_1 le_self_add
  have frame_residual : (0 : ℝ) < y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith))
  have e := Real.pow_div_factorial_le_exp _ h_loc_19327 (c + 1)
  rw [Real.exp_log frame_residual, div_le_iff₀ (by positivity)] at e
  have blm_100 : (y : ℝ) ≤ (2 * Real.log y) ^ c := b.trans (pow_le_pow_left₀ (by linarith) (by linarith) c)
  have k : Real.log y ≤ ((c + 1).factorial * 2 ^ c : ℕ) := le_of_mul_le_mul_left (a := Real.log y ^ c) (by
    rw [← pow_succ]
    refine e.trans ((mul_le_mul_of_nonneg_right blm_100 (by positivity)).trans_eq ?_)
    push_cast
    ring) (pow_pos (by linarith) c)
  generalize (c + 1).factorial * 2 ^ c = K at k ⊢
  have mul_106 : 2 * Real.log y ≤ X ^ (2 * K) :=
    calc _ ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by norm_num) hX _
  refine blm_100.trans ((pow_le_pow_left₀ (by linarith) mul_106 c).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ exists_minor_with_bounded_coordinates_1 le_add_self⟩
end finite_scale_index.E
namespace finite_scale_index.finitary_prime_condition.EventuallyRingHom
open NumberField Finset
open Module (finrank)
open E (Equ_100)
open indexed_polynomial_row.EventuallyRingHom (exists_complex_automorphism_between_embeddings)
theorem valuation_step_of_product_dimension_bound (d : ℕ) : ∃ c ≤ (d.factorial + d * d) * 2, PolynomialMethods.NumberFieldPolynomials_5.prime_index_set_2 d c := ⟨(d.factorial + d * d) * 2, le_rfl, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := der_100 m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => mul_106 (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := exists_complex_automorphism_between_embeddings (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (discriminant_le_factorial_bound (T := T d) (fun z _ => m (shifted_commutator_sandwich_eq_zero.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end finite_scale_index.finitary_prime_condition.EventuallyRingHom
namespace finite_scale_index.E.bivariate_degree_condition
open Polynomial
open W (BoundedAlgebraicInteger)
open multivariate_polynomial_analytic_hypothesis (Pad_200)
theorem prime_and_adic_estimate {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (_ : (S.C D).r 3 ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.analytic_number_field_condition_at S D c := ⟨(S.C D).r 3 + 4, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y k η ⟨hy, fd, _, _⟩ ⟨eta_pos, s, s0, hs⟩ => by
  choose N is_compatible_lie_extension b hN using fun i => tendsto_of_flat_valuation_transfer (hs i).1 (hs i).2 eta_pos
  have dyadic_quadratic_valuation_bound := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => is_compatible_lie_extension i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (is_compatible_lie_extension i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (dyadic_quadratic_valuation_bound.ne y hy)
  have power_growth_estimate_of_le_pow : multivariate_polynomial_analytic_hypothesis.sum_sq_norm_inner_matrix_mul_vec_eq (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, affine_combination_mem_target, hT⟩ := dyadic_quadratic_valuation_bound.exists_bounded_eliminant_of_invariant_family y hy
  refine ⟨hy, ⟨T, affine_combination_mem_target, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, power_growth_estimate_of_le_pow, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := abs_le_one_of_is_integral v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := symplectic_similitude_product_transport v u (d'.trans_le (min_le_right _ _))
  have exi_122 := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ exi_122 q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.nonarchimedean_sum_le_one_mul _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩
end finite_scale_index.E.bivariate_degree_condition
namespace finite_scale_index.E.bivariate_degree_condition
open Polynomial NumberField Module
open W (BoundedAlgebraicInteger)
theorem exists_filtered_prime_witness {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (az : PolynomialMethods.is_dependent_over_set valuation_filtration_piece ((S.C D).ζ 3)) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_1 S D c := by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, cl, m0, hm⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_integral_multiple_1 az
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  replace cl : c ≤ PolynomialMethods.A 2 valuation_filtration_piece := cl.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨c + 7, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y k η ⟨hy, fd, rational_box_approximation_of_definable_1, rk⟩ ⟨eta_pos, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, is_compatible_lie_extension, e, hw, -⟩ := isi_100 (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have wei_121 : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 is_compatible_lie_extension (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, BoundedAlgebraicInteger (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) rational_box_approximation_of_definable_1
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have combine_algebra_blocks : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ wei_121 ▸ div_mem (combine_algebra_blocks i) (combine_algebra_blocks i')⟩,
    ⟨p0, _, wei_121, fun i => ⟨combine_algebra_blocks i, hb i⟩⟩, (discriminant_le_factorial_bound (valuation_extension_estimate (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.IntegralLinearIndependence.mono hm (le_add_of_nonneg_left p0)
    · exact W.IntegralLinearIndependence.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have adjoint_translation_formula : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have le_one_sub_inv_mul : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two adjoint_translation_formula c)
    have iterate_two_pow_le_ack : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have iterate_ack_le_higher_ack : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two adjoint_translation_formula 3
    have iterate_ack_six_le_ack_eight : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at le_one_sub_inv_mul iterate_two_pow_le_ack
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end finite_scale_index.E.bivariate_degree_condition
namespace finite_scale_index.integral_polynomial_hypothesis
open NumberField Module
open E (Equ_100 analytic_matrix_condition_17)
open Cardinal
theorem exists_exponent_absorbing_constant (c₁ e : ℕ) : ∃ C ≤ 4 ^ (2 * c₁ + e + 3), 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have h_loc_5346 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_le_83 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, ht ▸ le_rfl, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC
theorem exists_special_linear_witness {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (h_loc_15655 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_index_family c) (h_arg_9902 : IntegralValuations_3.valuation_conditions_comap_iff) (hD : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_family_4 c) (hR : _root_.SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family_1 c := by
  classical
  obtain ⟨c₁, _, hc₁⟩ := h_loc_15655
  obtain ⟨c₂, _, hc₂⟩ := hD
  obtain ⟨C, h_loc_3918, submodule_geometry, hCA⟩ := exists_exponent_absorbing_constant c₁ ((c₂ + 2) * c₁)
  refine ⟨C, h_loc_3918.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, h_loc_21313⟩ := hO
  have analytic_bound_of_normalizer_reduction : NumberField k := ⟨⟩
  obtain ⟨L, pair_entry_mem_adjoin⟩ := exists_fixed_subfield k N
  have h_loc_21568 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((pair_entry_mem_adjoin y).1 hy).2 σ hσ
  have h_loc_23854 : L ≤ induced_coordinate_algebra k := fun y hy => ((pair_entry_mem_adjoin y).1 hy).1
  have h_finite_79 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_loc_23854).toLinearMap
      fun a b h => (IntermediateField.inclusion h_loc_23854).toRingHom.injective h
  have h_le_4045 : NumberField L := ⟨⟩
  have h_loc_4797 : N ≤ BoundedAnalyticChart L := fun σ hσ => (mem_fixingSubgroup_iff InvariantTensorStabilizer).2 fun y hy => h_loc_21568 σ hσ y hy
  have lie_103 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le h_loc_21313
    rw [chart_index_eq_finrank k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_loc_4797
    rw [chart_index_eq_finrank L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero lie_103) this
  have h_loc_21741 : ∀ (σ : InvariantTensorStabilizer) (x : ℂ), x ∈ induced_coordinate_algebra k → σ x ∈ induced_coordinate_algebra k := fun σ x hx =>
    (coe_restricted_automorphism k σ ⟨x, hx⟩) ▸ (stabilizer_action_hom k σ ⟨x, hx⟩).2
  have h_mem_1985 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_loc_19113, hfix⟩ := (pair_entry_mem_adjoin x).1 hx
    refine (pair_entry_mem_adjoin _).2 ⟨h_loc_21741 _ _ h_loc_19113, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let mem_range_iff_exists_quotient : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, h_mem_1985 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : InvariantTensorStabilizer))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : InvariantTensorStabilizer) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : InvariantTensorStabilizer))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : InvariantTensorStabilizer) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := mem_range_iff_exists_quotient.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_ne_zero_819 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let CyclotomicBaseField := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_loc_14623 : NumberField CyclotomicBaseField := ⟨⟩
  have h_loc_22745 : IsGalois CyclotomicBaseField L := is_galois_fixed_field _
  let σ : L ≃ₐ[CyclotomicBaseField] L := aut_over_cyclic_fixed_field σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_arg_6813, h_arg_1581⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have h_iff_3 : ∀ b, b ∈ h_arg_6813 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_arg_1581, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_arg_6813, b := ⟨_, rfl⟩
  have has_matrix_derivative_at_ratio : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_arg_6813, b := Finset.prod_pos fun b hb => ((h_iff_3 b).1 hb).2.1
  have h_ne_zero_529 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr has_matrix_derivative_at_ratio) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_loc_15541, noe_100⟩ := hc₁ CyclotomicBaseField L σ r' h_ne_zero_529
  have h_loc_20017 : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_arg_6813, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_loc_20017)
  obtain ⟨v, h_loc_5678, wed_100, -, -⟩ := h_arg_9902 CyclotomicBaseField L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_loc_15541
  have hρ : τ⁻¹ * v.σ ∈ N := mem_subgroup_of_fixes_invariants k N h_loc_21313 _ fun x h_loc_19113 hfix => by
    have hxL : x ∈ L := (pair_entry_mem_adjoin x).2 ⟨h_loc_19113, hfix⟩
    have e' : v.σ x = τ x := (wed_100 ⟨x, hxL⟩).trans (h_ne_zero_819 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_loc_2301 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨h_mem_964, h_loc_20164, -⟩ := hℓ
    refine ⟨h_mem_964, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, eva_108⟩ := hR L ℓ h_mem_964 (Int.natCast_dvd.2 h_loc_20164)
    exact eva_108 (h_loc_21568 σ' (hU ℓ O σ' h_mem_964 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have hne_102 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_loc_2301 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (hne_102 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 hne_102)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have h_le_5905 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_lt_733 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h_le_6861 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_le_5632 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h_le_7367 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_diff_61 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans h_le_6861) hS0 (by positivity)
  have h_le_6173 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_loc_13968 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_arg_6813, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_arg_6813, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have power_growth_estimate_of_le_pow : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have polynomial_bound_by_sixth_power : ∀ b ∈ h_arg_6813, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((h_iff_3 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 power_growth_estimate_of_le_pow) (Finset.prod_ne_zero_iff.2 polynomial_bound_by_sixth_power), Real.log_mul n1 power_growth_estimate_of_le_pow,
      Real.log_prod polynomial_bound_by_sixth_power]
  have h_loc_16756 : ∑ b ∈ h_arg_6813, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_arg_6813, Real.log b ≤ ∑ b ∈ h_arg_6813, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((h_iff_3 b).1 hb).2.1) ((h_iff_3 b).1 hb).2.2
      _ = h_arg_6813.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_arg_1581 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_le_5632)
  have h_loc_6647 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_le_2824 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_loc_22627 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left h_le_7367 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_le_5632) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left h_loc_22627 (Nat.cast_nonneg _)
  have h_loc_19016 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_loc_13968]
    push_cast
    nlinarith
  have h_lt_888 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := noe_100
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ h_lt_888 h_loc_19016 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_loc_5678, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_arg_6813, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((h_iff_3 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩
end finite_scale_index.integral_polynomial_hypothesis
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix LieModule LieAlgebra finite_scale_index.L
open finitary_prime_condition (WeightedIrreducibilityBounds EquivariantProjection)
open indexed_polynomial_row (polynomial_base exists_spanning_field_generators)
open LieAlgebra.IsKilling
theorem exists_parameter_le_self_pow (n : ℕ) : ∃ c ≤ n ^ n, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_parameters_1 n c := by
  exact ⟨n ^ n, le_rfl, fun L e 𝔰 _ hs hc => ⟨AdmissibleHeightParameters.fin hs hc, AdmissibleHeightParameters.minimal_relation_of_independent_eval hs hc, AdmissibleHeightParameters.is_unit_of_specialized_block_matrix hs hc⟩⟩
end finite_scale_index.integral_polynomial_hypothesis
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix
theorem exists_rational_commuting_parameter {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (D : IsHypersurfacePresentation) (cont_diff_at_smul_fderiv_apply : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_family_2 D c) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_family_size D c := by
  obtain ⟨c, _, hc⟩ := cont_diff_at_smul_fderiv_apply
  refine ⟨((c + 1) * c + 1) * c + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y U t B h h_loc_16964 => ?_⟩
  have r := linearized_chart_sup_comparison count_le_succ_height_mul_pi lie_normalizer_reduction_1 uniform_bounds_of_certificates y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, exists_linearized_chart_element uniform_bounds_of_certificates y U t B h h_loc_16964⟩, finite_index_span_reduction lie_normalizer_reduction_1 uniform_bounds_of_certificates c hc y U t B h, r.2.1, r.2.2⟩
end finite_scale_index.integral_polynomial_hypothesis
