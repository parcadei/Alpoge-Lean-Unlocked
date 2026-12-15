import P.PadicComplexValuationPartialDeriv_M68534
import P.AevalIntCastRat_M50212

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix
open Polynomial indexed_polynomial_row.AlgebraicFunctions finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
theorem exists_bounded_prime_matrix_witness {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (D : IsHypersurfacePresentation) (hn : D.n ≤ valuation_filtration_piece) {mm : ℕ} (_ : mm ≤ valuation_filtration_piece) (h_arg_6707 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data_2 ((mm + 1) * (1 + D.n + D.n)) c) :
    ∃ c ≤ PolynomialMethods.A 14 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.minimal_polynomial_data_1 D mm c := by
  obtain ⟨c, _, h_arg_6707⟩ := h_arg_6707
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, intertwine_transformed_operator⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨(mm + 1) * (c + e1 + e2 * D.n), by subst intertwine_transformed_operator he1; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun 𝔱 x B₀ a f d valuation_test_element hT mp => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = mm * B₀ := ⟨_, rfl⟩
  set ι := Int.castRingHom ℂ
  set h_loc_21445 := ad D.L ℤ a
  set MultiplicativeBifiltration := h_loc_21445.map ι
  have bracket_quadratic_form_le : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = pairing_condition_of_abs_det_le h_loc_21445 := (analytic_matrix_data.ProjectiveCoordinates.map_matrix_ad (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (Rat.cast : ℚ → ℂ) = MultiplicativeBifiltration := bracket_quadratic_form_le ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := valuation_test_element.1
  have H : fib_100.centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
    show ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) ?_ ?_ ?_ ?_ valuation_test_element.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_mul_vec_eq_neg_swap, ad_rat_cast_2, lifted_matrix_mul_vec, show ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [cartier_operator_of_perfect_field]
    · rw [ad_zero_2, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_add_3, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul_of_comm_ring, smul_mulVec, hy, smul_zero]
  have integer_lattice_induction := @ex D x hx (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) H MultiplicativeBifiltration hA
  have ex' : ∀ FreeGradedGenerators M2 : transform_compatible D.n ℂ, (∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ∀ v, MultiplicativeBifiltration *ᵥ v = μ • v → FreeGradedGenerators *ᵥ v = M2 *ᵥ v) → FreeGradedGenerators = M2 :=
    fun FreeGradedGenerators M2 hh => integer_lattice_induction fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := map_aeval_eq_zero_of_ker_le h_loc_21445
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → MultiplicativeBifiltration *ᵥ v = μ • v → ‖μ‖ ≤ B₀ := fun μ v z e => by
    have t := eventually_span_le_adjoin e (f.map ι)
    rw [← map_aeval_matrix, hT.cont_diff_and_polynomial_of_linear_generators.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.cont_diff_and_polynomial_of_linear_generators.2.2.2.2 μ (mem_rootSet.2 ⟨hT.cont_diff_and_polynomial_of_linear_generators.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_le_6888 : ∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ‖μ‖ ≤ B₀ := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨𝓡, hR⟩ : ∃ 𝓡 : Set ℂ, 𝓡 = (fun p : ℕ × ℂ => p.1 * p.2) '' Set.Iic mm ×ˢ GermExpressionBound MultiplicativeBifiltration := ⟨_, rfl⟩
  have sk : ∀ k ≤ mm, ∀ {μ}, μ ∈ GermExpressionBound MultiplicativeBifiltration → k * μ ∈ 𝓡 := fun k h μ m => hR.ge ⟨(k, μ), ⟨h, m⟩, rfl⟩
  have exists_subst_hom_preserving_constant : ∀ {μ}, μ ∈ GermExpressionBound MultiplicativeBifiltration → μ ∈ 𝓡 := fun m => by simpa using sk 1 mp m
  have cont_diff_at_smul_fderiv_apply : ((mm : ℂ) * ·) '' GermExpressionBound MultiplicativeBifiltration ⊆ 𝓡 := Set.forall_mem_image.2 fun _ => sk mm le_rfl
  have fn := (Set.finite_Iic mm).prod s1
  have hRb : ∀ μ ∈ 𝓡, IsIntegral ℤ μ ∧ ‖μ‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ 𝓡 := fun μ m₀ => by
    obtain ⟨⟨k, μ⟩, ⟨h, m⟩, rfl⟩ := hR.le m₀
    refine ⟨(isIntegral_natCast k).mul (mul_vec_eq_zero_of_det_ne_zero μ m).1, ?_, fun σ => by simpa using sk k h ((mul_vec_eq_zero_of_det_ne_zero μ m).2 σ)⟩
    rw [norm_mul, Complex.norm_natCast, hB, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 h) (h_le_6888 μ m) (norm_nonneg _) mm.cast_nonneg
  obtain ⟨fin_100, h_measurable_7⟩ : ∃ fin_100, fin_100 = mm • h_loc_21445 := ⟨_, rfl⟩
  have eg : ∀ (μ : ℂ) v, MultiplicativeBifiltration *ᵥ v = μ • v → fin_100.map ι *ᵥ v = (mm * μ) • v := fun μ v k => by
    rw [h_measurable_7, ← RingHom.mapMatrix_apply, map_nsmul, smul_mulVec, mul_smul, Nat.cast_smul_eq_nsmul]; exact congrArg _ k
  obtain ⟨P, q, m, z₀, u⟩ := h_arg_6707 𝓡 B (hR ▸ fn.image _) (by
    rw [hR]
    refine (Set.ncard_image_le fn).trans ?_
    rw [Set.ncard_prod, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact Nat.mul_le_mul_left _ s2) hRb
  obtain ⟨h_loc_13041, hPc, hqs, hm0, hz₀, tan_101, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ ((mm : ℂ) * ·) '' GermExpressionBound MultiplicativeBifiltration, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [eval_sub_integer_polynomial, Int.cast_natCast, ← u.zero (exists_subst_hom_preserving_constant (.inl rfl)), sub_eq_zero]
    exact ⟨fun t => u.inj (cont_diff_at_smul_fderiv_apply hμ) (exists_subst_hom_preserving_constant (.inl rfl)) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_lt_505, h_loc_10984, h_mem_1466, h_loc_21028⟩ := polynomial_action_on_eigenspaces fin_100 _ (s1.image _) (fun FreeGradedGenerators M2 hh => ex' FreeGradedGenerators M2 fun μ m v k => hh _ ⟨μ, m, rfl⟩ v (eg μ v k)) _ hy0
  obtain ⟨C1, h_arg_5210⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_arg_5210 ▸ abs_eval_le_of_coeff_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_arg_5210 ▸ abs_eval_le_of_coeff_bound (hPc k).1 (hPc k).2 hz₀
  have h_loc_14963 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_loc_13041) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨has_normalized_inverse_data, h_arg_9738⟩ : ∃ has_normalized_inverse_data : ℕ, has_normalized_inverse_data = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_lt_345 : 0 < C1 := by rw [h_arg_5210]; positivity
  have h_lt_406 : 0 < has_normalized_inverse_data := by rw [h_arg_9738]; positivity
  have h_loc_24594 : ρ.natAbs ≤ has_normalized_inverse_data ^ D.n := by
    have t := h_loc_21028 has_normalized_inverse_data (by exact_mod_cast h_lt_406) fun μ hμ => (norm_eval_int_polynomial_le h_loc_14963 hyc (hRb μ (cont_diff_at_smul_fderiv_apply hμ)).2.1).trans_eq (by rw [h_arg_9738]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (has_normalized_inverse_data : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero tan_101 hqz) h_lt_505), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have blm_100 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have integral_finset : C1 ≤ (B + 2) ^ e1 := by
      rw [h_arg_5210, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self _ _) le_rfl) (Nat.pow_le_pow_left (le_add_two_pow_self _ _) _)
    have h_le_2249 : has_normalized_inverse_data ≤ (B + 2) ^ e2 := by
      calc has_normalized_inverse_data = (c + 1) * (2 * C1) * (B + 1) ^ c := h_arg_9738
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self _ _) (Nat.mul_le_mul (by rw [pow_one]; exact blm_100) integral_finset)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [intertwine_transformed_operator, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans integral_finset)) (h_loc_24594.trans (Nat.pow_le_pow_left h_le_2249 _))
      _ = (B + 2) ^ (c + e1 + e2 * D.n) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by have := @Nat.lt_pow_self mm (B₀ + 2) (by omega); rw [hB, pow_succ]; nlinarith) _
  · intro l _ N hl hN h_loc_6076
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_loc_25034 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_loc_9150 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_loc_13883 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_loc_8119 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_loc_6076)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_loc_8119 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_ne_zero_291 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_loc_9150
    have h_ne_zero_220 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_ne_zero_291 (by rw [h, map_zero])
    obtain ⟨transfer_of_algebraic_independent_images, h_le_515⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_loc_10071 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * transfer_of_algebraic_independent_images) := by linear_combination h_le_515
    have hu0 : (1 + N * w * transfer_of_algebraic_independent_images : ℤ) ≠ 0 := fun h => h_ne_zero_220 (by rw [h_loc_10071, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_int_cast_rat]; exact Int.cast_ne_zero.2 h_ne_zero_220
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have com_109 : aeval (0 : ℂ) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aeval_rational_section P q _ 0).1, u.zero (exists_subst_hom_preserving_constant (.inl rfl)), ← (aeval_rational_section P q _ 0).2, inv_mul_cancel₀ n']
    have scaled_det_eq_of_mem_span : ∀ μ ∈ 𝓡, ∀ ν ∈ 𝓡, μ + ν ∈ 𝓡 → aeval (μ + ν) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        aeval μ (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) * aeval ν (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) := fun μ m ν m' exc_100 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' exc_100)
      rw [eval_mul, eval_mul, ← (aeval_rational_section P q _ 0).2] at this
      rw [(aeval_rational_section P q _ _).1, (aeval_rational_section P q _ _).1, (aeval_rational_section P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    obtain ⟨Is, inv, fix⟩ := symplectic_similitude_product_transport hx H hA com_109 fun μ m ν m' h => scaled_det_eq_of_mem_span μ (exists_subst_hom_preserving_constant m) ν (exists_subst_hom_preserving_constant m') (exists_subst_hom_preserving_constant h)
    have exists_integral_regular_representation : ∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ∀ k ≤ mm, aeval (k * μ) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) = aeval μ (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ k := fun μ m k => by
      induction k with
      | zero => intro; rw [Nat.cast_zero, zero_mul, com_109, pow_zero]
      | succ k i =>
        intro h
        have := sk _ h m
        rw [Nat.cast_succ, add_one_mul] at this ⊢
        rw [scaled_det_eq_of_mem_span _ (sk k (by omega) m) μ (exists_subst_hom_preserving_constant m) this, i (by omega), pow_succ]
    have eval2_smul_of_is_homogeneous : aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ mm = aeval (pairing_condition_of_abs_det_le fin_100) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective (integer_lattice_induction fun μ m _ v k => by
        simp only [← map_pow, map_aeval_matrix]
        rw [eventually_span_le_adjoin (M := (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (algebraMap ℚ ℂ)) (hA.symm ▸ k :), eventually_span_le_adjoin (M := (pairing_condition_of_abs_det_le fin_100).map (algebraMap ℚ ℂ))
          ((congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Rat.cast_intCast _)).trans (eg μ v k)), eval_map_algebraMap, eval_map_algebraMap,
          map_pow, exists_integral_regular_representation μ m mm le_rfl])
    set s := aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have blo_104 : ∀ (A' : transform_compatible D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, MultiplicativeBifiltration *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, -μ ∈ GermExpressionBound MultiplicativeBifiltration → sg μ ∈ GermExpressionBound MultiplicativeBifiltration) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_loc_19995 h_loc_9570 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (integer_lattice_induction (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : transform_compatible D.n ℤ)).map ι) fun μ m m' v k => (polynomial_action_on_eigenvector P 0 (h_loc_19995 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.exists_glued_residue_data _ (exists_subst_hom_preserving_constant (h_loc_9570 μ m m'))).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have extend_with_witnesses := blo_104 h_loc_21445 id (fun μ v k => k) fun μ m _ => m
    have G2 := blo_104 (-h_loc_21445) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, hle_101⟩ := exists_polynomial_of_scaled_eval _ _ extend_with_witnesses N w q _ h_loc_10071 hu0 tan_101
    obtain ⟨H2, hle_122⟩ := exists_polynomial_of_scaled_eval _ _ G2 N w q _ h_loc_10071 hu0 tan_101
    have hs : s = ((1 + N * w * transfer_of_algebraic_independent_images : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • pairing_condition_of_abs_det_le H1) := by
      rw [← hle_101, ← aeval_int_cast_rat, ← aeval_section_eq_inv_smul, ← bracket_quadratic_form_le]
    have hs' : aeval (-ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * transfer_of_algebraic_independent_images : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • pairing_condition_of_abs_det_le H2) := by
      rw [← hle_122, ← aeval_int_cast_rat, ← aeval_section_eq_inv_smul, bracket_quadratic_form_le, pairing_condition_of_abs_det_le, pairing_condition_of_abs_det_le, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_loc_21445.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) _ = _
      rw [bracket_quadratic_form_le]; exact aeval_section_eq_inv_smul P q _ h_loc_21445
    generalize hu : (1 + N * w * transfer_of_algebraic_independent_images : ℤ) = u at hs hs' h_loc_10071 hu0
    obtain ⟨ε, congruent_one_pow, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_le_3146 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, congruent_one_pow, Int.cast_mul]
    have paired_splitting_comparison : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - transfer_of_algebraic_independent_images • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, aeval_mem_adjoin_singleton ℚ _, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_ne_zero_291 ?_)
        rw [h_loc_10071, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) transfer_of_algebraic_independent_images)
          rwa [show u - ↑N * w * transfer_of_algebraic_independent_images = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      have hu' : (u : ℚ) = 1 + N * w * transfer_of_algebraic_independent_images := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro definable_exists_coordinates _
      set ScaledDerivationConditions := aeval fin_100 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set complex_valuation_condition := aeval fin_100 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set MapComplexityBound : transform_compatible D.n ℚ := 1 - (ρ : ℚ)⁻¹ • pairing_condition_of_abs_det_le (V * ScaledDerivationConditions)
      have h_loc_11423 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_lt_505
      have h_loc_17130 : ∀ A X : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le X = pairing_condition_of_abs_det_le (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_loc_6647 : pairing_condition_of_abs_det_le fin_100 * MapComplexityBound = 0 := by
        have e : MapComplexityBound = (ρ : ℚ)⁻¹ • pairing_condition_of_abs_det_le (ρ • 1 - V * ScaledDerivationConditions) := Matrix.ext fun i j => by
          simp only [MapComplexityBound, pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_loc_17130, h_mem_1466]
        ext i j; simp [pairing_condition_of_abs_det_le]
      have hcol : ∀ j, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ (fun k => MapComplexityBound k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_loc_6647 i) j
        rw [h_measurable_7, show pairing_condition_of_abs_det_le (mm • h_loc_21445) = (mm : ℚ) • pairing_condition_of_abs_det_le h_loc_21445 from (map_nsmul (Int.castRingHom ℚ).mapMatrix mm h_loc_21445).trans
          (Nat.cast_smul_eq_nsmul ℚ mm _).symm, Matrix.smul_mul] at this
        rw [bracket_quadratic_form_le]; exact ((mul_eq_zero (a := (mm : ℚ)) (b := (pairing_condition_of_abs_det_le h_loc_21445 * MapComplexityBound) i j)).1 this).resolve_left (Nat.cast_ne_zero.2 mp.ne')
      have hsP : s * MapComplexityBound = MapComplexityBound := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      replace hsP : s ^ mm * MapComplexityBound = MapComplexityBound := Nat.rec (motive := fun k => s ^ k * MapComplexityBound = MapComplexityBound) (by rw [pow_zero, one_mul])
        (fun k i => by rw [pow_succ, mul_assoc, hsP, i]) mm
      have hmem : (E.complex_linear_map_of_rational MapComplexityBound : transform_compatible D.n ℚ_[l]) *ᵥ definable_exists_coordinates ∈ translated_coordinate_estimate l 𝔱 := by
        have e : (E.complex_linear_map_of_rational MapComplexityBound : transform_compatible D.n ℚ_[l]) *ᵥ definable_exists_coordinates = ∑ j, definable_exists_coordinates j • indexed_polynomial_row.coordinate_lift_mul_vec (fun k => MapComplexityBound k j) := funext fun i => by
          simp [mulVec, dotProduct, E.complex_linear_map_of_rational, indexed_polynomial_row.coordinate_lift_mul_vec, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_loc_6922 : pairing_condition_of_abs_det_le complex_valuation_condition = (aeval (fin_100.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_loc_19995 := map_aeval_matrix (evalRingHom (q.eval 0 * N * w)) (fin_100.map C) P
        rw [show (fin_100.map C).map (evalRingHom (q.eval 0 * N * w)) = fin_100 from Matrix.ext fun i j => by simp] at h_loc_19995
        ext i j
        simp only [complex_valuation_condition, map_sub, aeval_C, ← h_loc_19995, Algebra.algebraMap_eq_smul_one, pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_int_cast_rat, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_loc_16225 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s ^ mm - 1) = pairing_condition_of_abs_det_le complex_valuation_condition := by
        rw [h_loc_6922, eval2_smul_of_is_homogeneous, aeval_section_eq_inv_smul, aeval_int_cast_rat, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_ne_zero_220), one_smul]
      have hS := scaled_padic_difference_eq_integer_matrix (l := l) h_loc_16225
      rw [padic_extension_one] at hS
      have h_loc_3991 : ((ρ : ℤ) : ℚ) • (1 - MapComplexityBound) = pairing_condition_of_abs_det_le (V * ScaledDerivationConditions) := by
        simp only [MapComplexityBound, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_loc_11423, one_smul]
      have hP := scaled_padic_difference_eq_integer_matrix (l := l) h_loc_3991
      rw [padic_extension_one] at hP
      have hK : V * complex_valuation_condition * (V * ScaledDerivationConditions) = (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)) * (V * ScaledDerivationConditions) := by
        calc V * complex_valuation_condition * (V * ScaledDerivationConditions) = V * ScaledDerivationConditions * (V * ScaledDerivationConditions) + V * (complex_valuation_condition - ScaledDerivationConditions) * (V * ScaledDerivationConditions) := by noncomm_ring
          _ = _ := by rw [h_loc_10984, add_mul, smul_mul, one_mul]
      have h_exists_100 : complex_valuation_condition.map φ = ScaledDerivationConditions.map φ := by
        simp only [complex_valuation_condition, ScaledDerivationConditions]
        rw [map_aeval_matrix, map_aeval_matrix, map_specialized_polynomial_sub_const, map_specialized_polynomial_sub_const, hφt]
      have h_le_6180 : φ.mapMatrix (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)) = φ ρ • (1 : transform_compatible D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ complex_valuation_condition, RingHom.mapMatrix_apply φ ScaledDerivationConditions, h_exists_100, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have dif_105 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_le_6180, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_loc_13883 e
      have hSP : (E.complex_linear_map_of_rational (s ^ mm) : transform_compatible D.n ℚ_[l]) * E.complex_linear_map_of_rational MapComplexityBound = E.complex_linear_map_of_rational MapComplexityBound :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.complex_linear_map_of_rational MapComplexityBound *ᵥ definable_exists_coordinates, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact padic_matrix_polynomial_relation _ _ _ V complex_valuation_condition (V * ScaledDerivationConditions) _ ρ h_ne_zero_220 h_lt_505 hS hP hK dif_105 hSP definable_exists_coordinates
end finite_scale_index.integral_polynomial_hypothesis
