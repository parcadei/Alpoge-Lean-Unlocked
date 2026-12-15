import P.SeparatedBasisData_M52151
import P.FieldRangeNormalize_M66174

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

namespace AlgebraicIntegrality

theorem integrality_condition_mul_left {c : Alg_100} {n : ℕ} (h : polynomial_generation_over_subrings c n) (a : ℕ) : polynomial_generation_over_subrings c (a * n) := by
  obtain ⟨c', hc', e⟩ := h
  exact ⟨a * c', (isIntegral_natCast a).mul hc', by rw [Nat.cast_mul, ← e]; ring⟩

theorem integral_condition_mul [Algebra Alg_100 ℂ] {W ι : Type} [Add W] [Fintype ι] {p : W → ι → ℂ} {n : ℕ}
    (h : exists_addition_and_square_product_formulas p n) (k : ℕ) : exists_addition_and_square_product_formulas p (n * k) := by
  obtain ⟨S, T, hS, hT, h⟩ := h
  refine ⟨S, fun t a => k * T t a, hS, fun t a => (isIntegral_natCast k).mul (hT t a), fun b c => ?_⟩
  obtain ⟨y, h1, h2⟩ := h b c
  refine ⟨y, h1, fun t => ?_⟩
  rw [Nat.cast_mul, mul_comm (n : ℂ), mul_assoc, h2 t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem arithmetic_coordinate_polynomial_estimate [Algebra Alg_100 ℂ] {W ι : Type} {G : ℕ} {p : W → ι → ℂ} {f : Option (Fin G) → ι}
    {L : Equ_100} {δ n : ℕ} {u₀ : Fin G → ℤ} {l : ι → MvPolynomial (Fin G) Alg_100}
    {Φ : ι → (MvPolynomial (Fin G) Alg_100)[X]}
    (h : w_arith.AbelianHeights_1.RelativeForm_1.arithmetic_system_condition p f L δ n u₀ l Φ) (a : ℕ) :
    w_arith.AbelianHeights_1.RelativeForm_1.arithmetic_system_condition p f L δ (a * n) u₀ l Φ := by
  intro i
  obtain ⟨⟨local_congruence_of_intertwining, de, exists_compatible_valuation_family, le, r, s, q, hrs, e, exists_monic_division_degree_bound⟩, ev⟩ := h i
  exact ⟨⟨local_congruence_of_intertwining, de, exists_compatible_valuation_family, integrality_condition_mul_left le a, r, s, q, hrs, e, integrality_condition_mul_left exists_monic_division_degree_bound a⟩, ev⟩

theorem coordinate_coefficient_bound {G M c : ℕ} (c₀ : 0 < c) (h : c * 4 = M) {Ω : Matrix (Fin G) (Fin G) ℂ} (h_mem_2487 : Ω.IsSymm)
    (b : FiniteRelationWitnesses (Fin G) 4) : exi_109 4 Ω 0 b = theta_coefficient M Ω (field_bound_of_weighted_order.scale_relation_witnesses c₀ h b) := by
  simp [theta_coefficient, exi_109, valuation_comparison_of_linear_forms, field_bound_of_weighted_order.field_range_normalize, sym, glued_value_none h_mem_2487, AdjointGeneratingTriple.ex_zero_2]

theorem card_relation_witnesses (G : ℕ) : Fintype.card (FiniteRelationWitnesses (Fin G) 4) = 16 ^ G := by
  simp [Fintype.card_prod, ← mul_pow]

theorem exists_clear_denominators (hC : chart_good_locus) {L : Equ_100} [NumberField L] {κ : Type} [Finite κ] (y : κ → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y) := by
  have := Fintype.ofFinite κ
  by_cases hy : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    simp only [hy, Pi.zero_apply, mul_zero]
    exact ⟨isIntegral_zero, by simp [house]⟩
  · exact (hC L κ y).1 hy

theorem exists_nonzero_nat_log_le [Algebra Alg_100 ℂ] (hA : theta_coordinate_finite_sum_condition) (hC : chart_good_locus) {G M : ℕ} {L : Equ_100} [NumberField L]
    (z : AlgebraicPeriodData G M L) (hz : z.i = exists_valuation_adapted_coordinates L) (hM : 4 ∣ M) (M₀ : M ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Real.log m ≤ 16 ^ G * (finrank ℚ L * (2 * logHeight z.y)) ∧
      exists_addition_and_square_product_formulas (level_four_theta_coordinate z.Ω) (4 ^ G * m ^ 2) := by
  obtain ⟨c, rfl⟩ := hM
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => M₀ (by rw [h])
  have e : c * 4 = 4 * c := mul_comm _ _
  obtain ⟨d, d₀, hd⟩ := exists_clear_denominators hC z.y
  let y : FiniteRelationWitnesses (Fin G) 4 → L := fun b => d * z.y (field_bound_of_weighted_order.scale_relation_witnesses c₀ e b)
  have hy : ∀ b, IsIntegral ℤ (y b) ∧ house (y b) ≤ Real.exp (2 * logHeight z.y) := fun b => hd _
  obtain ⟨m, m₀, hm, height_ratio_le⟩ := (hC L _ y).2 _ (by have := logHeight_nonneg z.y; positivity) hy
  refine ⟨m, m₀, by rw [card_relation_witnesses] at hm; exact_mod_cast hm, hA G z.Ω (fun b => (y b : Alg_100)) m z.exi_130 ?_ fun b =>
    ⟨by simpa using (hy b).1.algebraMap (B := Alg_100), fun h => height_ratio_le b fun h' => h (by simp [h'])⟩⟩
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := z.torsion_subgroup_reduction
  refine ⟨κ / z.i d, div_ne_zero infinite_place_bounds_1 ((map_ne_zero z.i).2 d₀), funext fun b => ?_⟩
  rw [coordinate_coefficient_bound c₀ e z.exi_130.1, hκ]
  have : z.i d ≠ 0 := (map_ne_zero z.i).2 d₀
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, y]
  rw [hz] at this ⊢
  simp only [exists_valuation_adapted_coordinates, RingHom.comp_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
    map_mul] at this ⊢
  field_simp

theorem rational_shadow_scale {L : Equ_100} {G δ : ℕ} (d : L) (v : (Fin δ → Option (Option (Fin G))) → L) :
    rational_shadow_estimate (fun m => d * v m) = .C (.C (d : Alg_100)) * rational_shadow_estimate v := by
  simp only [rational_shadow_estimate, Finset.mul_sum, IntermediateField.coe_mul, map_mul, mul_assoc]

theorem rational_shadow_scale_1 {L : Equ_100} {G δ : ℕ} {d : L} (d₀ : d ≠ 0)
    {v : (Fin δ → Option (Option (Fin G))) → L}
    (h : algebraic_polynomial_condition (rational_shadow_estimate v)) : algebraic_polynomial_condition (rational_shadow_estimate fun m => d * v m) := by
  have c₀ : (MvPolynomial.C (d : Alg_100) : MvPolynomial (Fin G) Alg_100) ≠ 0 := by simpa using d₀
  rw [rational_shadow_scale]
  refine ⟨by rw [Polynomial.natDegree_C_mul c₀]; exact h.1, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (Ne.isUnit ?_)) h.2
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c₀

theorem level_factorial_divisibility_estimate [Algebra Alg_100 ℂ] (hC : chart_good_locus) (hR : arithmetic_scheme_bound_1) (hM : arithmetic_scheme_lifting_condition) {G M : ℕ}
    {L : Equ_100} [NumberField L] (z : AlgebraicPeriodData G M L) (hz : z.i = exists_valuation_adapted_coordinates L) (M₀ : M ≠ 0)
    (hdvd : 4 * (polynomial_level_bound G 4).factorial ∣ M) {f : Option (Fin G) → FiniteRelationWitnesses (Fin G) 4} (hf : SeparatedBasisData z.Ω f)
    {D : ℕ}
    (hD : finrank ℚ L ≤ D) : ∃ k : ℕ, k ≠ 0 ∧
      Real.log k ≤ ((G + polynomial_level_bound G 4 + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
        (1 + 2 * ((G + 2 : ℝ) ^ polynomial_level_bound G 4 *
          ((G + 2 : ℝ) ^ polynomial_level_bound G 4 * D + polynomial_level_bound G 4 * logHeight z.y))) ∧
      ∃ u₀ l Φ, w_arith.AbelianHeights_1.RelativeForm_1.arithmetic_system_condition (level_four_theta_coordinate z.Ω) f L (polynomial_level_bound G 4) k u₀ l Φ := by
  set δ := polynomial_level_bound G 4
  set A : ℝ := (G + 2 : ℝ) ^ δ
  set H : ℝ := 2 * (A * (A * D + δ * logHeight z.y))
  have h₀ := logHeight_nonneg z.y
  have A₀ : 0 ≤ A := by positivity
  have wed_100 : ∀ i, ∃ v : (Fin δ → Option (Option (Fin G))) → L, algebraic_polynomial_condition (rational_shadow_estimate v) ∧
      (∀ m, IsIntegral ℤ (v m) ∧ house (v m) ≤ Real.exp H) ∧ ∀ b, level_four_theta_coordinate z.Ω b (f none) ≠ 0 →
        (rational_shadow_estimate v).eval₂ (MvPolynomial.aeval (exists_embedding_transcendental_image (level_four_theta_coordinate z.Ω) f b)).toRingHom
          (tangent_minor_cross_identity (level_four_theta_coordinate z.Ω) f b i) = 0 := by
    intro i
    obtain ⟨v, sep, ht, ev⟩ := hR G M L z hz M₀ hdvd f i hf
    have v₀ : v ≠ 0 := by
      rintro rfl
      simp [rational_shadow_estimate, algebraic_polynomial_condition] at sep
    obtain ⟨d, d₀, hd⟩ := (hC L _ v).1 v₀
    refine ⟨fun m => d * v m, rational_shadow_scale_1 d₀ sep, fun m => ⟨(hd m).1, (hd m).2.trans ?_⟩, fun b hb => ?_⟩
    · have hF : (finrank ℚ L : ℝ) ≤ D := by exact_mod_cast hD
      simp only [H]
      gcongr
      calc logHeight v ≤ A * (A * finrank ℚ L + δ * logHeight z.y) := ht
        _ ≤ A * (A * D + δ * logHeight z.y) := by gcongr
    · rw [rational_shadow_scale, Polynomial.eval₂_mul, ev b hb, mul_zero]
  choose v wed_100 using wed_100
  obtain ⟨u₀, k, k₀, hk, heq⟩ := hM L (FiniteRelationWitnesses (Fin G) 4) G δ (G + δ + 16 ^ G + D) H v
    (by rw [card_relation_witnesses]; linarith) (by positivity) fun i => ⟨(wed_100 i).1, (wed_100 i).2.1⟩
  refine ⟨k, k₀, by exact_mod_cast hk, u₀, fun i => (rational_shadow_estimate (v i)).leadingCoeff,
    fun i => (rational_shadow_estimate (v i)).integralNormalization, fun i => ⟨heq i, fun b hb => ?_⟩⟩
  rw [show MvPolynomial.aeval (exists_embedding_transcendental_image (level_four_theta_coordinate z.Ω) f b) (rational_shadow_estimate (v i)).leadingCoeff =
      (MvPolynomial.aeval (exists_embedding_transcendental_image (level_four_theta_coordinate z.Ω) f b)).toRingHom (rational_shadow_estimate (v i)).leadingCoeff from rfl,
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul (wed_100 i).1.1, (wed_100 i).2.2 b hb, mul_zero]

theorem polynomial_growth_estimate_3 {G D δ : ℕ} {F h lm transcendence_basis_specialization_step : ℝ} (hF : F ≤ D) (hF0 : 0 ≤ F) (h₀ : 0 ≤ h)
    (hm : lm ≤ 16 ^ G * (F * (2 * h)))
    (hk : transcendence_basis_specialization_step ≤ ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
      (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))) :
    G * Real.log 4 + 2 * lm + transcendence_basis_specialization_step ≤
      ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ (2 * (G + δ + 16 ^ G + D) + 14) * (1 + h) := by
  set t := G + δ + 16 ^ G + D with ht
  set T : ℝ := (t : ℝ) + 2 with hT
  have aeval_sum_eq_zero_iff : (t : ℝ) ≤ T := by linarith
  have adjoint_translation_formula : 2 ≤ T := by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
  have adjoint_relation_of_local_coordinates : 0 ≤ T := by linarith
  have h_loc_2815 : (G : ℝ) ≤ t := by exact_mod_cast (le_add_right (le_add_right (le_add_right le_rfl)) : G ≤ t)
  have hG : (G : ℝ) ≤ T := h_loc_2815.trans aeval_sum_eq_zero_iff
  have hD : (D : ℝ) ≤ T := le_trans (by exact_mod_cast (le_add_left le_rfl : D ≤ t)) aeval_sum_eq_zero_iff
  have h_le_8344 : δ ≤ t := le_add_right (le_add_right (le_add_left le_rfl))
  have hδ : (δ : ℝ) ≤ T := le_trans (by exact_mod_cast h_le_8344) aeval_sum_eq_zero_iff
  have h_lt_382 : (16 : ℝ) ^ G ≤ T := le_trans (by exact_mod_cast (le_add_right (le_add_left le_rfl) : 16 ^ G ≤ t)) aeval_sum_eq_zero_iff
  have multivariate_polynomial_condition_29 : 4 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) adjoint_translation_formula 2
    norm_num at this
    exact this
  set X : ℝ := 1 + h with hX
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := by linarith
  set P : ℝ := T ^ t with hP
  have scaled_corrections_mem_valuation_subring : 1 ≤ P := one_le_pow₀ (by linarith)
  have BinaryPolynomial_1 : 1 ≤ P ^ 2 := one_le_pow₀ scaled_corrections_mem_valuation_subring
  have hA : (G + 2 : ℝ) ^ δ ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) δ).trans (pow_le_pow_right₀ (by linarith) h_le_8344)
  have h_ne_zero_861 : 0 ≤ (G + 2 : ℝ) ^ δ := by positivity
  have padic_field_derivation : (0 : ℝ) ≤ D := D.cast_nonneg
  have combine_arithmetic_bounds : (G + 2 : ℝ) ^ δ * D + δ * h ≤ P * T * X := by
    have e1 : (G + 2 : ℝ) ^ δ * D ≤ P * T := mul_le_mul hA hD padic_field_derivation (by linarith)
    have e2 : (δ : ℝ) * h ≤ P * T * h := by
      have : (δ : ℝ) ≤ P * T := hδ.trans (le_mul_of_one_le_left adjoint_relation_of_local_coordinates scaled_corrections_mem_valuation_subring)
      exact mul_le_mul_of_nonneg_right this h₀
    have spe_100 : P * T * X = P * T + P * T * h := by rw [hX]; ring
    linarith
  have hH : 1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)) ≤ T ^ 3 * P ^ 2 * X := by
    have e1 : (G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h) ≤ P * (P * T * X) :=
      mul_le_mul hA combine_arithmetic_bounds (by positivity) (by linarith)
    have e2 : (1 : ℝ) ≤ P ^ 2 * (T * X) := by
      have : (1 : ℝ) ≤ T * X := by
        have := mul_le_mul adjoint_translation_formula exists_minor_with_bounded_coordinates_1 zero_le_one adjoint_relation_of_local_coordinates
        linarith
      have := mul_le_mul BinaryPolynomial_1 this zero_le_one (by positivity)
      linarith
    have spe_100 : 3 * T ≤ T ^ 3 := by
      have := mul_le_mul_of_nonneg_left multivariate_polynomial_condition_29 adjoint_relation_of_local_coordinates
      have e : T ^ 3 = T * T ^ 2 := by ring
      linarith
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right spe_100 (by positivity : (0 : ℝ) ≤ P ^ 2 * X)
    have integral_polynomial_hypothesis_of_aux_conditions : P * (P * T * X) = P ^ 2 * (T * X) := by ring
    have eval_zero_combination_eq_sq : 3 * T * (P ^ 2 * X) = 3 * (P ^ 2 * (T * X)) := by ring
    have h_loc_14860 : T ^ 3 * (P ^ 2 * X) = T ^ 3 * P ^ 2 * X := by ring
    linarith
  have hlk : transcendence_basis_specialization_step ≤ T ^ 12 * P ^ 2 * X := by
    refine hk.trans ?_
    calc T ^ 9 * (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))
        ≤ T ^ 9 * (T ^ 3 * P ^ 2 * X) := by gcongr
      _ = T ^ 12 * P ^ 2 * X := by ring
  have hlm : 2 * lm ≤ 4 * T ^ 2 * X := by
    have e1 : (16 : ℝ) ^ G * (F * (2 * h)) ≤ T * (T * (2 * h)) := by
      gcongr
      exact hF.trans hD
    have e2 : 4 * T ^ 2 * h ≤ 4 * T ^ 2 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have spe_100 : T * (T * (2 * h)) = 2 * T ^ 2 * h := by ring
    linarith
  have h_lt_43 : G * Real.log 4 ≤ 3 * T ^ 2 * X := by
    have e1 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e2 : (G : ℝ) * Real.log 4 ≤ T * 3 := mul_le_mul hG e1 (Real.log_nonneg (by norm_num)) adjoint_relation_of_local_coordinates
    have spe_100 : T ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T) adjoint_relation_of_local_coordinates
      have e : T ^ 2 = T * T := by ring
      linarith
    have finite_prime_condition_of_max_valuation_diff : 3 * T ^ 2 ≤ 3 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) exists_minor_with_bounded_coordinates_1
    linarith
  have key : 7 * T ^ 2 ≤ T ^ 12 * P ^ 2 := by
    have a2 : (7 : ℝ) ≤ T ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) adjoint_translation_formula 10)
    calc 7 * T ^ 2 ≤ T ^ 10 * T ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ T ^ 10 * T ^ 2 * P ^ 2 := le_mul_of_one_le_right (by positivity) BinaryPolynomial_1
      _ = T ^ 12 * P ^ 2 := by ring
  have evr_100 : 2 * (T ^ 12 * P ^ 2) ≤ T ^ 14 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ T ^ 2)
      (by positivity : (0 : ℝ) ≤ T ^ 12 * P ^ 2)
    have e : T ^ 14 * P ^ 2 = T ^ 2 * (T ^ 12 * P ^ 2) := by ring
    linarith
  have fin : T ^ (2 * t + 14) = T ^ 14 * P ^ 2 := by rw [pow_add, pow_mul', ← hP, mul_comm]
  rw [fin]
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right key (by linarith : (0 : ℝ) ≤ X)
  have mul_106 := mul_le_mul_of_nonneg_right evr_100 (by linarith : (0 : ℝ) ≤ X)
  have e1 : 3 * T ^ 2 * X + 4 * T ^ 2 * X = 7 * T ^ 2 * X := by ring
  have e2 : 2 * (T ^ 12 * P ^ 2) * X = 2 * (T ^ 12 * P ^ 2 * X) := by ring
  linarith

end AlgebraicIntegrality

open AlgebraicIntegrality in
theorem exists_denominator_of_polynomial_relation : theta_coordinate_finite_sum_condition → chart_good_locus → arithmetic_scheme_bound_1 → arithmetic_scheme_lifting_condition → number_field_extension_condition := by
  intro hA hC hR hM _ G M L _ z hz M₀ hdvd f D hf hD
  obtain ⟨m, m₀, hm, log_height_add_le_of_finrank_le⟩ := exists_nonzero_nat_log_le hA hC z hz (dvd_trans (dvd_mul_right 4 _) hdvd) M₀
  obtain ⟨k, k₀, hk, u₀, l, Φ, heq⟩ := level_factorial_divisibility_estimate hC hR hM z hz M₀ hdvd hf hD
  refine ⟨4 ^ G * m ^ 2 * k, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m₀)) k₀, ?_,
    integral_condition_mul log_height_add_le_of_finrank_le k, u₀, l, Φ, arithmetic_coordinate_polynomial_estimate heq _⟩
  have e : Real.log ((4 ^ G * m ^ 2 * k : ℕ) : ℝ) = G * Real.log 4 + 2 * Real.log m + Real.log k := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast k₀), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key := polynomial_growth_estimate_3 (δ := polynomial_level_bound G 4) (by exact_mod_cast hD) (Nat.cast_nonneg _)
    (logHeight_nonneg z.y) hm hk
  rw [e, geometric_degree_bound]
  push_cast at key ⊢
  exact key

end NumberFieldEmbeddings_1.RelativeForm_1
