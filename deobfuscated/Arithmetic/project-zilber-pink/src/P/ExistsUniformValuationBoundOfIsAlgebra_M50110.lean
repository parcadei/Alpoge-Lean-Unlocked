import P.AlgebraicRelationOfCofiniteSpecializat_M38244
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.polynomial_base
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.PadicLieComparison.Q Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 sum_sq_norm_inner_matrix_mul_vec_eq)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open W (BoundedAlgebraicInteger LieFactorIsomorphism bounded_presentation_embedding BoundedArithmeticTheta)
open idempotent_component_hom.Q (theta_bound_apply abs_entry_le_row_bound small_conjugates_bound)
variable {D : IsHypersurfacePresentation} {p N : ℕ} {α : transform_compatible D.n ℚ}

theorem frobenius_weight_comparison (v : Pad_200 p) {A κ κ' : Type} [Fintype κ] [Fintype κ'] {X : Set A} {B : ℝ} {d : ℂ} {w w' : ℕ} {a : A → κ → ℂ} {b : A → κ' → ℂ}
    (h : ∀ i, BoundedArithmeticTheta X B w' (fun y => d * a y i ^ w) b) (wei_121 : 0 < w) (tez_100 : 0 < w') {y} (m : y ∈ X) :
    v.ν d * (⨆ i, v.ν (a y i)) ^ w ≤ (⨆ i, v.ν (b y i)) ^ w' := by
  have n := pow_nonneg (_root_.Real.iSup_nonneg fun i => v.ν.nonneg (b y i)) w'
  cases isEmpty_or_nonempty κ
  · rwa [_root_.Real.iSup_of_isEmpty, zero_pow wei_121.ne', mul_zero]
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v.ν (a y i))
  rw [← e, ← map_pow, ← map_mul]
  by_cases z : b y = 0
  · obtain ⟨P, -, -, r, l⟩ := h i
    have := l (.refl ℂ) _ _ (r y m)
    rw [z, norm_zero, zero_pow tez_100.ne', mul_zero] at this
    rwa [show d * a y i ^ w = 0 from norm_le_zero_iff.1 this, map_zero]
  · exact abs_entry_le_row_bound v (theta_bound_apply (h i) m) z
theorem sup_valuation_smul (v : Pad_200 p) {κ : Type} (s : ℂ) (z : κ → ℂ) : ⨆ i, v.ν ((s • z) i) = v.ν s * ⨆ i, v.ν (z i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, _root_.Real.mul_iSup_of_nonneg (v.ν.nonneg s)]
theorem eval_eq_zero_of_aeval_eq_zero_of_indep (h : WeightedPullbackData D D N α) : bounded_presentation_embedding D D α N ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) ∧ ∀ i j, (α i j).den ∣ N := by
  have d : ∀ i j, (α i j).den ∣ N := fun i j => by
    have := Rat.den_dvd (N * α i j).num N
    rwa [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 (is_integral_adjoin_iff_monic_eval_eq_zero.2 (weighted_pullback_self_iff.1 h).2.2.2.2.1 i j), Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.1.ne'), Int.natCast_dvd_natCast] at this
  exact ⟨⟨⟨N, h.1, le_rfl, d⟩, (ordered_family_iso_of_weighted_pullback h).1, h.2.1.1, h.2.1.2, by push_cast; omega, fun v _ => Submodule.subset_span
    ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, mulVec_mulVec, mul_inv_eq_one_of_weighted_pullback h, one_mulVec]⟩⟩, d⟩
theorem exists_uniform_valuation_bound_of_is_algebraic {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : b * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  have k : ∀ a : ℕ, (a : ℝ) + 1 ≤ t ^ a := fun a => by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
  rw [pow_add, pow_mul]
  refine mul_le_mul (by linarith [k b]) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  nlinarith [k a, a.cast_nonneg (α := ℝ)]
theorem semilinear_degree_transfer (v : Pad_200 p) (σ : ℂ ≃+* ℂ) : ∃ v' : Pad_200 p, ∀ a, v'.ν a = v.ν (σ a) :=
  ⟨⟨v.ν.comp (f := σ.toRingHom) σ.injective, σ.trans (v.σ.trans σ.symm), fun a b => (congrArg v.ν (map_add σ a b)).trans_le (v.nonarchimedean_sum_le_one_mul _ _),
    ⟨v.hp.1, (congrArg v.ν (map_natCast σ p)).trans v.hp.2⟩, fun a => ⟨(congrArg v.ν (σ.apply_symm_apply _)).trans (v.fr _).1, fun h =>
      (congrArg v.ν (show σ (σ.symm (v.σ (σ a)) - a ^ p) = _ by rw [map_sub, map_pow, σ.apply_symm_apply]; rfl)).trans_lt ((v.fr _).2 h)⟩⟩,
    fun _ => rfl⟩

theorem number_field_extension_of_idempotents (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (definable_vector_combination : polynomial_differential_condition_15.unit_valuation_locus_realization) (dou_100 : idempotent_component_hom.arithmetic_field_condition_2) :
    number_field_extension_condition_152 := fun S exists_rational_intertwiner_of_weight_vanishing nm' fn cr galois_valuation_estimate D complexity_select_option congruent_up_to_unit_transfer => by
  have cs := cr D complexity_select_option congruent_up_to_unit_transfer
  obtain ⟨c, r, z, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing D cs D.n
  obtain ⟨_, _, _, _, _, _, _, _, exists_limit_polynomial_system⟩ := cs
  have evr_100 := (eval_eq_zero_of_aeval_eq_zero_of_indep (weighted_pullback_self (D := D) (Nat.succ_pos ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 2)))).1
  obtain ⟨⟨w₀, em, bounded_complexity_polynomial_locus⟩, -, t⟩ := exists_rational_intertwiner_of_weight_vanishing D 1 _ 3 exists_limit_polynomial_system.cut.exists_limit_polynomial_system.1 le_rfl evr_100 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨w, w', wei_121, tez_100, -, t⟩ := t D 1 3 exists_limit_polynomial_system.cut.exists_limit_polynomial_system.1 evr_100 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨ρ, d₀, k', B₀, family_projection_1, d0, com_109, u1, mem_subfield_of_algebraic_sequence⟩ := dou_100 D _ _ w₀ _ _ (hypersurface_bound_of_jacobian weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria _) em bounded_complexity_polynomial_locus
  replace bounded_complexity_polynomial_locus := bounded_complexity_polynomial_locus.1
  clear em exists_rational_intertwiner_of_weight_vanishing
  generalize S.C D = C at *
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := height_bound_of_valuation_bounds cn fn nm' (differential_height_coordinate wt)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl)
    exacts [map_zeta_ratio_inv_action.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral])
  generalize hn : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) = n
  refine ⟨2 * k' * (n + 1) + d₀ + 2 + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 1) * c, fun p _ v j l => ⟨k, differential_height_coordinate wt, fun β h y m y' m' => ?_⟩⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have projection_eq_of_bracket_eq_zero : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := exists_uniform_valuation_bound_of_is_algebraic (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) (2 * k' * (n + 1) + d₀ + 2) c
  have hB : (((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 : ℕ) + _root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ ((j * p + 2 : ℝ) + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (_root_.Real.log_natCast_nonneg _)) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have vector_submodule_of_matrix : 1 ≤ ((j * p + 2 : ℝ) + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two) (Nat.cast_nonneg _))
  replace d2 := W.IntegralLinearIndependence.mono d2 hB
  generalize ((j * p + 2 : ℝ) + _) ^ c = B at num d2 vector_submodule_of_matrix
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ IntermediateField.adjoin ℚ {ζ, C.ζ 3}, σ x = x) ∧ _root_.Real.exp (-(n * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := small_conjugates_bound aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    rw [hn] at this; linarith
  obtain ⟨v', wed_100⟩ := semilinear_degree_transfer v σ
  obtain ⟨α, a, sum_vanishes_iff_on_uniqueness_sets⟩ := determinant_product_equations_of_fintype σ.symm _ β (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl))).symm)
    (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))).symm) h
  obtain ⟨x, q, e⟩ := sum_vanishes_iff_on_uniqueness_sets y m
  obtain ⟨x', q', e'⟩ := sum_vanishes_iff_on_uniqueness_sets y' m'
  obtain ⟨J, blo_104, t1, t2⟩ := t α (eval_eq_zero_of_aeval_eq_zero_of_indep a).1 (eval_eq_zero_of_aeval_eq_zero_of_indep a).2
  obtain ⟨A, hA⟩ := norm_sq_mul_pow_le_sum_of_squares (v := v') cn sl galois_valuation_estimate wt a
  have matrix_transform_complexity : ∀ x ∈ D.X, sum_sq_norm_inner_matrix_mul_vec_eq C v' x ^ w₀ = (v'.ν ρ * ⨆ i, v'.ν (z D 3 x i)) ^ k' := fun x q => by
    have ist_101 := frobenius_weight_comparison v' u1 com_109 bounded_complexity_polynomial_locus q
    have ite_101 := frobenius_weight_comparison v' mem_subfield_of_algebraic_sequence bounded_complexity_polynomial_locus com_109 q
    rw [val_173 v' d0 (by omega), one_mul, sup_valuation_smul] at ist_101 ite_101
    exact ite_101.antisymm ist_101
  have o : (v'.ν d ^ k') ^ 2 * valuation_filtration_piece C k α x v' ^ (w₀ * w) ≤ valuation_filtration_piece C k α x' v' ^ (w₀ * w) := factorial_bound_absorption (C := C) (v := v') definable_vector_combination
    (f := fun y => ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ (k * (w₀ * w)))) ((polynomial_differential_condition_15.K.period_comparison_family D).smul_mem ((polynomial_differential_condition_15.K.period_comparison_family D).mul_mem
      ((polynomial_differential_condition_15.K.period_comparison_family D).pow_mem blo_104 _) ((polynomial_differential_condition_15.K.period_comparison_family D).pow_mem (analytic_on_complex_ball.P.automorphy_factor_mem cn _).1 _)) _) (R := fun y => valuation_filtration_piece C k α y v' ^ (w₀ * w)) (A := A ^ (w₀ * w))
    (e := w₀ * w) (e' := w₀ * w') (pow_pos (v'.ν.pos d1) _) (fun y m => by
      have r := valuation_piece_pos (C := C) (k := k) (v := v') cn a m
      have ist_101 := frobenius_weight_comparison v' t1 wei_121 tez_100 m
      have ite_101 := frobenius_weight_comparison v' t2 tez_100 wei_121 m
      rw [sup_valuation_smul] at ist_101 ite_101
      have n1 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 y i)
      have power_growth_estimate_of_le_pow := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 (W.aeval_eq_zero_iff_of_prime_relation α y) i)
      have polynomial_bound_by_sixth_power := v'.ν.pos family_projection_1
      have eight_mul_sq_le_add_three_cube := v'.ν.pos (automorphy_factor_of_weighted_pullback cn a m).1
      have mixed_sum_le_cube := (coordinate_bound_pos_and_attained (C := C) v' m).1
      have e1 : v'.ν (ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y ^ (k * (w₀ * w)))) * valuation_filtration_piece C k α y v' ^ (w₀ * w) *
          sum_sq_norm_inner_matrix_mul_vec_eq C v' y ^ (w₀ * w) = v'.ν ρ ^ (k' * w') * ((v'.ν (J y) * ⨆ i, v'.ν (z D 3 (W.aeval_eq_zero_iff_of_prime_relation α y) i)) ^ w) ^ k' := by
        rw [valuation_filtration_piece, div_pow, pow_mul (sum_sq_norm_inner_matrix_mul_vec_eq C v' (trdeg_of_independent_coordinate_polynomials α y)), show sum_sq_norm_inner_matrix_mul_vec_eq C v' (trdeg_of_independent_coordinate_polynomials α y) ^ w₀ = _ from matrix_transform_complexity (W.aeval_eq_zero_iff_of_prime_relation α y) (a.2.1.2 y m)]
        simp only [map_mul, map_div₀, map_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      rw [e1, pow_mul (sum_sq_norm_inner_matrix_mul_vec_eq C v' y) w₀ w', matrix_transform_complexity y m]
      refine ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ?_, ?_⟩
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ist_101 k') (pow_pos polynomial_bound_by_sixth_power (k' * w')).le using 1 <;> ring
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ite_101 k') (pow_pos polynomial_bound_by_sixth_power (k' * w')).le using 1; ring) q q'
  have r1 := definable_coordinate_bounds (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [wed_100, ← e, σ.apply_symm_apply]
  have r2 := definable_coordinate_bounds (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [wed_100, ← e', σ.apply_symm_apply]
  have add_le_mul_add_div := valuation_piece_pos (C := C) (k := k) (v := v') cn a q'
  have exi_138 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 1) * c) * (v'.ν d ^ k') ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans projection_eq_of_bracket_eq_zero) _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (wed_100 d).symm) k') 2) (by positivity)
      (by positivity))
    rw [← pow_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    nlinarith [mul_le_mul_of_nonneg_left vector_submodule_of_matrix (k'.cast_nonneg (α := ℝ)), mul_nonneg (d₀.cast_nonneg (α := ℝ)) (zero_le_one.trans vector_submodule_of_matrix)]
  have scaled_corrections_mem_valuation_subring := one_le_pow₀ (n := (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 1) * c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at exi_138 scaled_corrections_mem_valuation_subring ⊢
  have fin : valuation_filtration_piece C k α x v' ≤ P * valuation_filtration_piece C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos bounded_complexity_polynomial_locus wei_121).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (valuation_piece_pos cn a q) _).le exi_138).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ scaled_corrections_mem_valuation_subring (mul_pos bounded_complexity_polynomial_locus wei_121).ne') o (mul_pos (pow_pos (pow_pos (v'.ν.pos d1) _) _) (pow_pos (valuation_piece_pos cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans scaled_corrections_mem_valuation_subring))
  rwa [valuation_filtration_piece, valuation_filtration_piece, ← mul_div_assoc, div_le_div_iff₀ (factorial_exponential_estimate cn h m) (factorial_exponential_estimate cn h m'), mul_assoc P] at this

end finite_scale_index.PadicLieComparison.polynomial_base
