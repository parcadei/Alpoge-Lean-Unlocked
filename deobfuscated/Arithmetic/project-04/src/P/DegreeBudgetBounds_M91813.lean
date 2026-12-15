import Mathlib
import P.ExistsBoundedEliminantOfInvariantFamil_M41171
import P.CoefficientComplexityVariable_M55785
import P.IntegralMulShiftBound_M05344
import P.ExistsQuarticDuplicationMatrix_M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ArithmeticPolynomials_3

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.A residue_matrix_condition_6.G MvPolynomial NumberField

noncomputable section

lemma log_le_pos_log (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma disjoint_valuation_span_bound {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := log_le_pos_log (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma root_parameters_option {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    extend_coordinates_1 (weierstrass_root_parameters l1 r) = weierstrass_root_parameters l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [extend_coordinates_1, weierstrass_root_parameters]
  | some j => rfl

lemma weierstrass_evaluation_height_bound {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (weierstrass_root_parameters l1 r) G) ≤
      G.totalDegree * Height.logHeight (weierstrass_root_parameters l1 r) + Module.finrank ℚ K1 * Real.log (coefficient_complexity G) := by
  have h := residue_matrix_condition_6.G.modular_height_bound K1 (Fin 9) G (weierstrass_root_parameters l1 r)
  have h2 : Height.logHeight (extend_coordinates_1 (weierstrass_root_parameters l1 r)) ≤ Height.logHeight (weierstrass_root_parameters l1 r) := by
    rw [root_parameters_option]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma period_index_pos {l : ℂ} (Λ : PeriodPairCorrespondence l) : 1 ≤ Λ.N := by
  unfold PeriodPairCorrespondence.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.first_period_eq, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.first_period_eq, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have observable_specialization_apply : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have h_loc_15901 : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.first_period_eq, observable_specialization_apply, h_loc_15901]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma affine_height_nonneg_2 {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ residue_matrix_condition_6.affineHeight_1 x := by
  have h := residue_matrix_condition_6.G.log_height_eq_finrank_mul_affine_height K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma deg_101 (L d h height_one_prime_weight lL T : ℝ) (exists_normalized_moment_derivative : 1 ≤ d) (h_diff_78 : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (h_ne_zero_180 : 26 * height_one_prime_weight ≤ h) (h_arg_4318 : 0 ≤ height_one_prime_weight) (h_loc_18130 : lL ≤ L) (h_le_4100 : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * height_one_prime_weight + 119 * T * lL) < L ^ 2 * T / 4 := by
  have has_matrix_derivative_at_ratio : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have spe_100 : d * height_one_prime_weight ≤ L / 26000 := by nlinarith
  have finite_prime_condition_of_max_valuation_diff : d * lL ≤ d * L := mul_le_mul_of_nonneg_left h_loc_18130 has_matrix_derivative_at_ratio.le
  have integral_polynomial_hypothesis_of_aux_conditions : d * L ≤ L * L / 26000 := by nlinarith
  have eval_zero_combination_eq_sq : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have h_loc_14860 : d * (T * height_one_prime_weight + 119 * T * lL) = T * (d * height_one_prime_weight) + 119 * T * (d * lL) := by ring
  have differential_control_of_integrality : T * (d * height_one_prime_weight) ≤ T * (L / 26000) := by nlinarith
  have field_condition_of_matrix_valuation : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have frame_sub_ne_zero : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have h_mem_1944 : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma local_model_bounds (ℓ : ℕ) (large_degree : 46000 ≤ ℓ) :
    4 * BoundedTranscendenceData ℓ ≤ LocalModelCompatibility ℓ ∧ LocalModelCompatibility ℓ ≤ ℓ ^ 30 ∧ 1 ≤ LocalModelCompatibility ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold LocalModelCompatibility BoundedTranscendenceData
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma sum_nat_abs_coordinates_le {l : ℂ} (Λ : PeriodPairCorrespondence l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (mem_zero_locus_iff Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (mem_zero_locus_iff Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [mem_zero_locus_iff, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have evr_100 := Nat.mul_le_mul_left a (hM 0 1)
  have blm_100 := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have h_loc_6076 : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ h_loc_6076
  nlinarith

lemma transcendence_parameter_estimate (ℓ N T k S : ℕ) (large_degree : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * BoundedTranscendenceData ℓ ≤ T) (h_le_8576 : T ≤ ℓ ^ 30) (pol_110 : 1 ≤ T) :
    BoundedTranscendenceData ℓ ^ 4 * 2 ^ T * (8 * S * (4 * BoundedTranscendenceData ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have h_le_7570 : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * BoundedTranscendenceData ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * BoundedTranscendenceData ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have mul_vec_eq_zero_of_det_ne_zero : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul h_le_8576 h_le_8576
    have determinant_product_equations_of_pos : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) mul_vec_eq_zero_of_det_ne_zero
    have det_102 : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * BoundedTranscendenceData ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : BoundedTranscendenceData ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold BoundedTranscendenceData
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h_le_7570 (by omega)
  have projection_eq_of_bracket_eq_zero : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc BoundedTranscendenceData ℓ ^ 4 * 2 ^ T * (8 * S * (4 * BoundedTranscendenceData ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 projection_eq_of_bracket_eq_zero) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma one_le_log_six_mul_1 (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have abv_100 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem polynomial_condition_of_field_hypothesis (h2g : valuation_bound_condition_2) : differential_comparison_condition_1 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F exists_weighted_homogeneous_monic_relation hc a ha k hk h_loc_18716
  obtain ⟨lam, hl, hγ⟩ := weierstrass_derivation_substitution H F a k
  set G := bind₁ lam ((⇑(integer_direction_derivation (mem_zero_locus_iff Λ a)))^[k] (rename lift_relation_term_to_tagged_sum F)) with hG
  by_contra eva_108
  have hL := disjoint_valuation_span_bound ι (aeval (weierstrass_root_parameters l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖recursive_weight_bound Λ F a k‖ := norm_pos_iff.mpr eva_108
  have height_linear_forms_le : Real.log ‖recursive_weight_bound Λ F a k‖ ≤ -(lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 4) := by
    have := Real.log_le_log hpos h_loc_18716
    rwa [Real.log_exp] at this
  have hN := period_index_pos Λ
  obtain ⟨hD, h_le_8576, pol_110⟩ := local_model_bounds ℓ H.large_degree
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := sum_nat_abs_coordinates_le Λ ℓ a (LocalModelCompatibility ℓ) hM ha pol_110 hN (by have := H.large_degree; omega)
  obtain ⟨h_loc_2402, h_loc_19840⟩ := admissible_substitution_derivative_bounds (BoundedTranscendenceData ℓ) (LocalModelCompatibility ℓ) k F exists_weighted_homogeneous_monic_relation hc (mem_zero_locus_iff Λ a) lam hl
  have hB := transcendence_parameter_estimate ℓ Λ.N (LocalModelCompatibility ℓ) k _ H.large_degree hN hk.le hS hD h_le_8576 pol_110
  have hnorm : coefficient_complexity G ≤ Λ.N ^ LocalModelCompatibility ℓ * ℓ ^ (119 * LocalModelCompatibility ℓ) := h_loc_19840.trans hB
  have h_loc_19600 := weierstrass_evaluation_height_bound l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have h_le_7570 : (1 : ℝ) ≤ ℓ := by have := H.large_degree; exact_mod_cast (show 1 ≤ ℓ by omega)
  have h_ne_zero_58 : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have h_le_4100 : 0 ≤ Real.log ℓ := Real.log_nonneg h_le_7570
  have exh_100 : Real.log (coefficient_complexity G) ≤ LocalModelCompatibility ℓ * Real.log Λ.N + 119 * LocalModelCompatibility ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (coefficient_complexity G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (coefficient_complexity G : ℝ) ≤ (Λ.N : ℝ) ^ LocalModelCompatibility ℓ * (ℓ : ℝ) ^ (119 * LocalModelCompatibility ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have exists_normalized_moment_derivative : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_loc_13423 : Height.logHeight (weierstrass_root_parameters l1 r) ≤ d * lie_residual_commutes l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have h_loc_7341 := Height.logHeight_nonneg (weierstrass_root_parameters l1 r)
  have h_le_1361 : 26 * Real.log (6 * Λ.N) ≤ lie_residual_commutes l1 Λ.N := by
    unfold lie_residual_commutes; have := affine_height_nonneg_2 l1; linarith
  have h_le_5368 := one_le_log_six_mul_1 Λ.N hN
  have h_ne_zero_180 : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have h_loc_18130 : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_loc_21288 : (G.totalDegree : ℝ) ≤ 3 * LocalModelCompatibility ℓ := by
    have : G.totalDegree ≤ 3 * LocalModelCompatibility ℓ := h_loc_2402.trans (by omega)
    exact_mod_cast this
  have adj_101 : (0 : ℝ) < LocalModelCompatibility ℓ := by exact_mod_cast pol_110
  have key := deg_101 (ℓ : ℝ) d (lie_residual_commutes l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (LocalModelCompatibility ℓ) exists_normalized_moment_derivative H.hd
    (by linarith) (by linarith) h_ne_zero_58 h_loc_18130 h_le_4100 adj_101 (by exact_mod_cast H.large_degree)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (weierstrass_root_parameters l1 r) ≤ 3 * LocalModelCompatibility ℓ * (d * lie_residual_commutes l1 Λ.N) :=
    mul_le_mul h_loc_21288 h_loc_13423 h_loc_7341 (by positivity)
  have c2 : d * Real.log (coefficient_complexity G) ≤ d * (LocalModelCompatibility ℓ * Real.log Λ.N + 119 * LocalModelCompatibility ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left exh_100 (by linarith)
  have e : lie_representation_of_adjoint_generation ℓ * LocalModelCompatibility ℓ / 4 = (ℓ : ℝ) ^ 2 * LocalModelCompatibility ℓ / 4 := by simp [lie_representation_of_adjoint_generation]
  linarith

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.ArithmeticPolynomials_3
