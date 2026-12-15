module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.ProjectiveMatrixPolynomialCriterion_M05145
public import P.MatrixCoordinatePairNeZero_M23987
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.PairingSingletonEqIntegral_M94734

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quadratic_perturbation_lower_bound {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem zpow_neg_nat_cast (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem quadratic_scale_error_bound {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have h_loc_18580 : 0 < T := by linarith
  have h_ne_zero_1198 : 0 < A := hβ.trans_le hA
  have h_loc_13761 : 0 < K := (pow_pos h_loc_18580 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_loc_18580
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have ten_101 : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with h_arg_4937
  set ε := e / A with h_arg_9815
  have hε0 : 0 ≤ ε := by rw [h_arg_9815, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa h_ne_zero_1198.le
    rw [sub_div, mul_div_cancel_left₀ _ h_ne_zero_1198.ne', div_div] at this
    exact this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [h_arg_4937, h_arg_9815]; field_simp; ring
  have hq := quadratic_perturbation_lower_bound ha hε0 hs
  have h_loc_5200 : β / A ≤ 1 := (div_le_one h_ne_zero_1198).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have h_loc_18083 : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [h_arg_9815, he, ten_101 9, ten_101 100]; field_simp
    rw [this]
    calc β / A * (y ^ 9 + y ^ 100) ≤ 1 * (y ^ 9 + y ^ 9) := by gcongr
      _ = 2 * y ^ 9 := by ring
  have h_loc_12522 : O / (K * A ^ 2) ≤ y ^ 20 := by
    rw [hO, div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hβ.le hA 2
    have h3 : T ^ 40 = y ^ 20 * T ^ 60 := by
      rw [hy]; field_simp
    calc β ^ 2 * T ^ 40 = y ^ 20 * (β ^ 2 * T ^ 60) := by rw [h3]; ring
      _ ≤ y ^ 20 * (A ^ 2 * K) := by gcongr
      _ = y ^ 20 * (K * A ^ 2) := by ring
  have hfin : 3 * ε * a + ε ^ 2 / 4 + O / (K * A ^ 2) ≤ (a + 1) * T ^ (-8 : ℤ) := by
    have h_loc_9582 : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast zpow_neg_nat_cast T 8
    rw [h_loc_9582]
    have h_loc_16076 : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) h_loc_16076.le
        _ = y ^ 8 := mul_one _
    have spe_100 : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have finite_prime_condition_of_max_valuation_diff : y ^ 18 ≤ y ^ 8 / 2 := by
      have : y ^ 18 = y ^ 8 * y ^ 10 := by ring
      have hlo_156 : y ^ 10 ≤ 1 / 2 := by
        calc y ^ 10 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left hlo_156 h_loc_16076.le
      linarith
    have integral_polynomial_hypothesis_of_aux_conditions : y ^ 20 ≤ y ^ 8 / 2 := by
      have : y ^ 20 = y ^ 8 * y ^ 12 := by ring
      have h12 : y ^ 12 ≤ 1 / 2 := by
        calc y ^ 12 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h12 h_loc_16076.le
      linarith
    have eval_zero_combination_eq_sq : 6 * y ^ 9 * a ≤ y ^ 8 * a := mul_le_mul_of_nonneg_right e2 ha
    linarith
  rw [mul_div_assoc, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have : a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - ε * s - O / (K * A ^ 2) := by linarith
  calc t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) = t * (a ^ 2 - (a + 1) * T ^ (-8 : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this ht

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

theorem power_le_current_degree : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem two_le_current_rank : 2 ≤ D.cur.k := by
  have hT := sc.hundred_le_thirtieth_power
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.power_le_current_degree

theorem map_projective_matrix (u : 𝓞 L) (v : C) (huv : p.1.ι (D.integer_index_set.τ • u) = p.1.ι (D.integer_index_set.τ • D.ul v)) :
    (weighted_incidence_operator (D.integer_index_set.τ • u)).map p.1.ι = projective_point_matrix (D.field_range_le_of_ratios_generate v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix, ResidueMeasureParameters.field_range_le_of_ratios_generate, huv]

theorem matrix_coordinate_pair_cast_1 (u : 𝓞 L) :
    matrix_coordinate_pair (toF (𝔽 := L) (weighted_incidence_operator (D.integer_index_set.τ • u))) = ((((D.integer_index_set.τ • u : 𝓞 L)) : L), 1) := by
  simp [matrix_coordinate_pair, toF, weighted_incidence_operator]

theorem residue_pair_polynomial_criterion (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.uniform_polynomial_criterion (matrix_coordinate_pair (toF (𝔽 := L) (weighted_incidence_operator (D.integer_index_set.τ • u)))) := by
  rw [D.matrix_coordinate_pair_cast_1 u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, D.cur.hg v', toF, weighted_incidence_operator]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem frame_projection_bound (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x) :
    dist (S.res.map_105 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.exi_107.exi_113 (matrix_coordinate_pair (toF (𝔽 := L) (weighted_incidence_operator (D.integer_index_set.τ • u))))))
      (D.integer_index_set.fin_100.toNNReal • S.dist_le_of_rare_residue_error x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.matrix_coordinate_pair_cast_1 u]
  have hlo_133 := D.cur.fixed_point_eq u hu hh V₀ h_ne_zero_1096 hpr x hx
  have h_loc_21451 := D.cur.mean ((((D.integer_index_set.τ • u : 𝓞 L)) : L), 1) (by simp)
  have h_lt_380 : (0 : ℝ) < D.cur.k := by have := D.two_le_current_rank; positivity
  have h_loc_10644 : D.integer_index_set.fin_100.toNNReal • S.dist_le_of_rare_residue_error x = S.res.map_105 (D.integer_index_set.fin_100.toNNReal • x) :=
    (S.res.map_to_residue_field_smul_2 _ _).symm
  rw [h_loc_10644]
  refine (S.res.dist_residue_map_le_1 _ _).trans ?_
  set f := D.cur.D.exi_107.exi_113 ((((D.integer_index_set.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.exists_maximal_ideal_of_valuation) ≤ g.β / sc.T ^ 100 := by
    rw [MetricCone.dist_smul_smul, dist_comm, SiegelGeneratorStep.dist_normalized_eq_abs_shift, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ h_lt_380]
    rw [mul_div_assoc] at h_loc_21451
    exact h_loc_21451
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.exists_maximal_ideal_of_valuation) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.exists_maximal_ideal_of_valuation) (D.integer_index_set.fin_100.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc hlo_133
    _ = _ := add_comm _ _

theorem distance_le_beta_div_power (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * S.res.valuation_neighborhood_condition D.cur.D.exi_107 (D.field_range_le_of_ratios_generate v) (2 * (D.integer_index_set.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_lt_380 : (0 : ℝ) < D.cur.k := by have := D.two_le_current_rank; positivity
  have hOr := D.ord v (2 * (D.integer_index_set.R₀ + 3))
  have hβ := g.beta_condition
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ h_lt_380 (by positivity)]
  have hk := D.power_le_current_degree
  have h_le_7576 : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos h_loc_18580 58]
  have hO : S.res.valuation_neighborhood_condition D.cur.D.exi_107 (D.field_range_le_of_ratios_generate v) (2 * (D.integer_index_set.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * S.res.valuation_neighborhood_condition D.cur.D.exi_107 (D.field_range_le_of_ratios_generate v) (2 * (D.integer_index_set.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

variable {D}

theorem integral_coordinate_compatibility (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.integer_index_set.τ • u) = p.1.ι (D.integer_index_set.τ • D.ul v)) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x) :
    dist (D.coordinate_derivation.exi_113 (D.field_range_le_of_ratios_generate v)) (S.dist_le_of_rare_residue_error x) ≤ D.residue_measure_scale := by
  have hT := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have hβ := g.beta_condition
  have h_measurable_7 : 0 < D.integer_index_set.fin_100 := hβ.trans_le D.integer_index_set.beta_le_mul
  have hg : (weighted_incidence_operator (D.integer_index_set.τ • u)).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two]
  have hsq := S.res.matrix_coordinate_criterion D.cur.D D.two_le_current_rank (fun v' => (D.cur.hR v').le) hg
    (D.map_projective_matrix u v huv) (D.residue_pair_polynomial_criterion u hu) (le_refl (2 * (D.integer_index_set.R₀ + 3)))
  have exists_normalized_moment_derivative := D.distance_le_beta_div_power v dist_nonneg hsq
  have has_deriv_at_linear_mul_difference := D.frame_projection_bound u hu hh V₀ h_ne_zero_1096 hpr x hx
  have exists_ad_nilpotent_eigenvector_of_row_pairings : weighted_atlas_transform.field_range_le_of_ratios_generate (D.field_range_le_of_ratios_generate v) = matrix_coordinate_pair (projective_point_matrix (D.field_range_le_of_ratios_generate v)) := by simp [ResidueMeasureParameters.field_range_le_of_ratios_generate, weighted_atlas_transform.field_range_le_of_ratios_generate, matrix_coordinate_pair, projective_point_matrix]
  set A₀ : ℝ≥0 := D.integer_index_set.fin_100.toNNReal
  have hA₀ : (A₀ : ℝ) = D.integer_index_set.fin_100 := Real.coe_toNNReal _ h_measurable_7.le
  have h_ne_zero_127 : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set configuration_set := S.res.residue_pair_value_2 D.cur.D.exi_107 (matrix_coordinate_pair (projective_point_matrix (D.field_range_le_of_ratios_generate v)))
  set Af := S.res.map_105 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.exi_107.exi_113 (matrix_coordinate_pair (toF (𝔽 := L) (weighted_incidence_operator (D.integer_index_set.τ • u)))))
  have e1 : D.coordinate_derivation.exi_113 (D.field_range_le_of_ratios_generate v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • configuration_set) := by
    rw [ResidueMeasureParameters.coordinate_derivation, GradedCoefficientSystem.normalized_fiber_eq_inv_smul, exists_ad_nilpotent_eigenvector_of_row_pairings, smul_smul, mul_inv, mul_comm]
  have e2 : S.dist_le_of_rare_residue_error x = A₀⁻¹ • (A₀ • S.dist_le_of_rare_residue_error x) := by
    rw [smul_smul, inv_mul_cancel₀ h_ne_zero_127, one_smul]
  rw [e1, e2, MetricCone.dist_smul_smul, NNReal.coe_inv, hA₀]
  have h_loc_16003 : dist (((D.cur.k : ℝ≥0))⁻¹ • configuration_set) (A₀ • S.dist_le_of_rare_residue_error x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • configuration_set) Af + dist Af (A₀ • S.dist_le_of_rare_residue_error x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at exists_normalized_moment_derivative; linarith
  have h_loc_5200 : g.β / D.integer_index_set.fin_100 ≤ 1 := (div_le_one h_measurable_7).2 D.integer_index_set.beta_le_mul
  have h_loc_18083 : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_loc_102 : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.integer_index_set.fin_100⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • configuration_set) (A₀ • S.dist_le_of_rare_residue_error x)
      ≤ D.integer_index_set.fin_100⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left h_loc_16003 (inv_nonneg.2 h_measurable_7.le)
    _ = g.β / D.integer_index_set.fin_100 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.residue_measure_scale := by
      rw [ResidueMeasureParameters.residue_measure_scale, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem integral_coordinate_estimate_2 (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.integer_index_set.τ • u) = p.1.ι (D.integer_index_set.τ • D.ul v)) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.integer_index_set.fin_100) :
    t * isi_100 (S.dist_le_of_rare_residue_error x) ^ 2 - t * (isi_100 (S.dist_le_of_rare_residue_error x) + 1) * sc.T ^ (-8 : ℤ) ≤ TranscendentalParameter.estimate_of_single_depth_weight (D.field_range_le_of_ratios_generate v) (t • S.dist_le_of_rare_residue_error x) D.coordinate_derivation := by
  have hT := sc.hundred_le_thirtieth_power
  have hβ := g.beta_condition
  have h_measurable_7 : 0 < D.integer_index_set.fin_100 := hβ.trans_le D.integer_index_set.beta_le_mul
  have hg : (weighted_incidence_operator (D.integer_index_set.τ • u)).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two]
  have hA₀ : ((D.integer_index_set.fin_100.toNNReal : ℝ≥0) : ℝ) = D.integer_index_set.fin_100 := Real.coe_toNNReal _ h_measurable_7.le
  have ht' : t ≤ D.integer_index_set.fin_100.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have h_lt_380 : (0 : ℝ) < D.cur.k := by have := D.two_le_current_rank; positivity
  have he := D.frame_projection_bound u hu hh V₀ h_ne_zero_1096 hpr x hx
  have hcon := S.res.projective_matrix_polynomial_criterion D.cur.D D.two_le_current_rank (fun v' => (D.cur.hR v').le) D.integer_index_set.fin_100.toNNReal hg
    (D.map_projective_matrix u v huv) (D.residue_pair_polynomial_criterion u hu) (le_refl (2 * (D.integer_index_set.R₀ + 3)))
    (D.ord v (2 * (D.integer_index_set.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.exi_107.exi_113 (matrix_coordinate_pair (toF (𝔽 := L) (weighted_incidence_operator (D.integer_index_set.τ • u))))
  have eq_zero_of_rat_mul_integral : matrix_coordinate_pair (toF (𝔽 := L) (weighted_incidence_operator (D.integer_index_set.τ • u))) ≠ 0 := by
    rw [D.matrix_coordinate_pair_cast_1 u]; simp
  have h_loc_11213 : isi_100 (S.res.transcendental_parameter_1 D.cur.D.exi_107) = isi_100 f := S.res.pair_local_tests D.cur.D.exi_107 eq_zero_of_rat_mul_integral
  rw [h_loc_11213, hA₀]
  have hFa : D.integer_index_set.fin_100 * isi_100 (S.dist_le_of_rare_residue_error x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ isi_100 f / D.cur.k := by
    have h1 := SiegelGeneratorStep.cone_norm_le_add_dist (D.integer_index_set.fin_100.toNNReal • S.dist_le_of_rare_residue_error x)
      (S.res.map_105 (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [MetricCone.gauss_valuation_smul, hA₀, (S.res.residue_map_preserves_invariants (((D.cur.k : ℝ≥0))⁻¹ • f)).2, MetricCone.gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * isi_100 f = isi_100 f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact quadratic_scale_error_bound t.2 (MetricCone.matrix_norm_nonneg _) hT hβ D.integer_index_set.beta_le_mul D.power_le_current_degree rfl rfl hFa

end ResidueMeasureParameters

end ExtendedRiemannHypothesis_1.GaloisAction
