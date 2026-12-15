module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.IntegrableCompStep_M80470
public import P.MapToResidueFieldSmul_M56492
public import P.ResidueMapPreservesInvariants_M93060
public import P.BoundedFiltrationResidueDistance_M47964
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction.ArithmeticVolumeBounds

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

theorem log_one_add_le_square {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ pol_110
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos adj_101
  push_cast at h3
  nlinarith

theorem integral_filtration_estimate (x : OnePoint (prime_field_alg_closure p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = projective_point_matrix x) {Γ : Type} (Z : characteristic_locus → Γ) (int_109 : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : is_bounded_integral_filtration y (ultrascale_ball_index sc g)) (hdy : dist y (D.lo.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3)
    (h_loc_4271 : D.cur.k * (D.lo * D.integer_index_set.fin_100 * m) - 2 * D.cur.err ≤
      D.cur.D.exi_107.matrix_action_weight (toF g₀) y (ultrascale_ball_index sc g))
    (hOr : S.res.valuation_neighborhood_condition D.cur.D.exi_107 x (2 * ultrascale_ball_index sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight x (t • D.ControlledFiberMap Z) D.coordinate_derivation := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.quadratic_le_constant
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, -, h_loc_22088, -⟩ := D.log_terms_le_fractional_powers.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_measurable_7 : g.β ≤ D.integer_index_set.fin_100 := D.integer_index_set.beta_le_mul
  have h_le_7560 : 0 < D.integer_index_set.fin_100 := by linarith
  have h_le_1780 : 1 ≤ D.lo := h_le_1699.trans D.lower_scale_ge
  have hle_130 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.ControlledFiberMap Z) (S.res.map_105 y) ≤ 3 := by
    have hF : D.ControlledFiberMap Z = S.res.map_105 (witt_lift_matrix_condition w.W Z) := rfl
    rw [hF, ← GradedCoefficientSystem.map_to_residue_field_smul_2]
    exact (S.res.dist_residue_map_le_1 _ _).trans (by rw [dist_comm]; exact hdy)
  have ind_103 := GradedCoefficientSystem.bounded_filtration_residue_distance (Z := S.res) D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal hg₀ hgx hy hw
    (le_refl (2 * ultrascale_ball_index sc g)) hOr
  have h_loc_6109 : 6 * isi_100 (S.res.transcendental_parameter_1 D.cur.D.exi_107) ≤ 2 * D.cur.err := by
    rw [S.res.pair_local_tests D.cur.D.exi_107 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.card_transporter_mul_card_le]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.integer_index_set.fin_100 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_le_7560
  have hlo_101 : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by
    have hlo_139 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have h_ne_zero_1056 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hlo_139]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [ResidueMeasureParameters.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h3 := D.cur.valuation_derivation_change_le
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have abv_100 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have h_loc_14421 : ((D.integer_index_set.fin_100.toNNReal : ℝ≥0) : ℝ) = D.integer_index_set.fin_100 := Real.coe_toNNReal _ h_le_7560.le
  have h_loc_22453 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hle_130.le
  have h_loc_3471 : D.lo * m - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight x (D.lo.toNNReal • D.ControlledFiberMap Z) D.coordinate_derivation := by
    refine le_trans ?_ ind_103
    rw [h_loc_14421, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) = D.cur.k * (D.lo * D.integer_index_set.fin_100 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_arg_1280
  have h_lt_1209 : 0 < lo' := by rw [← NNReal.coe_pos, h_loc_22453]; exact hle_130
  set s : ℝ≥0 := t / lo' with h_arg_579
  have hs1 : s ≤ 1 := by
    rw [h_arg_579, div_le_one h_lt_1209, ← NNReal.coe_le_coe, h_loc_22453]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_lt_1209.ne'
  have hcc := weighted_atlas_transform.TranscendentalParameter.depth_weight_measure_condition D.coordinate_derivation x 0 (lo' • D.ControlledFiberMap Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [MetricCone.ContinuousWeights.zero_iterate_eq_smul _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [weighted_atlas_transform.TranscendentalParameter.estimate_zero] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_loc_22453, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_ne_zero_630 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [ResidueMeasureParameters.o]; have := g.beta_condition; positivity
  have hm := mul_le_mul_of_nonneg_left h_loc_3471 hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have spe_100 : s * D.o ≤ D.o := mul_le_of_le_one_left hE h_ne_zero_630
  have finite_prime_condition_of_max_valuation_diff : (1 - (s : ℝ)) * 0 + s * TranscendentalParameter.estimate_of_single_depth_weight x (lo' • D.ControlledFiberMap Z) D.coordinate_derivation = s * TranscendentalParameter.estimate_of_single_depth_weight x (lo' • D.ControlledFiberMap Z) D.coordinate_derivation := by ring
  rw [finite_prime_condition_of_max_valuation_diff] at hcc
  linarith

end ExtendedRiemannHypothesis_1.GaloisAction.ArithmeticVolumeBounds
