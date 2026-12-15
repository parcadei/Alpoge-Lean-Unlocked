module
public import P.FieldRangeLeOfRatiosGenerate_M51399
public import P.FiltrationEmpty_M71531
public import P.ResidueMapValuationMatrix_M34458
public import P.IntegrableCompStep_M80470
public import P.MapToResidueFieldSmul_M56492
public import P.ResidueMapPreservesInvariants_M93060
public import P.BoundedFiltrationResidueDistance_M47964
public import P.MatrixFamilyPairingComm_M50574

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_1

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : PadicComplexValuation L} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

theorem single_depth_estimate_le_infty {Or : ℝ}
    (hOr : ∀ q, 2 * ultrascale_ball_index sc g ≤ q → (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.measure_constant_1 - D.o - Or / (D.cur.k * D.integer_index_set.fin_100) ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • D.ControlledFiberMap D.Y) D.coordinate_derivation := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans D.log_terms_le_fractional_powers.1.2.2.2.1
  have h_measurable_7 : g.β ≤ D.integer_index_set.fin_100 := D.integer_index_set.beta_le_mul
  have h_le_7560 : 0 < D.integer_index_set.fin_100 := by linarith
  have h_le_1780 : 1 ≤ D.lo := h_le_1699.trans D.lower_scale_ge
  have hle_130 : 0 < D.lo := by linarith
  have h_le_3419 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.exp_factor_le_scale_sq
  have h_le_6885 : 0 ≤ Or :=
    ((w.res p).neighborhood_value_nonneg D.cur.D.exi_107 OnePoint.infty (2 * ultrascale_ball_index sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (mem_of_coordinate_extension w.D (Alg_100 (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < Alg_100 (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.integer_index_set.uniform_power_bounds (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : thi_100 (fun o => (fun x => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x) (D.Y o) ≠ D.integer_index_set.V (some (.inr D.integer_index_set.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [FiniteMeasureModels.measure_eq_zero_of_forall_not (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, h_loc_4271⟩ := D.cur.galois_compatibility_4 D.lo h_le_1780 h_le_3419 (mem_of_coordinate_extension w.D (Alg_100 (.inr ()))) hcard D.Y
    (D.integer_index_set.uniform_comparison _) (fun x => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x) hpr ∅ (by simp) (by simp)
  rw [ContinuousFieldMaps.filtration_empty D D.lo hle_130.le le_rfl] at h_loc_4271
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = projective_point_matrix (OnePoint.infty : OnePoint (prime_field_alg_closure p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, projective_point_matrix]
  have constantH_1 : toF (𝔽 := L) g₀ = projective_point_matrix (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, projective_point_matrix]
  have hw : dist (D.lo.toNNReal • D.ControlledFiberMap D.Y) ((w.res p).map_105 y) ≤ 3 := by
    have hF : D.ControlledFiberMap D.Y = (w.res p).map_105 (witt_lift_matrix_condition w.W D.Y) :=
      (residue_map_valuation_matrix w.toMaskedCoefficientBounds p (D.integer_index_set.uniform_comparison (.inr ())).1).symm
    rw [hF, ← GradedCoefficientSystem.map_to_residue_field_smul_2]
    exact ((w.res p).dist_residue_map_le_1 _ _).trans (by rw [dist_comm]; exact hdy)
  have ind_103 := GradedCoefficientSystem.bounded_filtration_residue_distance (Z := w.res p) D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal hg₀ hgx hy hw
    (le_refl (2 * ultrascale_ball_index sc g)) (hOr _ le_rfl)
  rw [constantH_1] at ind_103
  have h_loc_6109 : 6 * isi_100 ((w.res p).transcendental_parameter_1 D.cur.D.exi_107) ≤ 2 * D.cur.err := by
    rw [(w.res p).pair_local_tests D.cur.D.exi_107 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.card_transporter_mul_card_le]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.integer_index_set.fin_100 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_le_7560
  have hlo_101 : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by
    have hlo_139 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have h_ne_zero_1056 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hlo_139]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by
            have adj_101 : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk h_measurable_7 h_ne_zero_1056 (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_1056) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) := by
            rw [ResidueMeasureParameters.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h3 := D.cur.valuation_derivation_change_le
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have abv_100 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have h_loc_22453 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hle_130.le
  have h_loc_14421 : ((D.integer_index_set.fin_100.toNNReal : ℝ≥0) : ℝ) = D.integer_index_set.fin_100 := Real.coe_toNNReal _ h_le_7560.le
  have h_loc_3471 : D.lo * D.measure_constant_1 - D.o - Or / (D.cur.k * D.integer_index_set.fin_100) ≤
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (D.lo.toNNReal • D.ControlledFiberMap D.Y) D.coordinate_derivation := by
    refine le_trans ?_ ind_103
    rw [h_loc_14421, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.measure_constant_1 * ((D.cur.k : ℝ) * D.integer_index_set.fin_100) = D.cur.k * (D.lo * D.integer_index_set.fin_100 * D.measure_constant_1) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_arg_1280
  have h_lt_1209 : 0 < lo' := by rw [← NNReal.coe_pos, h_loc_22453]; exact hle_130
  set s : ℝ≥0 := t / lo' with h_arg_579
  have hs1 : s ≤ 1 := by
    rw [h_arg_579, div_le_one h_lt_1209, ← NNReal.coe_le_coe, h_loc_22453]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_lt_1209.ne'
  have hcc := weighted_atlas_transform.TranscendentalParameter.depth_weight_measure_condition D.coordinate_derivation OnePoint.infty 0 (lo' • D.ControlledFiberMap D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [MetricCone.ContinuousWeights.zero_iterate_eq_smul _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [weighted_atlas_transform.TranscendentalParameter.estimate_zero] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_loc_22453, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_ne_zero_630 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.integer_index_set.fin_100) := by
    have : 0 ≤ D.o := by
      simp only [ResidueMeasureParameters.o]; have := g.beta_condition; positivity
    have : 0 ≤ Or / (D.cur.k * D.integer_index_set.fin_100) := div_nonneg h_le_6885 hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left h_loc_3471 hs0
  have e2 : (s : ℝ) * (D.lo * D.measure_constant_1 - D.o - Or / (D.cur.k * D.integer_index_set.fin_100)) =
      t * D.measure_constant_1 - s * (D.o + Or / (D.cur.k * D.integer_index_set.fin_100)) := by rw [← hsr]; ring
  rw [e2] at hm
  have spe_100 : s * (D.o + Or / (D.cur.k * D.integer_index_set.fin_100)) ≤ D.o + Or / (D.cur.k * D.integer_index_set.fin_100) :=
    mul_le_of_le_one_left hE h_ne_zero_630
  have finite_prime_condition_of_max_valuation_diff : (1 - (s : ℝ)) * 0 + s * TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (lo' • D.ControlledFiberMap D.Y) D.coordinate_derivation =
      s * TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (lo' • D.ControlledFiberMap D.Y) D.coordinate_derivation := by ring
  rw [finite_prime_condition_of_max_valuation_diff] at hcc
  linarith

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_1
