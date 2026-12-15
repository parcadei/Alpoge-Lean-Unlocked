module
public import P.FieldRangeLeOfRatiosGenerate_M51399
public import P.SingleDepthEstimateLeInfty_M28423
public import P.FiberStatisticSmulInvariant_M60119
public import P.QuadraticErrorComparison_M70620
public import P.ResidueMapValuationMatrix_M34458
public import P.ProjectivePairingBound_M94344
public import P.NeighborhoodLeCoefficientBound_M03230
public import P.MatrixActionWeightLe_M59409
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.CardCoordinateExtension_M32419

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomial_scale_error_bound {T β a hi measure_parameter e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ measure_parameter) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (measure_parameter + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (measure_parameter + T ^ (-8 : ℤ)) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with h_loc_21112
  have h_loc_24386 : 0 < X := zpow_pos adj_101 _
  have h_le_1033 : T ^ (-8 : ℤ) = T * X := by
    rw [h_loc_21112, ← zpow_one_add₀ adj_101.ne']; norm_num
  have h_loc_732 : T ^ 9 * X = 1 := by
    rw [h_loc_21112, ← zpow_natCast, ← zpow_add₀ adj_101.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_loc_23778 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt adj_101.le
    nlinarith
  rw [h_le_1033]
  have h1 : hi * a * measure_parameter ≤ a * (β * T ^ 2) * measure_parameter := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_loc_23778 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have h_le_6386 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have shifted_commutator_sandwich_eq_zero : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have mul_106 : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [mul_106, h_loc_732, mul_one] at shifted_commutator_sandwich_eq_zero
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

def measure_scale_4 (measure_parameter : ℝ) : ℝ := D.cur.k * D.integer_index_set.fin_100 * (g.β * sc.T ^ 2) * (measure_parameter + sc.T ^ (-8 : ℤ))

theorem galois_approximation_of_index_set (w₀ : C) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + D.ul w₀ * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x) (measure_parameter : ℝ) (hθ₀ : 0 ≤ measure_parameter)
    (hθ : matrix_family_bilinear_form (w.map_105 p x) (D.ControlledFiberMap D.integer_index_set.X) ≤ measure_parameter) (q : ℕ) (hq : 2 * ultrascale_ball_index sc g ≤ q) :
    (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q ≤ D.measure_scale_4 measure_parameter := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_measurable_7 : g.β ≤ D.integer_index_set.fin_100 := D.integer_index_set.beta_le_mul
  have h_le_7560 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le h_ne_zero_1056 h_measurable_7
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_689 : 1 ≤ D.hi := le_trans h_le_1699 (le_trans D.lower_scale_ge D.lo_le)
  have hlt_200 : 0 ≤ D.hi := by linarith
  obtain ⟨h_loc_20584, -, -⟩ := uniform_pair_iff.1 D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_10267 : Loc D.integer_index_set.X := h_loc_20584.1
  have hoff : ∀ v, D.integer_index_set.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
    intro v h
    rw [_root_.smul_zero] at h
    have h1 : D.cur.cN v = 0 := by exact_mod_cast h.symm
    have := (D.cur.place_bounds v).2
    omega
  have h_loc_2879 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    simp [NumberField.house]; positivity
  have hcard : (Fintype.card (mem_of_coordinate_extension w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [w.card_coordinate_extension_1, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← Real.exp_log (pow_pos hN _), Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith [D.integer_index_set.index_bounds.2])
  have h_loc_15309 : thi_100 (fun o => (fun v => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v) (D.integer_index_set.X o) ≠
      D.integer_index_set.V none o + (0 : 𝓞 L) * D.integer_index_set.V (some (.inr D.integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v) (D.integer_index_set.X o) ≠
        D.integer_index_set.V none o + (0 : 𝓞 L) * D.integer_index_set.V (some (.inr D.integer_index_set.j)) o) = fun _ => False := by
      funext o; simp [NumberFieldScaleData.V]
    rw [this, Ari_102.PrimeLocalAnalysis.ResidueSums.measure_eq_zero_of_forall_not_1 (fun _ h => h)]
    positivity
  obtain ⟨y, hy, h_loc_14963, hyc⟩ := D.cur.galois_compatibility_1 0 hoff h_loc_2879 D.hi h_le_689 D.exp_factor_le_scale_sq (mem_of_coordinate_extension w.D N) hcard D.integer_index_set.X h_loc_20584
    (fun v => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) v) h_loc_15309 ∅ (by simp) (by simp)
  have weight_difference_bound : D.integer_index_set.D₁ ≤ D.integer_index_set.map_111 D.hi ∅ := by
    have hm : 0 ≤ D.hi * ∑ τ', weight_family_integral sc.n (D.integer_index_set.b (some (.inr D.integer_index_set.j), τ')) := by
      refine mul_nonneg hlt_200 (Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun m _ => ?_)
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
        div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.integer_index_set.b (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ) * min D.hi μ / μ) =
        D.integer_index_set.D₁ := by
      unfold NumberFieldScaleData.D₁ profile_comparison_1
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.integer_index_set.a (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.a (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ = 0
      · have : (D.integer_index_set.b (none, D.integer_index_set.τ) m μ : ℝ) - D.integer_index_set.b (some (.inr D.integer_index_set.j), D.integer_index_set.τ) m μ = 0 := by
          simp only [NumberFieldScaleData.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.exists_group_factorization m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    unfold NumberFieldScaleData.map_111
    rw [heq]
    simp
    linarith
  have hg0 : (weighted_incidence_operator (0 : 𝓞 L)).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two]
  have h_loc_20647 : (weighted_incidence_operator (0 : 𝓞 L)).map p.1.ι = projective_point_matrix (((0 : prime_field_alg_closure p.1.P)) : OnePoint (prime_field_alg_closure p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix]
  have hcon := (w.res p).matrix_action_weight_le_2 D.cur.D.exi_107 hg0 h_loc_20647 hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.integer_index_set.fin_100.toNNReal with h_arg_1638
  have ha0 : a ≠ 0 := by
    rw [h_arg_1638]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 h_le_7560).ne'
  have h_mem_925 : (a : ℝ) = D.cur.k * D.integer_index_set.fin_100 := by
    rw [h_arg_1638, NNReal.coe_mul, Real.coe_toNNReal _ h_le_7560.le]; simp
  set s : OnePoint (prime_field_alg_closure p.1.P) := D.field_range_le_of_ratios_generate w₀ with h_arg_4937
  have hlo_133 : ((w.res p).transcendental_parameter_1 D.cur.D.exi_107).exi_113 s = a • D.coordinate_derivation.exi_113 s := by
    rw [ResidueMeasureParameters.coordinate_derivation, (w.res p).normalized_fiber_eq_inv_smul, ← h_arg_1638, smul_inv_smul₀ ha0, (w.res p).fiber_eq_residue_pair_value]
  have h_loc_19040 := D.integral_coordinate_compatibility (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ h_ne_zero_1096 hpr x hx
  case hh =>
    have h1 := D.norm_embedding_le_mul_height_of_ne_zero w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h_le_5537 : 1 ≤ sc.T ^ 62 := one_le_pow₀ pol_110
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos adj_101]
      _ ≤ sc.T ^ 2 := by nlinarith
  set ControlledFiberMap : (w.A.res p.1.P).M.F := D.ControlledFiberMap D.integer_index_set.X with h_ne_zero_193
  have h_cont_93 : H D.integer_index_set.X ≤ sc.T := by
    rw [h_loc_20584.H, w.card_coordinate_extension_1, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.integer_index_set.index_bounds.2]
  have h_mem_1992 : isi_100 ControlledFiberMap ≤ √sc.T := by
    have h2 : isi_100 ControlledFiberMap ^ 2 = H D.integer_index_set.X := local_value_sq_eq h_loc_10267
    rw [← Real.sqrt_sq (MetricCone.matrix_norm_nonneg ControlledFiberMap)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact h_cont_93)
  have h_loc_10644 : D.hi.toNNReal • ControlledFiberMap = (w.res p).map_105 (D.hi.toNNReal • witt_lift_matrix_condition w.W D.integer_index_set.X) := by
    rw [(w.res p).map_to_residue_field_smul_2]
    have := residue_map_valuation_matrix w.toMaskedCoefficientBounds p h_loc_10267
    simp only [MaskedCoefficientBounds.map_105] at this
    rw [this]
  have hdy : dist ((w.res p).map_105 y) (D.hi.toNNReal • ControlledFiberMap) ≤ 3 := by
    rw [h_loc_10644]; exact le_trans ((w.res p).dist_residue_map_le_1 _ _) h_loc_14963
  set h_loc_20147 := D.coordinate_derivation.exi_113 s with h_mem_1235
  have h_le_3203 : matrix_family_bilinear_form h_loc_20147 ControlledFiberMap ≤ measure_parameter + √sc.T * D.residue_measure_scale := by
    have e1 := MetricCone.pairing_sub_le_dist_mul_norm ControlledFiberMap h_loc_20147 (w.map_105 p x)
    have e2 : isi_100 ControlledFiberMap * dist h_loc_20147 (w.map_105 p x) ≤ √sc.T * D.residue_measure_scale :=
      mul_le_mul h_mem_1992 h_loc_19040 dist_nonneg (Real.sqrt_nonneg _)
    rw [MetricCone.matrix_family_pairing_comm h_loc_20147 ControlledFiberMap]
    rw [MetricCone.matrix_family_pairing_comm] at hθ
    linarith
  set hh := (w.res p).transcendental_parameter_1 D.cur.D.exi_107 with h_loc_12741
  have hw : matrix_family_bilinear_form (hh.exi_113 s) ((w.res p).map_105 y) ≤
      D.hi * (a * (measure_parameter + √sc.T * D.residue_measure_scale)) + 3 * isi_100 hh := by
    have e1 := MetricCone.pairing_sub_le_dist_mul_norm (hh.exi_113 s) ((w.res p).map_105 y) (D.hi.toNNReal • ControlledFiberMap)
    have e2 : isi_100 (hh.exi_113 s) * dist ((w.res p).map_105 y) (D.hi.toNNReal • ControlledFiberMap) ≤ isi_100 hh * 3 := by
      rw [weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1]; exact mul_le_mul_of_nonneg_left hdy (MetricCone.matrix_norm_nonneg _)
    have spe_100 : matrix_family_bilinear_form (hh.exi_113 s) (D.hi.toNNReal • ControlledFiberMap) = D.hi * (a * matrix_family_bilinear_form h_loc_20147 ControlledFiberMap) := by
      rw [MetricCone.matrix_family_bilinear_form_smul_right, hlo_133, MetricCone.bilinear_form_smul_left, Real.coe_toNNReal _ hlt_200]
    have finite_prime_condition_of_max_valuation_diff : D.hi * (a * matrix_family_bilinear_form h_loc_20147 ControlledFiberMap) ≤ D.hi * (a * (measure_parameter + √sc.T * D.residue_measure_scale)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_3203 a.2) hlt_200
    linarith
  have h0 : D.cur.D.exi_107.coefficient_bound_of_algebraic_independence - 3 * D.cur.err ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) ((1 : ℝ≥0) • (w.res p).map_105 y) hh +
        (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) q := by
    rw [one_smul]
    have con_105 := D.cur.index_le_of_coeff_not_dvd
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ D.cur.k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left weight_difference_bound matrix_comparison_of_local_data
    linarith
  have eva_108 : ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have con_105 : hh.coefficient_bound_of_algebraic_independence + ((w.res p).valuation_neighborhood_condition D.cur.D.exi_107 ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) q +
      (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q) ≤ D.cur.D.exi_107.coefficient_bound_of_algebraic_independence + 3 * D.cur.err := by
    have hb := (w.res p).neighborhood_le_coefficient_bound D.cur.D.exi_107 {((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair eva_108] at hb
    linarith [D.cur.error_bound_nonneg]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have h_loc_3471 := com_125.Field.subspace_bound_condition.projective_pairing_bound (K := prime_field_alg_closure p.1.P) (p.1.P : ℕ) s 1 (hb := hh) ((w.res p).coefficient_bound_le_restrict _).1
    h0 hw con_105 le_rfl
  have hH : 3 * isi_100 hh ≤ D.cur.err := by
    rw [h_loc_12741, (w.res p).pair_local_tests D.cur.D.exi_107 (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.card_transporter_mul_card_le
  have hfin := polynomial_scale_error_bound hT h_ne_zero_1056 (a := D.cur.k * D.integer_index_set.fin_100) (mul_le_mul hk h_measurable_7 h_ne_zero_1056.le (Nat.cast_nonneg _))
    D.exp_factor_le_scale_sq hθ₀ D.cur.error_bound_nonneg D.cur.valuation_derivation_change_le hH
  rw [h_mem_925] at h_loc_3471
  simp only [ResidueMeasureParameters.residue_measure_scale, NNReal.coe_one, one_mul] at h_loc_3471
  unfold ResidueMeasureParameters.measure_scale_4
  linarith [h_loc_3471, hfin]

theorem integer_index_ratio_bound {measure_scale_4 : ℝ}
    (hOr : ∀ q, 2 * ultrascale_ball_index sc g ≤ q → (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q ≤ measure_scale_4)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.measure_constant_1 - D.o - measure_scale_4 / (D.cur.k * D.integer_index_set.fin_100) ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • D.ControlledFiberMap D.Y) D.coordinate_derivation :=
  com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_1.single_depth_estimate_le_infty D hOr t ht

theorem swap_integer_indices {measure_scale_4 : ℝ}
    (hOr : ∀ q, 2 * ultrascale_ball_index sc g ≤ q → (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q ≤ measure_scale_4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ))
      D.integer_index_set.V x) :
    dist (D.coordinate_derivation.exi_113 OnePoint.infty) (w.map_105 p x) ≤ D.residue_measure_scale + √(2 * measure_scale_4 / D.cur.k) / D.integer_index_set.fin_100 :=
  com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticDensity_1.valuation_bound_after_index_swap D hOr x hx

theorem swapped_index_neighborhood_estimate {measure_scale_4 : ℝ}
    (hOr : ∀ q, 2 * ultrascale_ball_index sc g ≤ q → (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q ≤ measure_scale_4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ))
      D.integer_index_set.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.integer_index_set.fin_100) :
    t * isi_100 (w.map_105 p x) ^ 2 - t * (isi_100 (w.map_105 p x) + 1) * sc.T ^ (-8 : ℤ) - t * measure_scale_4 / (D.cur.k * D.integer_index_set.fin_100 ^ 2) ≤
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • w.map_105 p x) D.coordinate_derivation :=
  com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldIntegration_4.residue_swap_neighborhood_estimate D hOr x hx t ht

end ResidueMeasureParameters

end com_125.Field.Quantitative_1.subspace_bound_condition
