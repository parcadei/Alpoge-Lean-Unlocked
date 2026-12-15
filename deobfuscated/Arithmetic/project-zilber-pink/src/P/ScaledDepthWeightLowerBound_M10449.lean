module
public import P.FieldRangeLeOfRatiosGenerate_M87003
public import P.ExistsUniformArithmeticBound_M87732
public import P.FiniteGaloisFamilyEstimate_M57108
public import P.ResidueMapValuationMatrix_M34458
public import P.SiegelUniformizationCoordinateRelation_M64342
public import P.IntegrableCompStep_M80470
public import P.MapToResidueFieldSmul_M56492
public import P.ResidueMapPreservesInvariants_M93060
public import P.BoundedFiltrationResidueDistance_M47964
public import P.MatrixFamilyPairingComm_M50574
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Data_1

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (D : Data_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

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
    (hOr : (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 x (2 * ultrascale_ball_index sc g) ≤ g.β ^ 2 * sc.T ^ 40)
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
  have hw : dist (D.lo.toNNReal • D.ControlledFiberMap Z) ((w.res p).map_105 y) ≤ 3 := by
    have hF : D.ControlledFiberMap Z = (w.res p).map_105 (witt_lift_matrix_condition w.W Z) := (residue_map_valuation_matrix w.toMaskedCoefficientBounds p int_109).symm
    rw [hF, ← GradedCoefficientSystem.map_to_residue_field_smul_2]
    exact ((w.res p).dist_residue_map_le_1 _ _).trans (by rw [dist_comm]; exact hdy)
  have ind_103 := GradedCoefficientSystem.bounded_filtration_residue_distance (Z := w.res p) D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal hg₀ hgx hy hw
    (le_refl (2 * ultrascale_ball_index sc g)) hOr
  have h_loc_6109 : 6 * isi_100 ((w.res p).transcendental_parameter_1 D.cur.D.exi_107) ≤ 2 * D.cur.err := by
    rw [(w.res p).pair_local_tests D.cur.D.exi_107 (p := ((0 : L), (1 : L))) (by simp)]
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
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [Data_1.o, zpow_neg]]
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
  have hE : 0 ≤ D.o := by simp only [Data_1.o]; have := g.beta_condition; positivity
  have hm := mul_le_mul_of_nonneg_left h_loc_3471 hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have spe_100 : s * D.o ≤ D.o := mul_le_of_le_one_left hE h_ne_zero_630
  have finite_prime_condition_of_max_valuation_diff : (1 - (s : ℝ)) * 0 + s * TranscendentalParameter.estimate_of_single_depth_weight x (lo' • D.ControlledFiberMap Z) D.coordinate_derivation = s * TranscendentalParameter.estimate_of_single_depth_weight x (lo' • D.ControlledFiberMap Z) D.coordinate_derivation := by ring
  rw [finite_prime_condition_of_max_valuation_diff] at hcc
  linarith

theorem controlled_fiber_estimate (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.mem_span_variables_of_constant_coeff_zero - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight (D.field_range_le_of_ratios_generate v) (t • D.ControlledFiberMap fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o)) D.coordinate_derivation := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.quadratic_le_constant
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, -, h_loc_22088, -⟩ := D.log_terms_le_fractional_powers.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_le_1780 : 1 ≤ D.lo := h_le_1699.trans D.lower_scale_ge
  have h_le_3419 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.exp_factor_le_scale_sq
  have h_loc_3583 : observable_relation (w.conjugate_integer_family 1 (D.integer_index_set.U (.inr D.integer_index_set.j))) D.integer_index_set.T₁ := fun o o' h => by
    simp only [FlatUltrafilterModel.conjugate_integer_family]; rw [D.integer_index_set.random_variable_refl D.integer_index_set.j o o' h]
  obtain ⟨h_arg_11388, _, _, automorphic_norm_condition_holds⟩ := MeasureScaleEstimates.siegel_uniformization_coordinate_relation w p D.integer_index_set.X D.integer_index_set.T₀ D.integer_index_set.T₁ D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable D.integer_index_set.index_bounds.2
    D.integer_index_set.mem_family D.integer_index_set.local_condition_1 (w.conjugate_integer_family 1 (D.integer_index_set.U (.inr D.integer_index_set.j))) h_loc_3583
  have h_loc_8499 : siegel_uniformization_1 (fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o)) := (automorphic_norm_condition_holds (D.ul v)).1
  have hcard : (Fintype.card (mem_of_coordinate_extension w.D N × h_arg_11094) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_loc_1758 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos lie_103 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.integer_index_set.index_bounds.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_loc_1758 D.integer_index_set.mem_family (by positivity) (Real.exp_pos _).le
  have exh_100 := log_one_add_le_square hT (NumberField.house_nonneg _) (D.norm_embedding_le_mul_height_of_ne_zero v)
  have hκ : thi_100 (fun o => (fun z : mem_of_coordinate_extension w.D N × h_arg_11094 => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z.1) (D.complex_vector_action v o, D.integer_index_set.T₀ o) ≠
      D.integer_index_set.V none o + D.ul v * D.integer_index_set.V (some (.inr D.integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := GaloisConjugate_1.exists_uniform_arithmetic_bound D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      observable_relation (D.integer_index_set.U γ) fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.integer_index_set.initial_bound_eq a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_loc_14963, hyc⟩ := D.cur.galois_compatibility_1 (D.ul v) (D.off v) exh_100 D.lo h_le_1780 h_le_3419 (mem_of_coordinate_extension w.D N × h_arg_11094) hcard
    _ h_loc_8499 (fun z => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [FieldCounting.integer_index_weight_bound D] at hyc
  have hg₀ : (weighted_incidence_operator (D.integer_index_set.τ • D.ul v)).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two_of]
  have hgx : (weighted_incidence_operator (D.integer_index_set.τ • D.ul v)).map p.1.ι = projective_point_matrix (D.field_range_le_of_ratios_generate v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix, Data_1.field_range_le_of_ratios_generate]
  exact D.integral_filtration_estimate (D.field_range_le_of_ratios_generate v) _ hg₀ hgx _ h_loc_8499.1 D.mem_span_variables_of_constant_coeff_zero y hyI h_loc_14963 hyc (D.ord v _) t ht

theorem scaled_depth_weight_lower_bound (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.measure_constant_1 - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (t • D.ControlledFiberMap D.integer_index_set.X) D.coordinate_derivation := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.quadratic_le_constant
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, -, h_loc_22088, -⟩ := D.log_terms_le_fractional_powers.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_le_1780 : 1 ≤ D.lo := h_le_1699.trans D.lower_scale_ge
  have h_le_3419 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.exp_factor_le_scale_sq
  obtain ⟨hX, -, -⟩ := uniform_pair_iff.1 D.integer_index_set.eventually_norm_sub_fderiv_le_second_variable
  have hcard : (Fintype.card (mem_of_coordinate_extension w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_loc_1758 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos lie_103 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.integer_index_set.index_bounds.2
    exact h_loc_1758.trans (Real.exp_le_exp.2 (by linarith))
  have exh_100 := log_one_add_le_square hT (NumberField.house_nonneg _) (D.norm_embedding_le_mul_height_of_ne_zero D.c₀)
  have hκ : thi_100 (fun o => (fun z : mem_of_coordinate_extension w.D N => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z) (D.integer_index_set.X o) ≠
      D.integer_index_set.V none o + D.ul D.c₀ * D.integer_index_set.V (some (.inr D.integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [ResidueSums.measure_eq_zero_of_forall_not_1 (fun o h => h (by simp [D.vanishes_at_base, NumberFieldScaleData.V, FlatUltrafilterModel.conjugate_integer_family]))]
    positivity
  obtain ⟨y, hyI, h_loc_14963, hyc⟩ := D.cur.galois_compatibility_1 (D.ul D.c₀) (D.off D.c₀) exh_100 D.lo h_le_1780 h_le_3419 (mem_of_coordinate_extension w.D N) hcard
    D.integer_index_set.X hX (fun z => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z) hκ ∅ (by simp) (by simp)
  rw [FieldCounting.filtration_empty D] at hyc
  have exists_ad_nilpotent_eigenvector_of_row_pairings : D.field_range_le_of_ratios_generate D.c₀ = ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by simp [Data_1.field_range_le_of_ratios_generate, D.vanishes_at_base]
  have hg₀ : (weighted_incidence_operator (D.integer_index_set.τ • D.ul D.c₀)).det = 1 := by simp [weighted_incidence_operator, Matrix.det_fin_two_of]
  have hgx : (weighted_incidence_operator (D.integer_index_set.τ • D.ul D.c₀)).map p.1.ι = projective_point_matrix ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]; ext i j; fin_cases i <;> fin_cases j <;> simp [weighted_incidence_operator, projective_point_matrix, Data_1.field_range_le_of_ratios_generate]
  have hOr : (w.res p).valuation_neighborhood_condition D.cur.D.exi_107 (D.field_range_le_of_ratios_generate D.c₀) (2 * ultrascale_ball_index sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at hOr
  exact D.integral_filtration_estimate _ _ hg₀ hgx D.integer_index_set.X hX.1 D.measure_constant_1 y hyI h_loc_14963 hyc hOr t ht

end Data_1

end com_125.Field.Quantitative_1.subspace_bound_condition.IntegerRingMeasures
