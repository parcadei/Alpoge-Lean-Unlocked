module

public import P.WeightSequenceData_M83083
public import P.IndependentPairApproximation_M55734
public import P.ValuationMatrixLeSqrt_M33990
public import P.DistSumLeSumDist_M63940
public import P.FieldTowerDerivationPropertyOfUniformi_M38292
public import P.DistNormalizeLeOfZero_M88122
public import P.Place_M18843
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem adjoint_residual_estimate (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData) (o : characteristic_locus) :
    E.w.conjugate_integer_family 1 (F.X.X 0) o = 1 * E.w.conjugate_integer_family 1 F.X.indexed_characteristic_locus o + (F.S.Ω : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (F.X.V o) := by
  have com_102 : ∀ c, (((F.X.X 0 o c).val : ℕ) : ℤ) =
      (F.S.Ω : ℤ) * ((F.X.V o c).val : ℤ) + ((F.X.indexed_characteristic_locus o c).val : ℤ) := by
    intro c
    have h_loc_23015 : (F.X.indexed_characteristic_locus o c).val < F.S.Ω := ZMod.val_lt _
    have hV : (F.X.V o c).val < F.S.weighted_residue_transform := ZMod.val_lt _
    have hlt : F.S.Ω * (F.X.V o c).val + (F.X.indexed_characteristic_locus o c).val < F.S.N 0 := by
      rw [Local_1.ResidueConfigurations_1.rational_scale_bound.count_zero_eq]
      nlinarith
    have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.indexed_characteristic_locus o c).val : ℕ) : ZMod (F.S.N 0)) := by
      simp [Local_1.ResidueConfigurations_1.invariant_pair_family.X, Local_1.ResidueConfigurations_1.invariant_pair_family.level_integer_value, Local_1.ResidueConfigurations_1.invariant_pair_family.T,
        Local_1.ResidueConfigurations_1.root_weight_of_positive_form]
    rw [hX, ZMod.val_natCast_of_lt hlt]
    push_cast
    ring
  show (∑ c, (((F.X.X 0 o c).val : ℕ) : ℤ) • E.w.is_transcendence_basis_sum_elim 1 c) =
    1 * (∑ c, (((F.X.indexed_characteristic_locus o c).val : ℕ) : ℤ) • E.w.is_transcendence_basis_sum_elim 1 c) +
      (F.S.Ω : 𝓞 L) * ∑ c, (((F.X.V o c).val : ℕ) : ℤ) • E.w.is_transcendence_basis_sum_elim 1 c
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [com_102 c]
  simp only [add_smul, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  ring

theorem coordinate_pairing_upper_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ≤
        E.S.b (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, k + 5, fun E hE F _ => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have h_loc_572 : siegel_uniformization_1 (exi_114 F.X.indexed_characteristic_locus F.X.V) := by
    let f : mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+ mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact siegel_uniformization_1.comp F.X.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hf)
  have h_loc_23015 : siegel_uniformization_1 F.X.indexed_characteristic_locus := (uniform_pair_iff.mp h_loc_572).1
  have hV : siegel_uniformization_1 F.X.V := (uniform_pair_iff.mp h_loc_572).2.1
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+
        mem_of_coordinate_extension E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact siegel_uniformization_1.comp h (prime_condition_of_surjective g hg)
  have h_loc_13485 := F.exists_uniform_encoding_bounds.2.2.2.2
  have h_loc_21650 := F.local_conditions.2.2.2.2
  have h_loc_15000 : (Fintype.card E.w.D : ℝ) * Real.log F.S.weighted_residue_transform ≤ E.sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h_loc_13485.2
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    rw [Local_1.ResidueConfigurations_1.rational_scale_bound.count_zero_eq]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have analytic_polynomial_condition_94 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    nlinarith
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_loc_14658 : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hpr : thi_100 (fun o => E.w.conjugate_integer_family 1 (F.X.X 0) o ≠
      1 * E.w.conjugate_integer_family 1 F.X.indexed_characteristic_locus o + (F.S.Ω : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (F.X.V o)) ≤ E.sc.τ / 8 := by
    have h0 : (fun o => E.w.conjugate_integer_family 1 (F.X.X 0) o ≠
        1 * E.w.conjugate_integer_family 1 F.X.indexed_characteristic_locus o + (F.S.Ω : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (F.X.V o)) = fun _ => False :=
      funext fun o => by rw [adjoint_residual_estimate E F o]; simp
    rw [h0]
    have hp0 : thi_100 (fun _ : characteristic_locus => False) = 0 := by simp [thi_100]
    rw [hp0]
    exact div_nonneg E.sc.tau_pos.le (by norm_num)
  have hd : dist (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) ≤ E.sc.e * E.sc.T ^ 2 :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.independent_pair_approximation E.ℛ hc1 h_loc_14658 h_loc_21650 h_loc_13485 h_loc_572 h_loc_24386 analytic_polynomial_condition_94 1 (Or.inl rfl)
      (fun v => (F.S.Ω : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) v) hpr
  have hvol : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties F.lagrange_numerator F.lagrange_numerator).2.1
  have hlip := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V)).2.2.2.2
    (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ProjectiveKobayashiChain.o hvol E.S.exists_alg_closed_valuation_extension.map_origin_eq_zero
  rw [E.S.exists_alg_closed_valuation_extension.base_value_eq_zero, E.S.exists_alg_closed_valuation_extension.base_value_eq_zero, sub_self, sub_zero] at hlip
  have hno : dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ProjectiveKobayashiChain.o ≤ isi_100 F.lagrange_numerator := by
    have h1 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties F.lagrange_numerator 0).1
    rw [E.S.exists_alg_closed_valuation_extension.valuation_transform_zero] at h1
    exact h1.trans (Mri_100.dist_normalize_le_of_zero E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _ _)
  have h_mem_2130 := Mri_100.dist_normalize_le_of_zero E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V)
  have key : E.S.exists_alg_closed_valuation_extension.b (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) -
      E.S.exists_alg_closed_valuation_extension.b (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ≤
      dist (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) * isi_100 F.lagrange_numerator :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul h_mem_2130 hno dist_nonneg (dist_nonneg.trans h_mem_2130)))
  have h_le_6533 : 0 ≤ F.σ 0 := by
    have h := F.scale_witness (Nat.zero_le F.r)
    rw [F.finite_matrix_identity_3 F.r le_rfl] at h
    exact h
  have h_loc_17884 : ∀ j, isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus)) ≤ √E.sc.T := fun j =>
    com_125.Field.Quantitative_1.GaloisExtension_5.valuation_matrix_le_sqrt E.w h_loc_23015
      (fun x => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x)) h_loc_21650.2
  have hPi : isi_100 (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) ≤ F.σ 0 * √E.sc.T := by
    unfold BlowupSequenceOpenCover.scaled_coordinate_measure
    refine (com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasure_13.size_sum_le_sum_size _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.finite_matrix_identity_3 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, isi_100 ((F.σ j - F.σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * √E.sc.T := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.scale_witness (Nat.le_succ j))
          rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_loc_17884 j) hdj
      _ = F.σ 0 * √E.sc.T := by rw [← Finset.sum_mul, hsum]
  have hsq : √E.sc.T ≤ E.sc.T := by
    calc √E.sc.T ≤ √(E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq adj_101.le
  have h_le_5221 : isi_100 F.lagrange_numerator ≤ 2 * (E.g.β * E.Z) * E.sc.T := by
    have hVn : isi_100 (witt_lift_matrix_condition E.w.W F.X.V) ≤ √E.sc.T := com_125.Field.Quantitative_1.GaloisExtension_5.valuation_matrix_le_sqrt E.w hV id h_loc_15000
    have h1 : isi_100 F.lagrange_numerator ≤ isi_100 (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) + isi_100 ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.V) :=
      Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.uniformization_weighted_bound (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.V)
    rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ h_le_6533] at h1
    have h_loc_8049 := F.sigma_le_beta_mul_z 0
    have h_loc_23778 := Real.sqrt_nonneg E.sc.T
    nlinarith [mul_le_mul_of_nonneg_left hVn h_le_6533, mul_le_mul_of_nonneg_right h_loc_8049 h_loc_23778,
      mul_le_mul_of_nonneg_left hsq (mul_nonneg h_ne_zero_1056.le h_diff.le)]
  have he : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
    le_trans E.log_terms_le_fractional_powers.1.1.1 (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hcR))
  have h_loc_6344 : E.sc.e * E.sc.T ^ (k + 5) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg adj_101.le (k + 5))
    rwa [inv_mul_cancel₀ (pow_pos adj_101 _).ne'] at h
  have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
  have h_le_3225 : 0 < E.Z ^ k := pow_pos h_diff k
  have h_le_6517 : E.Z ^ k * E.Z ≤ E.sc.T := by
    calc E.Z ^ k * E.Z = E.Z ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ E.Z ^ (k + 5) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      _ ≤ E.sc.T := hZT
  have continuous_matrix_eq_2 : 2 * E.sc.T ^ 4 ≤ E.sc.T ^ (k + 5) := by
    calc 2 * E.sc.T ^ 4 ≤ E.sc.T * E.sc.T ^ 4 := by nlinarith [pow_pos adj_101 4, E.sc.hundred_le_thirtieth_power]
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ (k + 5) := pow_le_pow_right₀ pol_110 (by omega)
  have height_bound_prod : dist (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) * isi_100 F.lagrange_numerator ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    have h1 : dist (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) * isi_100 F.lagrange_numerator ≤
        (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) :=
      mul_le_mul hd h_le_5221 (matrix_norm_nonneg _) (mul_nonneg he0 (sq_nonneg _))
    have h3 : 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 1 := by
      calc 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 2 * E.sc.T ^ 3 * E.sc.e * E.sc.T :=
            mul_le_mul_of_nonneg_left h_le_6517 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg adj_101.le 3)) he0)
        _ = E.sc.e * (2 * E.sc.T ^ 4) := by ring
        _ ≤ E.sc.e * E.sc.T ^ (k + 5) := mul_le_mul_of_nonneg_left continuous_matrix_eq_2 he0
        _ ≤ 1 := h_loc_6344
    have h2 : (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k ≤ E.g.β := by
      calc (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k
          = E.g.β * (2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z)) := by ring
        _ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left h3 h_ne_zero_1056.le
        _ = E.g.β := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ h_le_3225]
    exact (mul_le_mul_of_nonneg_right h1 h_le_3225.le).trans h2
  show E.S.exists_alg_closed_valuation_extension.b (F.B ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ≤
    E.S.exists_alg_closed_valuation_extension.b (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) + E.g.β * (E.Z ^ k)⁻¹
  linarith [key, height_bound_prod]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6

end
