module

public import P.MulVecEqDerivativeSum_M49084
public import P.UniformizationOfEncodingBounds_M69489
public import P.WeightSequenceBounds_M17198
public import P.UniformizationOfBasisImages_M24216

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem projection_sum_character (E : BlowupSequenceOpenCover L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem integral_test_sum_le (E : BlowupSequenceOpenCover L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  have height_bound_scaled_monomial : ∀ x y : E.w.W.M.F, isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
    intro x y
    have h := norm_add_sq_1 x y
    have hi := (abs_le.mp (abs_bilinear_form_le_1 x y)).2
    nlinarith [matrix_norm_nonneg (x ⊞₂ y), matrix_norm_nonneg x, matrix_norm_nonneg y]
  have key : ∀ l : List E.w.W.M.F, isi_100 (l.foldr (· ⊞₂ ·) 0) ≤ (l.map isi_100).sum := by
    intro l
    induction l with
    | nil => simp [prime_local_map_zero]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (height_bound_scaled_monomial _ _).trans (by linarith)
  unfold prime_power_fiber_scaling_finset_sum
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem power_basis_different_estimate (E : BlowupSequenceOpenCover L) {m q : ℕ} [NeZero q] {a : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : galois_weight_type.power_series_evaluation_condition E.g m a) (hq : SmallRangeSequence E.w E.sc m q) (hX : siegel_uniformization_1 X) :
    (E.ℛ.pow_100 a q X).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem log_modulus_le_of_differential_data (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h : E.RelativeDifferentialPointData m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_11658 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have h_loc_3635 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.preserves_product_and_polynomial := by exact_mod_cast E.first_index_le
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.relation_term_weight, E.canonical_order_change_frame]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.inv_sq_pos.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_le_pow_mul_exp
  have h_le_3273 : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have h_le_4649 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.five_le_of_matrix_bound; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ h_le_4649
        _ ≤ E.top := h'
    · exact h'.le
  have h_monic_15 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_le_3273
    simpa [BlowupSequenceOpenCover.top, BlowupSequenceOpenCover.P] using h0
  have h2 := Real.log_le_log h_monic_15 h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_loc_9480 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_loc_11775 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 h_loc_11775 h_loc_9480 (by positivity)

theorem affine_chart_of_stalk_condition (hH : Quantitative_1.galois_field_measure_condition L) : ∃ κ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    F.B.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 F.B ≤ E.Z ^ κ ∧ (u₀ F).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (u₀ F) ≤ E.Z ^ κ ∧
      (coordinate_image F).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (coordinate_image F) ≤ E.Z ^ κ := by
  obtain ⟨c₁, hc₁⟩ := exists_uniform_different_bound_1 (L := L)
  obtain ⟨c₂, hc₂⟩ := exists_uniform_index_card_bound (L := L) 1
  refine ⟨8, c₁ + c₂, fun E hE F => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hm1 : 1 ≤ F.m' := F.one_le_m.trans F.nat_abs_le_level_bound
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.index_le_scale
  have hfr : siegel_uniformization_1 (exi_114 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    Local_1.ResidueConfigurations_1.Frame.uniformization_of_basis_images F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := uniform_pair_iff.1 hfr
  have hX' : ∀ j : Fin F.S.r, siegel_uniformization_1 (F.X.X' j) := fun j => (joint_iff_marginals_and_independence.1 hXs).1 j
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h0 := Local_1.ResidueConfigurations_1.Frame.uniformization_of_basis_images F.X 0 (Nat.zero_le _)
    exact (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right h0))).1 ⟨0, by omega⟩
  have h_diff_52 : ∀ j : Fin F.S.r, siegel_uniformization_1 (IntegralMatrixRealization F j) := by
    intro j
    have hij : Ari_102.PrimeLocalAnalysis.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (Ari_102.PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate (hX' j) hij
      fun u => Equiv.subRight (Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (u j))).1
  have hadm : ∀ j : Fin F.S.r, SmallRangeSequence E.w E.sc F.m' (F.S.N j) := fun j =>
    F.adm j (by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact power_basis_different_estimate E F.exists_uniform_encoding_bounds.1 F.exists_uniform_encoding_bounds.2.1 F.exists_uniform_encoding_bounds.2.2.2.1 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386
  · have h : isi_100 F.B ^ 2 ≤ E.Z ^ 2 :=
      hc₁ E (hE.mono (by omega)) F.m (F.S.N 0) (E.frame_vanishing_and_independence F.v) (F.X.X 0) F.exists_uniform_encoding_bounds h_loc_24386
    have hle : isi_100 F.B ≤ E.Z := (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by linarith) (by norm_num)).1 h
    exact hle.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
  · show (prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => E.ℛ.pow_100 (F.e j) (F.S.N j) (F.X.X' j)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [projection_sum_character E]
    exact Finset.sum_eq_zero fun j _ =>
      power_basis_different_estimate E hm1 F.index_le_scale_size (PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j) (hadm j) (hX' j)
  · have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ 1 := by
      rw [Fintype.card_fin, pow_one]; exact h_linIndep_34
    have h := hc₂ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
      (fun j => F.X.X' j) hcard
      (fun j => ⟨hm1, F.index_le_scale_size, F.index_le_scale, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j, hadm j⟩) hX'
    exact h.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))
  · show ((E.A)⁻¹ • weight_sequence_function F).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.residue_weight_eq_succ]
    have h0 : (weight_sequence_function F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      unfold weight_sequence_function
      rw [projection_sum_character E]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hm : (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local (h_diff_52 j).1)).1
      rw [Mri_100.residue_weight_eq_succ, hm, mul_zero]
    rw [h0, mul_zero]
  · show isi_100 ((E.A)⁻¹ • weight_sequence_function F) ≤ E.Z ^ 8
    rw [gauss_valuation_smul]
    have h_loc_1851 : 0 < E.g.β * E.Z := mul_pos E.g.beta_condition (by linarith)
    have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ h_loc_1851.le
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
        one_add_mul_le_pow (by norm_num) _
      have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound
      have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
        pow_le_pow_left₀ (by norm_num) hP _
      have h3 := E.pow_le
      norm_num at h1
      linarith
    have h_le_210 : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ map_zeta_ratio
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right int_109 (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    have hF : ∀ j : Fin F.S.r, isi_100 (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) ≤ E.Z ^ 4 := by
      intro j
      have h1 := size_sq_eq_log_card E (IntegralMatrixRealization F j) (h_diff_52 j)
      have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
      have exh_100 := log_modulus_le_of_differential_data E (F.side j hj) hN1
      have hc : (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
        simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
      have hlo_200 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have h2 : isi_100 (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
        rw [h1, hc, Real.log_pow]
        calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
              mul_le_mul hd exh_100 hlo_200 (by linarith)
          _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
          _ = (E.Z ^ 4) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) (by norm_num)).1 h2
    have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
      rw [Real.coe_toNNReal']; exact max_le (F.sigma_le_beta_mul_z j) h_loc_1851.le
    have hT : isi_100 (weight_sequence_function F) ≤ F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by
      unfold weight_sequence_function
      refine (integral_test_sum_le E _ _).trans ?_
      calc ∑ j : Fin F.S.r, isi_100 ((F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) ≤
            ∑ _j : Fin F.S.r, E.g.β * E.Z * E.Z ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [gauss_valuation_smul]
            exact mul_le_mul (hσ j) (hF j) (matrix_norm_nonneg _) h_loc_1851.le
        _ = F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by simp
    rw [NNReal.coe_inv, hA]
    calc (E.g.β * E.Z)⁻¹ * isi_100 (weight_sequence_function F) ≤ (E.g.β * E.Z)⁻¹ * (F.S.r * (E.g.β * E.Z * E.Z ^ 4)) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 h_loc_1851.le)
      _ = F.S.r * E.Z ^ 4 * ((E.g.β * E.Z)⁻¹ * (E.g.β * E.Z)) := by ring
      _ = F.S.r * E.Z ^ 4 := by rw [inv_mul_cancel₀ h_loc_1851.ne', mul_one]
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right h_linIndep_34 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7

end
