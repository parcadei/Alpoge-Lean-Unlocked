module

public import P.InjectiveShiftEstimate_M41542
public import P.CubicSplittingHeightData_M17872
public import P.RationalMatrixAlgebraConditions_M91135
public import P.CombineResidueCoordinatesSpec_M58629
public import P.ExistsEndpointScaleExponent_M69843
public import P.EndpointResidueSequenceBound_M02530
public import P.BoxTransformInjective_M08062
public import P.FrameMatrixCongr_M62203
public import P.UpInjective_M45275
public import P.ResidueConditionMono_M52460
public import P.CubicHeightEstimate_M12678
public import P.FiniteIndexBoundsMono_M22007
public import P.ValuationDataSum_M28683
public import P.BoundedParameterSetAtZero_M54249
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.FiberConstantEqSqrt_M11857
public import P.DistNormalizeLeOfZero_M88122
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183
public import P.BoundedParameterSetOfLoc_M68071
public import P.FieldTowerDerivationPropertyOfUniformi_M38292
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Mes_100

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem le_sqrt_sq (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero'.mpr h.le]
    nlinarith

theorem le_sqrt_add_of_sq_le {x z r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ 2 ≤ z + r ^ 2) :
    x ≤ Real.sqrt z + r := by
  have h0 := Real.sqrt_nonneg z
  have h1 := le_sqrt_sq z
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (add_nonneg h0 hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0 hr])

theorem sqrt_le_add_of_le_sq_add_sq {x y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (h : x ≤ y ^ 2 + r ^ 2) :
    Real.sqrt x ≤ y + r := by
  rw [← Real.sqrt_sq (add_nonneg hy hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hy hr])

theorem siz_101 {w : com_125.FlatUltrafilterModel} (x y : w.A.M.F) : isi_100 x ≤ isi_100 y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0, dist_comm x y]

theorem witt_complexity_mono_2 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R o o' : ℝ} (h : wit_102 y R o)
    (ho : o ≤ o') : wit_102 y R o' := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

theorem residue_moment_family_bound_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {auxiliary_matrix_minor : σ → ℕ} [∀ α, NeZero (auxiliary_matrix_minor α)] {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, ResidueCellEstimate w sc (auxiliary_matrix_minor α) (p' α)}
    (hζ : ∀ α, ResidueMomentBounds (ζ α)) {E : characteristic_locus → ∀ α, ZMod (auxiliary_matrix_minor α)} (hE : siegel_uniformization_1 E) :
    |isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y E) ^ 2 - ∑ α, profile_comparison sc.n (p' α) (p' α)| ≤
      Fintype.card σ * (1 / sc.T) := by
  have hDs := (joint_iff_marginals_and_independence (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ parameter_fiber_set w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toInv_100.fix _ (hDs.1 α), (ζ α).toInv_100.mean _ (hDs.1 α)⟩
  have hZ2 : isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y E) ^ 2 = ∑ α, isi_100 ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact FiniteMeasureSum_3.joint_fiber_pairing hDs.2 mZ mZ
  rw [hZ2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => (hζ α).norm_sq_eq_step_sum _ (hDs.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem coordinate_scale_le_twice {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {a : ℕ} (ha : a ≤ 2) (q : σ → ℕ) (α : σ) : e.skew_adjoint_of_hermitian_contraction a q α ≤ 2 * q α := by
  unfold endpoint_order_condition.skew_adjoint_of_hermitian_contraction
  split
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · omega

theorem twice_card_places_le {σ Pl h_arg_11590 : Type} [Fintype σ] [Fintype Pl] (e : endpoint_order_condition Pl h_arg_11590 σ) :
    2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
  have h := Fintype.card_le_of_injective (fun p : Pl × Fin 2 => e (Sum.inl p))
    (fun p p' h => Sum.inl_injective (e.injective h))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have h' : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
  exact_mod_cast h'

theorem inverse_sqrt_le_scale_error {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_20097 : (10 : ℝ) ^ 8 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_loc_18083 : (100 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h' : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 8) = (100 : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h']
    exact Real.rpow_le_rpow (by positivity) h_loc_20097 (by norm_num)
  have hsplit : sc.T ^ (-(1 / 4 : ℝ)) = sc.T ^ (1 / 4 : ℝ) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add adj_101]
    norm_num
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : sc.T ^ (-(1 / 4 : ℝ)) ≤ o₁ sc := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hpos : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

theorem log_scale_le_twice_sqrt {J ϖ : ℝ} (blo_104 : 4 ≤ J) (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_ne_zero_1094 : 0 ≤ ϖ) :
    ϖ ≤ 2 * Real.sqrt ϖ := by
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < J)
  have h1 : ϖ ^ 2 ≤ 10 := by
    rw [hϖ, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : ϖ ≤ 4 := by nlinarith
  have hs := Real.sq_sqrt h_ne_zero_1094
  have hs0 := Real.sqrt_nonneg ϖ
  have det_eq_weight_two_minor : Real.sqrt ϖ ≤ 2 := by nlinarith
  nlinarith

theorem sqrt_le_self_of_one_le_1 {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hx
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

theorem endpoint_family_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {σ Pl h_arg_11590 : Type} [Fintype σ]
    [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {D R o ε hle_112 : ℝ} (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (ht : sc.T ≤ (t : ℝ))
    (h_loc_21332 : (1 : ℝ) ≤ Fintype.card σ) (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hδr : hle_112 ≤ (sc.T)⁻¹)
    (s : RationalBoxApproximation w sc h η (root_certificate_family A f) q D R o ε) (X₀ : characteristic_locus → Box q) (h_le_5730 : siegel_uniformization_1 X₀) (dou_100 : Fin k → w.A.M.F)
    (h_diff_64 : ∀ v, dist (dou_100 v) (t • (e.int_100 (ν v) s.y).Y X₀) ≤ t * (o + 3 * hle_112) + 4) (v : Fin k) :
    isi_100 (dou_100 v) ≤ t * (Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) +
      (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)) := by
  have hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hH.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have exc_101 : (0 : ℝ) < t := by linarith
  have h_mem_1607 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_loc_21332
  have h_loc_5914 : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with det_eq_weight_two_minor
  have h_le_7329 : 0 ≤ s2 := by positivity
  have h_loc_4619 : s2 ^ 2 = sc.T⁻¹ := by
    rw [det_eq_weight_two_minor, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num [Real.rpow_neg_one]
  have h_loc_18083 : 100 * s2 ≤ o₁ sc := inverse_sqrt_le_scale_error hT
  have h_le_4087 : 0 ≤ o₁ sc := by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := small_error_le_tolerance hT le_rfl
  have h_loc_3363 : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ adj_101 ht
  have h_loc_16547 : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ exc_101.ne'
  have h_loc_18897 : Real.sqrt (Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [twice_card_places_le e, (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)])
  have h_le_4414 : BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f)) =
      ∑ α, profile_comparison sc.n ((root_certificate_family A f α).concatenate_intervals h η) ((root_certificate_family A f α).concatenate_intervals h η) := rfl
  have h_loc_8008 : ∀ X : characteristic_locus → Box q, siegel_uniformization_1 X → isi_100 ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y X) ≤
      Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    intro X hX
    have h1 := (abs_le.1 (Mes_100.residue_moment_family_bound_1 s.good hX)).2
    apply Mes_100.le_sqrt_add_of_sq_le (matrix_norm_nonneg _) (by positivity)
    rw [mul_pow, h_loc_5914, h_loc_4619, h_le_4414]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  have hX' : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate (ν v) (X₀ o) := uniformization_comp_1 (e.prime_system_estimate (ν v)) X₀ h_le_5730
  have h_loc_17884 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label (ν v) (X₀ o)) ≤
      Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    have h_loc_20694 : Loc (fun o => e.box_place_label (ν v) (X₀ o)) := h_le_5730.1.comp (e.box_place_label (ν v))
    have hsq := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) h_loc_20694
    have height_cons_one_le_sum : (0 : ℤ) ≤ ν v := by have := (hH.nodes v).1; omega
    have h_le_7456 := e.box_entropy_le height_cons_one_le_sum (hH.nodes v).2 hH.scale_power_mul_succ_le X₀ h_le_5730 hH.field_tower_derivation_property_of_uniformity
    rw [← hH.varpi_sq_eq] at h_le_7456
    have h0 := matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label (ν v) (X₀ o))
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hH.varpi_nonneg, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    exact h_le_7456
  have hL : isi_100 ((e.int_100 (ν v) s.y).Y X₀) ≤
      isi_100 (s.y.Y fun o => e.finite_polynomial_system_estimate (ν v) (X₀ o)) + Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    change isi_100 (s.y.Y (fun o => e.finite_polynomial_system_estimate (ν v) (X₀ o)) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label (ν v) (X₀ o)) ≤ _
    refine (WeightFiltrationSplitting.uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul]
    simp only [NNReal.coe_one, one_mul]
    linarith
  have hN := Mes_100.siz_101 (s.y.Y fun o => e.finite_polynomial_system_estimate (ν v) (X₀ o))
    ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y fun o => e.finite_polynomial_system_estimate (ν v) (X₀ o))
  have h_loc_19040 := s.mab_100 _ hX'
  have hpi := h_loc_8008 _ hX'
  have hz := Mes_100.siz_101 (dou_100 v) (t • (e.int_100 (ν v) s.y).Y X₀)
  rw [gauss_valuation_smul] at hz
  have h_le_8112 := h_diff_64 v
  have h_loc_3290 := matrix_norm_nonneg ((e.int_100 (ν v) s.y).Y X₀)
  have hbound : isi_100 ((e.int_100 (ν v) s.y).Y X₀) ≤
      Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 +
        ε * Real.sqrt (Fintype.card σ : ℝ) + Real.sqrt (Fintype.card σ : ℝ) * ϖ := by
    have := mul_le_mul_of_nonneg_right h_loc_18897 hH.varpi_nonneg
    linarith
  have hlo_102 : Real.sqrt (Fintype.card σ : ℝ) * s2 + o + 3 * hle_112 + 4 * (t : ℝ)⁻¹ ≤
      o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := by
    have e1 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have e2 : o₁ sc ≤ o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := le_mul_of_one_le_right h_le_4087 h_mem_1607
    have spe_100 : o ≤ s2 := ho
    linarith
  have h_ne_zero_992 : 0 ≤ ϖ * Real.sqrt (Fintype.card σ : ℝ) := mul_nonneg hH.varpi_nonneg (Real.sqrt_nonneg _)
  have mem_base_of_mem_dvr_localizations := mul_le_mul_of_nonneg_left hbound exc_101.le
  have height_pair_one := mul_le_mul_of_nonneg_left hlo_102 exc_101.le
  have height_affine_pair_le : (t : ℝ) * (ϖ * Real.sqrt (Fintype.card σ : ℝ)) ≥ 0 := mul_nonneg exc_101.le h_ne_zero_992
  have h4 : (t : ℝ) * (4 * (t : ℝ)⁻¹) = 4 := by rw [mul_left_comm, h_loc_16547, mul_one]
  linarith only [hz, h_le_8112, mem_base_of_mem_dvr_localizations, height_pair_one, height_affine_pair_le, h4]


end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Mes_100
