module

public import P.InjectiveFiberMapEstimate_M13121
public import P.IndependentFactorEstimate_M13521
public import P.SumCharacterMap_M52599
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.BoundedParameterSetAtZero_M54249
public import P.CoprimeUltrascaleEstimate_M41127
public import P.EventFunctionalMono_M01722
public import P.UniformizedNormSqLe_M92004
public import P.FiniteBoxEstimate_M10559
public import P.BinarySumComm_M19347
public import P.MatrixFamilyPairingComm_M10674
public import P.FinsetSumCharacterCongr_M81169
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueFiltration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets


namespace IndependentResidueBoxes

theorem squared_norm_le_of_pairing {w : com_125.FlatUltrafilterModel} (u v b F : w.A.M.F) {ε : ℝ} (hd : dist (v ⊞₂ F) b ≤ ε)
    (hip : matrix_family_bilinear_form b u ≤ matrix_family_bilinear_form F u) :
    dist ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u) ^ 2 ≤ 2 * isi_100 u * ε + ε ^ 2 - 2 * matrix_family_bilinear_form u v := by
  have h1 : dist ((u ⊞₂ v) ⊞₂ F) (v ⊞₂ F) ≤ isi_100 u := by
    have h := MetricCone.dist_translate_scaled_sum (u ⊞₂ v) F v F
    have h' := MetricCone.dist_translate_scaled_sum u v 0 v
    rw [MetricCone.zero_box_add_1, dist_self, add_zero] at h'
    rw [dist_self, add_zero] at h
    exact h.trans h'
  have hA : 0 ≤ dist ((u ⊞₂ v) ⊞₂ F) b := dist_nonneg
  have h2 : dist ((u ⊞₂ v) ⊞₂ F) b ≤ isi_100 u + ε :=
    (dist_triangle _ (v ⊞₂ F) _).trans (add_le_add h1 hd)
  have h3 : dist ((u ⊞₂ v) ⊞₂ F) b ^ 2 ≤ (isi_100 u + ε) ^ 2 := pow_le_pow_left₀ hA h2 2
  have e1 := MetricCone.dist_sq_eq_symm_integral ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u)
  have e2 := MetricCone.dist_sq_eq_symm_integral ((u ⊞₂ v) ⊞₂ F) b
  have spe_100 := MetricCone.norm_add_sq_1 b u
  have ist_101 := MetricCone.pairing_box_add_of_opposite ((u ⊞₂ v) ⊞₂ F) b u
  have ite_101 := MetricCone.pairing_box_add_of_opposite u (u ⊞₂ v) F
  have ite_102 := Ari_102.MetricCone.ContinuousWeights.pairing_add_self u v
  have c1 := MetricCone.matrix_family_pairing_comm ((u ⊞₂ v) ⊞₂ F) u
  have c2 := MetricCone.matrix_family_pairing_comm F u
  linarith

theorem indep_lower_coordinate {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {X : characteristic_locus → Box Q} (hX : siegel_uniformization_1 X) (π : Pl) :
    Indep (fun o => X o (e.lo π)) (fun o => X o (e.up π)) := by
  classical
  have hsplit : siegel_uniformization_1 (exi_114 (fun o (i : {α // α = e.lo π}) => X o i)
      (fun o (i : {α // ¬ α = e.lo π}) => X o i)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piEquivPiSubtypeProd (fun α => α = e.lo π) fun α => ZMod (Q α))
  have eva_108 : e.up π ≠ e.lo π := fun h => by
    have h' := e.injective h
    simp at h'
  refine (uniform_pair_iff.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · exact congrFun h ⟨e.lo π, rfl⟩
  · exact congrFun h ⟨e.up π, eva_108⟩

theorem endpoint_modulus_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : endpoint_order_condition Pl h_arg_11590 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hlo : 3 ≤ sc.lo)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π)))
    (X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q)) (hX : siegel_uniformization_1 X) (π : Pl) :
    dist ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π)))
      ((J' (e.lo π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.lo π)) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π))) ≤ 50 * sc.e := by
  classical
  have h_loc_8274 : ∀ α, siegel_uniformization_1 fun o => X o α := (joint_iff_marginals_and_independence.1 hX).1
  have hI := indep_lower_coordinate (e := e) hX π
  have hei_109 : siegel_uniformization_1 fun o => lower_endpoint_residue e a π (X o) :=
    uniformization_comp_1 (padic_condition_of_size_bounds e h_loc_11852 π) X hX
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hqa : e.skew_adjoint_of_hermitian_contraction a Q (e.up π) = a * Q (e.up π) := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]
  have h_le_892 : e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) = Q (e.lo π) / a := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.lo]
  have hcop : ∀ P ∈ sc.ω.S, Nat.Coprime a P := fun P hP => by
    have h3 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := hlo.trans (sc.exists_computable_growth_exponent P hP).1
    rcases (show a = 1 ∨ a = 2 by have := h_loc_11852.1; omega) with h | h
    · rw [h]; exact Nat.coprime_one_left _
    · rw [h]
      refine (Nat.coprime_primes Nat.prime_two P.2).2 fun h2 => ?_
      have : ((P : ℕ) : ℝ) = 2 := by exact_mod_cast h2.symm
      linarith
  have hcard : (Fintype.card (ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π))) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card, hqa]
    have h_ne_zero_368 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQe : (Q (e.up π) : ℝ) ≤ Real.exp (sc.T ^ (1 / 1000 : ℝ)) := by
      rw [← Real.exp_log h_ne_zero_368]; exact Real.exp_le_exp.2 (h_loc_21966 _)
    have ha : (a : ℝ) ≤ Real.exp 1 := by
      have : (a : ℝ) ≤ 2 := by exact_mod_cast polynomial_differentiation
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have h_loc_18083 : (100 : ℝ) ≤ sc.T :=
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ sc.T := hT.1
    have exists_log_height_bound_of_monic := prime_power_residue_family_condition.FiniteMeasureSum_3.coordinate_estimate_bound h_loc_18083
    push_cast
    calc (a : ℝ) * Q (e.up π) ≤ Real.exp 1 * Real.exp (sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul ha hQe h_ne_zero_368.le (Real.exp_pos _).le
      _ = Real.exp (1 + sc.T ^ (1 / 1000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => lower_endpoint_residue e a π (X o)) o ≠
      (((X o (e.up π)).val % a : ℕ) : ℤ) + a * exists_uniform_adjoint_residual_bound (fun o => X o (e.lo π)) o) ≤ sc.τ / 4 := by
    have heq : ∀ o, exists_uniform_adjoint_residual_bound (fun o => lower_endpoint_residue e a π (X o)) o =
        (((X o (e.up π)).val % a : ℕ) : ℤ) + a * exists_uniform_adjoint_residual_bound (fun o => X o (e.lo π)) o := by
      intro o
      have wed_100 : (X o (e.lo π)).val < Q (e.lo π) / a := by
        exact (ZMod.val_lt (X o (e.lo π))).trans_eq h_le_892
      have hr : (X o (e.up π)).val % a < a := Nat.mod_lt _ h_loc_11852.1
      have hdvd : a * (Q (e.lo π) / a) = Q (e.lo π) := Nat.mul_div_cancel' (h_loc_11852.2 π)
      have hlt : a * (X o (e.lo π)).val + (X o (e.up π)).val % a < Q (e.lo π) := by
        have : a * (X o (e.lo π)).val + a ≤ a * (Q (e.lo π) / a) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ wed_100
        omega
      simp only [exists_uniform_adjoint_residual_bound, lower_endpoint_residue, endpoint_order_condition.box_place_index, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast; ring
    rw [ResidueSums.measure_eq_zero_of_forall_not_1 (fun o ho => ho (heq o))]
    linarith [sc.tau_pos]
  exact OppositeUnipotentFactorization.coprime_ultrascale_estimate w (h_loc_19163 π) (J' (e.lo π)) h_loc_11852.1 hcop (h_loc_8274 _).1 hcard (h_loc_8274 _) hI
    (fun L : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π)) => ((L.val % a : ℕ) : ℤ)) hei_109 hpr

end IndependentResidueBoxes

namespace FiniteResidueRing

theorem arithmetic_parameter_estimate {T e d nu integral_field_realization_norm_of_coords h_arg_6594 : ℝ} (h_arg_12488 : (2700 : ℝ) ≤ T) (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ))
    (h_le_8425 : 0 ≤ nu) (h_loc_6260 : nu ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (h_arg_14666 : 0 ≤ integral_field_realization_norm_of_coords)
    (h_loc_21909 : integral_field_realization_norm_of_coords ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hip : -(50 * e * integral_field_realization_norm_of_coords) ≤ h_arg_6594) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (hsq : d ^ 2 ≤ 2 * nu * (50 * e) + (50 * e) ^ 2 - 2 * h_arg_6594) :
    d ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have exists_log_height_bound_of_monic : T ^ (1 / 1000 : ℝ) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_loc_10516 : 2 * T ≤ T ^ 2 := by nlinarith
  have h_le_6132 : nu ≤ T := by
    rw [← Real.sqrt_sq h_le_8425, ← Real.sqrt_sq adj_101.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_le_8847 : integral_field_realization_norm_of_coords ≤ T := by
    rw [← Real.sqrt_sq h_arg_14666, ← Real.sqrt_sq adj_101.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_le_8048 : e * T ^ 20 ≤ 1 := by
    have h1 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg adj_101.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ T ^ 20)
    rwa [h1, inv_mul_cancel₀ (by positivity)] at h2
  have he1 : e ≤ 1 := by
    have : (1 : ℝ) ≤ T ^ 20 := one_le_pow₀ pol_110
    nlinarith
  have h_loc_7572 : (2700 : ℝ) ≤ T ^ 17 := h_arg_12488.trans (le_self_pow₀ pol_110 (by norm_num))
  have h_loc_4200 : 2700 * e * T ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_7572 (by positivity : (0 : ℝ) ≤ e * T ^ 3)
    have e1 : e * T ^ 3 * T ^ 17 = e * T ^ 20 := by ring
    linarith
  have has_deriv_at_linear_mul_difference : d ^ 2 ≤ 2700 * e * T := by
    have h1 := mul_le_mul_of_nonneg_left h_le_6132 (by positivity : (0 : ℝ) ≤ e)
    have h2 := mul_le_mul_of_nonneg_left h_le_8847 (by positivity : (0 : ℝ) ≤ e)
    have h3 : e * e ≤ e * T := mul_le_mul_of_nonneg_left (by linarith) he0
    nlinarith
  have hs : 2700 * e * T ≤ (T⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have : 2700 * e * T * T ^ 2 = 2700 * e * T ^ 3 := by ring
    linarith
  have hTi : T⁻¹ ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_24193 : d ≤ T⁻¹ := by
    rw [← Real.sqrt_sq has_matrix_derivative_at_ratio, ← Real.sqrt_sq (inv_pos.2 adj_101).le]; exact Real.sqrt_le_sqrt (by linarith)
  exact h_loc_24193.trans hTi

end FiniteResidueRing

theorem endpoint_pair_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn) (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J)
    (h_loc_12039 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π)))
    (X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q)) (hX : siegel_uniformization_1 X) (π : Pl) :
    dist (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π)) ⊞₂
          (h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π)))
      (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π)) ⊞₂
          (J' (e.lo π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.lo π))) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by

  classical
  have h_loc_8274 : ∀ α, siegel_uniformization_1 fun o => X o α := (joint_iff_marginals_and_independence.1 hX).1
  have hI := IndependentResidueBoxes.indep_lower_coordinate (e := e) hX π
  have h_loc_14895 : Loc (fun o => X o (e.up π)) := (h_loc_8274 _).1
  have hei_109 : siegel_uniformization_1 fun o => lower_endpoint_residue e a π (X o) := uniformization_comp_1 (padic_condition_of_size_bounds e h_loc_11852 π) X hX
  have h_loc_4743 : bou_100 (fun o => X o (e.up π)) ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) :=
    (J' (e.up π)).toEquivariantApproximation.toInv_100.fix _ (h_loc_8274 _)
  have h_loc_14768 : bou_100 (fun o => X o (e.lo π)) ((J' (e.lo π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.lo π))) :=
    (J' (e.lo π)).toEquivariantApproximation.toInv_100.fix _ (h_loc_8274 _)
  have h_loc_20180 : mem_polar_cone_1 ((J' (e.lo π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.lo π))) :=
    mem_polar_cone_of_eq_zero w.A.prod ((J' (e.lo π)).toEquivariantApproximation.toInv_100.mean _ (h_loc_8274 _))
  have h_loc_4846 : bou_100 (fun o => X o (e.up π)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π))) := bounded_parameter_set_of_loc h_loc_14895
  have hb := PrimeAverages.pairing_add_of_indep hI h_loc_20180 h_loc_14768 h_loc_4846 h_loc_4743
  have h_loc_16212 := (indep_dist_and_assoc hI h_loc_20180 h_loc_14768 h_loc_4846 h_loc_4743).2
  have h_loc_14828 := (indep_dist_and_assoc hI h_loc_20180 h_loc_14768 h_loc_4743 h_loc_4846).2
  have h_le_195 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π) := fun π =>
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h_le_6175) (Nat.cast_nonneg _))
      (h_loc_12039 π)
  have h_loc_19040 := IndependentResidueBoxes.endpoint_modulus_estimate h_loc_11852 polynomial_differentiation hT hlo h_loc_21966 J' h_loc_19163 X hX π
  have hip := ResidueFamily.box_residue_compatibility h_loc_11852 polynomial_differentiation hT hlo h_le_195 h_loc_21966 J' h_loc_19163 X hX π
  have hsq := IndependentResidueBoxes.squared_norm_le_of_pairing ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π)))
    ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o)))
    ((J' (e.lo π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.lo π)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π)))
    (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π))) h_loc_19040 hb.le
  rw [← h_loc_16212, MetricCone.binary_sum_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => X o (e.up π))), h_loc_14828, MetricCone.binary_sum_comm
    ((J' (e.lo π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.lo π)))] at hsq
  have h_loc_6260 := prime_power_residue_family_condition.FiniteResidueMeasure_2.uniformized_norm_sq_le hT (J' (e.up π)) (h_loc_8274 (e.up π))
  have h_loc_21909 := prime_power_residue_family_condition.FiniteResidueMeasure_2.uniformized_norm_sq_le hT (h_loc_19163 π) hei_109
  have h_loc_5844 : (2700 : ℝ) ≤ sc.T :=
    calc (2700 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  exact FiniteResidueRing.arithmetic_parameter_estimate h_loc_5844 sc.ramification_index_pos.le hT.2.2 (matrix_norm_nonneg _) h_loc_6260 (matrix_norm_nonneg _) h_loc_21909 hip dist_nonneg hsq

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueFiltration
