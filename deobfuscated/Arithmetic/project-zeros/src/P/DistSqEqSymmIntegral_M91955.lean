module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
import P.UniformizedNormSqLe_M92004
import P.ExistsUniformWeightPowerBound_M38826
import P.MatrixFamilyPairingComm_M10674
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.FinitePolynomialSystemEstimate_M26091
import P.PrimePowerLiftConditionReindex_M74183
import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

namespace ResidueMeasure_11

variable {w : com_125.FlatUltrafilterModel}

theorem dist_sq_eq_symm_integral (x y : w.A.M.F) : dist x y ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form x y := by
  unfold matrix_family_bilinear_form
  ring

theorem constant_le_scale_pow (sc : RationalUltrascale) (hT : modular_divisibility_data_condition_1 sc) {r c : ℝ} (hr : 1 / 1000 ≤ r) (hc : c ≤ 10 ^ 5) :
    c ≤ sc.T ^ r := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hlo_156 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    have e1 : ((10 : ℝ) ^ 5000) = ((10 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
    have e2 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  calc c ≤ 10 ^ 5 := hc
    _ = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := hlo_156.symm
    _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    _ ≤ sc.T ^ r := Real.rpow_le_rpow_of_exponent_le pol_110 hr

theorem mul_decay_le_neg_three_quarters (sc : RationalUltrascale) (hT : modular_divisibility_data_condition_1 sc) {c : ℝ} (hc : c ≤ 10 ^ 5) :
    c * sc.T ^ (-(999 / 1000 : ℝ)) ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hsplit : sc.T ^ (-(3 / 4 : ℝ)) = sc.T ^ (-(999 / 1000 : ℝ)) * sc.T ^ (249 / 1000 : ℝ) := by
    rw [← Real.rpow_add adj_101]
    norm_num
  rw [hsplit, mul_comm c]
  exact mul_le_mul_of_nonneg_left (constant_le_scale_pow sc hT (by norm_num) hc) (Real.rpow_nonneg adj_101.le _)

theorem error_mul_scale_le (sc : RationalUltrascale) (hT : modular_divisibility_data_condition_1 sc) : sc.e * sc.T ≤ sc.T ^ (-(999 / 1000 : ℝ)) := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  calc sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right hT.2.2 adj_101.le
    _ = sc.T ^ (-19 : ℝ) := by
      rw [← Real.rpow_add_one adj_101.ne']
      norm_num
    _ ≤ sc.T ^ (-(999 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)

theorem small_power_div_self (sc : RationalUltrascale) (hT : modular_divisibility_data_condition_1 sc) :
    sc.T ^ (1 / 1000 : ℝ) / sc.T = sc.T ^ (-(999 / 1000 : ℝ)) := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add adj_101]
  norm_num

theorem small_power_le_half (sc : RationalUltrascale) (hT : modular_divisibility_data_condition_1 sc) : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have h2 : (2 : ℝ) ≤ sc.T ^ (999 / 1000 : ℝ) := constant_le_scale_pow sc hT (by norm_num) (by norm_num)
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add adj_101]
    norm_num
  have hp : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  nlinarith

variable {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q']

theorem uniform_marginals_and_independence {W : characteristic_locus → ZMod Q'} {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q}
    (h : siegel_uniformization_1 fun o => (W o, (B o, X o))) :
    siegel_uniformization_1 W ∧ siegel_uniformization_1 B ∧ siegel_uniformization_1 X ∧ siegel_uniformization_1 (fun o => (B o, X o)) ∧ Indep W (fun o => (B o, X o)) ∧
      Indep X B := by
  have hBX : siegel_uniformization_1 (exi_114 B X) := siegel_uniformization_1.snd (E := W) (E' := exi_114 B X) h
  exact ⟨siegel_uniformization_1.exists_level_three_translate (E := W) (E' := exi_114 B X) h, siegel_uniformization_1.exists_level_three_translate hBX, siegel_uniformization_1.snd hBX, hBX,
    siegel_uniformization_1.alg_100 (E := W) (E' := exi_114 B X) h, (siegel_uniformization_1.alg_100 hBX).symm⟩

theorem uniform_add_of_indep {W : characteristic_locus → ZMod Q'} {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q}
    (h : siegel_uniformization_1 fun o => (W o, (B o, X o))) (k : ZMod Q × ZMod q → ZMod Q') :
    siegel_uniformization_1 (fun o => W o + k (B o, X o)) ∧ Indep (fun o => W o + k (B o, X o)) B := by
  obtain ⟨hW, -, -, -, hi, -⟩ := uniform_marginals_and_independence h
  have hs := Indep.finite_polynomial_system_estimate hW hi fun z => Equiv.addRight (k z)
  exact ⟨hs.1, hs.2.mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩

end ResidueMeasure_11

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem invariant_pair_enlarge_modulus (h_le_4758 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (PrimeToLevelData : w.InvariantPairApproximation sc Q g)
    (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_le_7962 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (h_loc_12365 : w.InvariantPairApproximation sc Q' a)
    {ζ : ResidueCellEstimate w sc q a} (hζ : ResidueMomentBounds ζ) {W : characteristic_locus → ZMod Q'} {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q}
    (h_arg_4175 : siegel_uniformization_1 fun o => (W o, (B o, X o))) :
    dist (h_loc_12365.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q'))) (PrimeToLevelData.Y B) ^ 2 ≤
      dist (MatrixParameterBounds.Y (fun o => B o + ((X o).val : ZMod Q))) (PrimeToLevelData.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, hBX, -, hXB⟩ := ResidueMeasure_11.uniform_marginals_and_independence h_arg_4175
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, h_loc_5647⟩ := ResidueMeasure_11.uniform_add_of_indep h_arg_4175
    fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q') + (z.1.val : ZMod Q'))
  dsimp only at hV h_loc_5647
  simp only [← add_assoc] at hV h_loc_5647
  have hS : siegel_uniformization_1 fun o => B o + ((X o).val : ZMod Q) :=
    (Indep.finite_polynomial_system_estimate hB (siegel_uniformization_1.alg_100 hBX) fun x : ZMod q => Equiv.addRight ((x.val : ZMod Q))).1
  set V := fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') with h_arg_13208
  set S := fun o => B o + ((X o).val : ZMod Q) with h_loc_17124
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with hF
  have h0 : matrix_family_bilinear_form (h_loc_12365.Y V) (PrimeToLevelData.Y B) = 0 :=
    bilinear_form_eq_zero_of_indep h_loc_5647 (mem_polar_cone_of_eq_zero w.A.prod (h_loc_12365.mean V hV)) (h_loc_12365.fix V hV) (PrimeToLevelData.fix B hB)
  have hn1 := abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w h_loc_12365 hV)
  have hn2 := abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w MatrixParameterBounds hS)
  have exh_100 : Real.log Q ≤ sc.T / 2 := h_loc_21966.trans (ResidueMeasure_11.small_power_le_half sc hT)
  have h_loc_20222 : valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) = S := by
    funext o
    simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h_loc_17124]
  have hc := ζ.cell Q hQ exh_100 MatrixParameterBounds B X hBX
  rw [h_loc_20222] at hc
  have h_loc_9272 : mem_polar_cone_1 (ζ.Y X) := mem_polar_cone_of_eq_zero w.A.prod (ζ.mean X hX)
  have height_bound_prod := (polar_cone_of_indep (Z := X) (Z' := B) hXB h_loc_9272 (x' := 0) (fun p _ => by simp)
    (by rwa [box_zero_eq_top]) (ζ.fix X hX) (box_cone_and_is_closed_of_bounded_parameters X).1.zero (bounded_parameter_set_of_loc hB.1) (PrimeToLevelData.fix B hB)).2.1
  rw [zero_box_add_1, bilinear_form_zero_right, zero_add] at height_bound_prod
  have hsup := pairing_box_add_of_opposite (PrimeToLevelData.Y B) (MatrixParameterBounds.Y S) F
  have hlip := pairing_sub_le_dist_mul_norm (PrimeToLevelData.Y B) (MatrixParameterBounds.Y S ⊞₂ F) (ζ.Y X ⊞₂ F)
  have hg0 := matrix_norm_nonneg (PrimeToLevelData.Y B)
  have h_le_5449 := FiniteResidueMeasure_2.uniformized_norm_sq_le hT PrimeToLevelData hB
  have hg : isi_100 (PrimeToLevelData.Y B) ≤ 3 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := ResidueMeasure_11.constant_le_scale_pow sc hT le_rfl (by norm_num)
    nlinarith [sq_nonneg (isi_100 (PrimeToLevelData.Y B) - 1)]
  have hd : isi_100 (PrimeToLevelData.Y B) * dist (MatrixParameterBounds.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by
    calc isi_100 (PrimeToLevelData.Y B) * dist (MatrixParameterBounds.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ isi_100 (PrimeToLevelData.Y B) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_left hc hg0
      _ ≤ 3 * sc.T ^ (1 / 1000 : ℝ) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by ring
  have c1 := matrix_family_pairing_comm (PrimeToLevelData.Y B) (ζ.Y X ⊞₂ F)
  have c2 := matrix_family_pairing_comm (PrimeToLevelData.Y B) F
  have curve_point_vanishing_of_fiber_hypotheses := matrix_family_pairing_comm (MatrixParameterBounds.Y S) (PrimeToLevelData.Y B)
  have he := ResidueMeasure_11.error_mul_scale_le sc hT
  have hr := ResidueMeasure_11.small_power_div_self sc hT
  have hm := ResidueMeasure_11.mul_decay_le_neg_three_quarters sc hT (c := 206) (by norm_num)
  rw [ResidueMeasure_11.dist_sq_eq_symm_integral, ResidueMeasure_11.dist_sq_eq_symm_integral, h0]
  nlinarith

theorem residue_moment_estimate (hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q') (h_le_7962 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : modular_divisibility_data_condition_1 sc) (PrimeToLevelData : w.InvariantPairApproximation sc Q g) (h_loc_12365 : w.InvariantPairApproximation sc Q' a) {ζ : ResidueCellEstimate w sc q a}
    (hζ : ResidueMomentBounds ζ) {W : characteristic_locus → ZMod Q'} {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q}
    (h_arg_4175 : siegel_uniformization_1 fun o => (W o, (B o, X o))) :
    dist (h_loc_12365.Y (fun o => W o + ((X o).val : ZMod Q'))) (PrimeToLevelData.Y B) ^ 2 ≤
      dist (ζ.Y X) (PrimeToLevelData.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, -, -, hXB⟩ := ResidueMeasure_11.uniform_marginals_and_independence h_arg_4175
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, h_loc_5647⟩ := ResidueMeasure_11.uniform_add_of_indep h_arg_4175 fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q'))
  dsimp only at hV h_loc_5647
  set V := fun o => W o + ((X o).val : ZMod Q') with h_arg_13208
  have h0 : matrix_family_bilinear_form (h_loc_12365.Y V) (PrimeToLevelData.Y B) = 0 :=
    bilinear_form_eq_zero_of_indep h_loc_5647 (mem_polar_cone_of_eq_zero w.A.prod (h_loc_12365.mean V hV)) (h_loc_12365.fix V hV) (PrimeToLevelData.fix B hB)
  have h1 : matrix_family_bilinear_form (ζ.Y X) (PrimeToLevelData.Y B) = 0 :=
    bilinear_form_eq_zero_of_indep hXB (mem_polar_cone_of_eq_zero w.A.prod (ζ.mean X hX)) (ζ.fix X hX) (PrimeToLevelData.fix B hB)
  have hn1 := abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w h_loc_12365 hV)
  have hn2 := abs_le.mp (hζ.norm_sq_eq_step_sum X hX)
  have bounded_field_representation_one : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := ResidueMeasure_11.constant_le_scale_pow sc hT le_rfl (by norm_num)
  have hinv : 1 / sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / sc.T := div_le_div_of_nonneg_right bounded_field_representation_one adj_101.le
  have he := ResidueMeasure_11.error_mul_scale_le sc hT
  have hr := ResidueMeasure_11.small_power_div_self sc hT
  have hm := ResidueMeasure_11.mul_decay_le_neg_three_quarters sc hT (c := 101) (by norm_num)
  rw [ResidueMeasure_11.dist_sq_eq_symm_integral, ResidueMeasure_11.dist_sq_eq_symm_integral, h0, h1]
  nlinarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2
