module
public import P.FiniteMeasureScaleBounds_M03453
public import P.TransformRootCertificateCoordinates_M48431
public import P.SmulFinsetSumCharacter_M98908
public import P.NegativePowerErrorBound_M47073
public import P.BoundedParameterSetAtZero_M54249
public import P.CombineResidueCoordinatesSpec_M58629
public import P.SquareCornerBounds_M08298
public import P.SumCharacterEqJointCondition_M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueLogThreshold

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem sq_rpow_eq_rpow_two_mul {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : (T ^ a) ^ 2 = T ^ (2 * a) := by
  rw [← Real.rpow_natCast (T ^ a) 2, ← Real.rpow_mul hT]
  congr 1
  push_cast
  ring

theorem absorb_factor_into_rpow {T L : ℝ} (hT : 1 ≤ T) (h_lt_325 : 0 ≤ L) (hL : 2 * L ≤ T ^ (1 / 1000 : ℝ)) :
    (T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 * L ≤ (T ^ (-((1 / 3 : ℝ) ^ 7))) ^ 2 := by
  have adj_101 : 0 < T := lt_of_lt_of_le one_pos hT
  rw [sq_rpow_eq_rpow_two_mul adj_101.le, sq_rpow_eq_rpow_two_mul adj_101.le]
  have hL' : L ≤ T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg adj_101.le (1 / 1000 : ℝ)
    linarith
  calc T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * L ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * T ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg adj_101.le _)
    _ = T ^ (2 * -((1 / 3 : ℝ) ^ 6) + 1 / 1000) := (Real.rpow_add adj_101 _ _).symm
    _ ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 7)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

def residue_uniformity_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero measure_index_size] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → sc.T ^ C * measure_index_size ≤ Q → zc ≤ Real.log measure_index_size →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → 2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) → h_arg_10194 ≤ Real.log Q →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
        siegel_uniformization_1 (fun o => (B' o, Z o)) →
          matrix_family_bilinear_form ((change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
                   (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
            C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)

theorem residue_uniformity : residue_uniformity_condition := by
  classical
  obtain ⟨c₁, hK1⟩ := reindex_root_certificate.finite_measure_bounds_of_scale_parameters
  obtain ⟨c₂, hK2⟩ := reindex_root_certificate.exists_finite_scale_parameters
  obtain ⟨c₃, C₃, h_loc_1336⟩ := reindex_root_certificate.exists_prime_measure_constants
  refine ⟨max c₁ (max c₂ c₃), max C₃ 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q measure_index_size _ _ _ R₀ hN hR h_le_4957 h_le_745 bounded_integral_weighted_coeff hY h_loc_492 h_loc_19705 h_le_4890 h_le_7345
    hR₁ hR₂ J B' Z hu
  have hR1 := hR.mono (le_max_left c₁ (max c₂ c₃))
  have h_le_389 := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have h_loc_21996 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hS : reindex_root_certificate.rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q := ⟨h_le_4957, h_loc_492, h_loc_19705, h_le_4890, hY⟩
  have h_le_6045 : sc.T ^ C₃ * measure_index_size ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le pol_110 (le_max_left _ _))
      (Nat.cast_nonneg _)) h_le_745
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := hK1 hN hR1 h_loc_492 h_loc_19705 J
  have hB := hK2 hN h_le_389 hS hR₁ hR₂ J invariant_pair_approx h_loc_16190
  set sQ := reindex_root_certificate.scale_box_equiv_1 β r Φ Q with h_le_313
  set sq := reindex_root_certificate.scale_box_equiv_1 β r Φ measure_index_size with hsq
  have hpi : siegel_uniformization_1 (fun o (α : Φ × Fin (r + 1)) => (sQ (B' o) α, sq (Z o) α)) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv ((sQ.prodCongr sq).trans
      (Equiv.arrowProdEquivProdArrow (Φ × Fin (r + 1)) (fun _ => ScaledFiltrationCompatibility.Box fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q)
        (fun _ => ScaledFiltrationCompatibility.Box fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => measure_index_size)).symm)) _ hu
  obtain ⟨h_loc_23147, hind⟩ := (joint_iff_marginals_and_independence (E := fun α o => (sQ (B' o) α, sq (Z o) α))).1 hpi
  obtain ⟨hB', -, -⟩ := uniform_pair_iff.1 hu
  have hsB : siegel_uniformization_1 fun o => sQ (B' o) := FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv sQ) _ hB'
  obtain ⟨h_arg_7019, h_arg_9102⟩ := (joint_iff_marginals_and_independence (E := fun α o => sQ (B' o) α)).1 hsB
  have hX : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := FiniteIndexData.uniformization_comp_1 BlockNormalForm.combine_residue_coordinates_spec _ hu
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' with hF
  have h_monic_44 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => sQ (B' o)) = F := by
    have hk : Setoid.ker (fun o => sQ (B' o)) = Setoid.ker B' :=
      Setoid.ext fun a b => by
        show sQ (B' a) = sQ (B' b) ↔ B' a = B' b
        exact sQ.injective.eq_iff
    rw [hF]
    unfold witt_lift_matrix_condition
    rw [hk]
  have hFf : prime_power_fiber_scaling_finset_sum Finset.univ (fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => sQ (B' o) α)) = F := by
    rw [com_125.sum_character_eq_joint_condition w.A h_arg_9102 fun α => (h_arg_7019 α).1]
    exact h_monic_44
  set x : Φ × Fin (r + 1) → w.A.M.F := fun α =>
    (reindex_root_certificate.eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α).Y fun o => combine_residue_families_1 (sQ (B' o) α) (sq (Z o) α) with hx
  set f : Φ × Fin (r + 1) → w.A.M.F := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => sQ (B' o) α) with hf
  have hxc : ∀ α, x α ∈ parameter_fiber_set w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α => by
    have h_mem_1629 : siegel_uniformization_1 fun o => combine_residue_families_1 (sQ (B' o) α) (sq (Z o) α) :=
      FiniteIndexData.uniformization_comp_1 BlockNormalForm.combine_residue_coordinates_spec _ (h_loc_23147 α)
    exact ⟨((reindex_root_certificate.eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α).fix _ h_mem_1629).mono
        (FiniteMeasureModels.observable_relation_comp_1 (fun o => (sQ (B' o) α, sq (Z o) α)) fun p => combine_residue_families_1 p.1 p.2),
      (reindex_root_certificate.eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α).mean _ h_mem_1629⟩
  have hfc : ∀ α, f α ∈ parameter_fiber_set w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α =>
    ⟨(bounded_parameter_set_of_loc (h_arg_7019 α).1).mono (FiniteMeasureModels.observable_relation_comp_1 (fun o => (sQ (B' o) α, sq (Z o) α)) Prod.fst),
      FiniteIndexData.projection_coloring_eq_zero_2 _ (h_arg_7019 α).1⟩
  have hsplit : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) F = ∑ α, matrix_family_bilinear_form (x α) (f α) := by
    rw [← hFf]
    exact prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing hind hxc hfc
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  set M : ℕ := Fintype.card (AdmissibleScale Φ β r) with hM
  have h_loc_18332 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := Real.rpow_nonneg (by linarith) _
  have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg (by linarith) _
  have h_loc_11788 : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) F ≤ N * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    rw [hsplit]
    calc ∑ α, matrix_family_bilinear_form (x α) (f α) ≤ ∑ _α : Φ × Fin (r + 1), prime_power_residue_family_condition.neg_mul_error_bound sc 7 :=
          Finset.sum_le_sum fun α _ => h_loc_1336 hN h_loc_21996 hS h_le_7345 h_le_6045 bounded_integral_weighted_coeff invariant_pair_approx α (fun o => sQ (B' o) α)
            (fun o => sq (Z o) α) (h_loc_23147 α)
      _ = N * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (FiniteIndexData.exi_108 (reindex_root_certificate.scale_box_equiv_1 β r Φ Q) (FiniteIndexData.uniform_fibers_of_equiv (reindex_root_certificate.scale_box_equiv_1 β r Φ Q))
      (Inv_100.wei_100 fun α => reindex_root_certificate.eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α)).Y (fun o => combine_residue_families_1 (B' o) (Z o)) = prime_power_fiber_scaling_finset_sum Finset.univ x := rfl
  have hd := hB _ hX
  rw [hG] at hd
  have habs := abs_le.1 (MetricCone.pairing_sub_profile_bound F
    ((change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
    (prime_power_fiber_scaling_finset_sum Finset.univ x))
  rw [matrix_family_pairing_comm F, matrix_family_pairing_comm F] at habs
  have h_lt_421 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_loc_16020 : isi_100 F ^ 2 = (M : ℝ) * Real.log Q := by
    rw [hF, local_value_sq_eq (W := w.A.toNormalizedMeasureAction) hB'.1, siegel_uniformization_1.H hB', Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Nat.cast_pow, Real.log_pow]
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := coordinates_of_weight_operator β r)
    have b : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _)]
    have c := one_le_pow₀ pol_110 (n := 10)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c)) h_le_4957
  have h_lt_325 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hL : 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by linarith [Real.log_le_log h_lt_421 h_loc_18063]) h_le_4890
  have hnum := absorb_factor_into_rpow pol_110 h_lt_325 hL
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      nlinarith
  have h_loc_6445 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 * isi_100 F ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 * M := by
    have ha : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 * isi_100 F := mul_nonneg h_le_3914 (matrix_norm_nonneg _)
    have hb : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 * M := mul_nonneg h_loc_18332 (Nat.cast_nonneg _)
    refine (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 ?_
    rw [mul_pow, h_loc_16020, mul_pow]
    have h7 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 ^ 2 := sq_nonneg _
    calc prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * ((M : ℝ) * Real.log Q) = (M : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * Real.log Q) := by ring
      _ ≤ (M : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 7 ^ 2 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 ^ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hNM : (N : ℝ) ≤ M := by
    have : N ≤ M := by
      simp only [hN', hM, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact_mod_cast this
  have hdn : isi_100 F * dist ((change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
      (prime_power_fiber_scaling_finset_sum Finset.univ x) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 * isi_100 F := by
    rw [mul_comm (prime_power_residue_family_condition.neg_mul_error_bound sc 6)]
    exact mul_le_mul_of_nonneg_left hd (matrix_norm_nonneg _)
  have hC : 2 * (prime_power_residue_family_condition.neg_mul_error_bound sc 7 * M) ≤ max C₃ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 7 * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg h_loc_18332 (Nat.cast_nonneg _))
  have hNe : (N : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNM h_loc_18332
  linarith [habs.2]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueLogThreshold
