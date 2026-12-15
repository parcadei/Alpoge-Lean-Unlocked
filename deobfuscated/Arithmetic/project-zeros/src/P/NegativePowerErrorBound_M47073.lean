module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.InvariantSiegelFamilyEstimate_M53715
public import P.NonnegativeFamilyOfDegreeLe_M69072
public import P.PrimeMeasureScaleBounds_M83884
public import P.UniformCoordinate_M27195
public import P.ScalarExtensionOfRegularity_M69434
public import P.ThresholdAffineRelations_M65739
public import P.ConcatenateIntervalsBound_M72443
public import P.MatrixFactorZero_M50049
public import P.InvariantPairEstimate_M07945
public import P.ExistsIntegralReindexing_M68406
public import P.NonnegativeFamilyBoundMono_M11071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.LocalMassBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

theorem interval_family_eq_concatenate (h η : ℝ) (r : ℕ) (k₀ : ℤ) :
    induction_majorant h η r k₀ = (PrimeResidueMeasure_4.geometric_root_certificate η r k₀).concatenate_intervals h η := by
  unfold induction_majorant
  congr 1
  funext j k
  simp only [PrimeResidueMeasure_4.geometric_root_certificate, determinant_equation_bound]
  by_cases h1 : j < r <;> by_cases h2 : k₀ ≤ k <;> by_cases h3 : k < integer_threshold η <;> simp [h1, h2, h3]

theorem root_family_nonnegative (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : nonnegative_function_family_bound n (induction_majorant h η r k₀) := by
  rw [interval_family_eq_concatenate]
  exact com_125.Cone.PrimeMeasures.nonnegative_family_bound_mono (RootEnumerationCertificate.concatenate_intervals_bound_1 (PrimeResidueMeasure_4.threshold_affine_relations η r k₀) h η) hrn

theorem marked_fiber_observable_of_uniform {w : com_125.FlatUltrafilterModel} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n m : ℕ} {s : ℕ → ℝ → ℝ≥0}
    (hs : nonnegative_function_family_bound n s) {E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    complex_period_condition.marked_fiber_observable (w := w) P n (fun _ : Unit => fun _ : Fin (m + 1) => s) E (some 0) =
      Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (fun _ => s) E := by
  unfold complex_period_condition.marked_fiber_observable
  rw [dif_pos h7]
  have height_bound_scaled_monomial : ∀ u : Unit → (w.core P).W'.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = u () := by
    intro u
    unfold prime_power_fiber_scaling_finset_sum
    rw [Finset.univ_unique, Finset.toList_singleton]
    simp [MetricCone.box_zero_eq_top]
  rw [height_bound_scaled_monomial]
  show theta_signed_value (w.sys P h7) n (fun _ : Fin (m + 1) => s) (fun o l => E o ((), l)) 0 = _
  unfold theta_signed_value
  have h_loc_8952 : (fun ω => exists_unique_power_series_lift (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (m + 1) => E ω ((), l))) =
      fun ω l => E ω ((), l) := by
    funext ω
    rw [Int.cast_zero]
    unfold exists_unique_power_series_lift
    rw [matrix_factor_zero, Matrix.one_mulVec]
  rw [h_loc_8952]
  let e : Fin (m + 1) ≃ Unit × Fin (m + 1) :=
    { toFun := fun l => ((), l), invFun := fun x => x.2, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }
  exact com_125.Cone.prime_weights_reindex (w.sys P h7) e (a := fun _ => s) (fun _ => hs) hE

theorem rpow_common_base {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    ∃ c : ℝ, 5 / 2 ≤ c ∧ c ^ 10935 = T ∧ ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = c ^ k := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  refine ⟨T ^ (1 / 10935 : ℝ), ?_⟩
  have h_le_3698 : ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = (T ^ (1 / 10935 : ℝ)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; congr 1; ring
  have h_loc_6340 : (T ^ (1 / 10935 : ℝ)) ^ 10935 = T := by
    rw [← h_le_3698 10935]; norm_num
  refine ⟨?_, h_loc_6340, h_le_3698⟩
  have h1 : (10 : ℝ) ^ (5000 / 10935 : ℝ) ≤ T ^ (1 / 10935 : ℝ) := by
    calc (10 : ℝ) ^ (5000 / 10935 : ℝ) = ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 10935 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 10935 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (10 : ℝ) ^ (2 / 5 : ℝ) ≤ (10 : ℝ) ^ (5000 / 10935 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (5 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : ((10 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push_neg at hlt
    have abv_100 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : (5 : ℕ) ≠ 0)
    rw [h5] at abv_100
    norm_num at abv_100
  linarith

theorem small_neg_power_le_quarter {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1 / 4 := by
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨c, hc, -, h_le_3698⟩ := rpow_common_base hT
  have eval_zero_combination_eq_sq : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg adj_101.le, ← h_le_3698 15]; norm_num
  rw [eval_zero_combination_eq_sq]
  have h_lt_190 : (44 : ℝ) ≤ c ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hc 15
    norm_num at this
    linarith
  have h_lt_1228 : 0 < c ^ 15 := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h_lt_1228]
  linarith

theorem negative_power_error_bound {T K lq e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hK1 : 1 ≤ K) (hK : K ≤ T ^ (1 / 100000 : ℝ))
    (h_lt_1202 : 0 ≤ lq) (hlq : lq ≤ T ^ (1 / 1000 : ℝ)) (he : e ≤ T ^ (-20 : ℝ)) :
    (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
        Real.sqrt (K * lq) + 1000 * 1 * e * T * K ≤ T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  obtain ⟨c, hc, h_loc_6340, h_le_3698⟩ := rpow_common_base hT
  have hc0 : 0 < c := by linarith
  have eval_zero_combination_eq_sq : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg adj_101.le, ← h_le_3698 15]; norm_num
  have h_loc_14860 : T ^ (-((1 / 3 : ℝ) ^ 7)) = (c ^ 5)⁻¹ := by
    rw [Real.rpow_neg adj_101.le, ← h_le_3698 5]; norm_num
  have e1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ (c ^ 15)⁻¹ := by
    rw [← eval_zero_combination_eq_sq]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hKc : K ≤ c := by
    refine hK.trans ?_
    have h1 := h_le_3698 1
    rw [pow_one] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_7512 : K * lq ≤ (c ^ 6) ^ 2 := by
    rw [← pow_mul, ← h_le_3698 12]
    calc K * lq ≤ T ^ (1 / 100000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul hK hlq h_lt_1202 (Real.rpow_nonneg adj_101.le _)
      _ = T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ T ^ (((6 * 2 : ℕ) : ℝ) / 10935) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hs : Real.sqrt (K * lq) ≤ c ^ 6 :=
    (Real.sqrt_le_sqrt h_le_7512).trans_eq (Real.sqrt_sq (by positivity))
  have hsK : Real.sqrt K ≤ c := Real.sqrt_le_iff.mpr ⟨hc0.le, by nlinarith⟩
  have hme_102 : c ^ 20 ≤ T := by
    rw [← h_loc_6340]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_14917 : 0 < c ^ 20 := by positivity
  have h_loc_6344 : e * T ≤ T⁻¹ := by
    have h1 : T ^ (-20 : ℝ) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by rw [Real.rpow_neg adj_101.le]; norm_num
    calc e * T ≤ (T ^ 2)⁻¹ * T := mul_le_mul_of_nonneg_right (he.trans (h1.trans h2.le)) adj_101.le
      _ = T⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
  have matrix_submodule_bound_combined : 1 * Real.sqrt K / T ≤ (c ^ 15)⁻¹ := by
    rw [one_mul, div_le_iff₀ adj_101]
    calc Real.sqrt K ≤ c := hsK
      _ ≤ c ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (c ^ 15)⁻¹ * c ^ 20 := by field_simp; try ring
      _ ≤ (c ^ 15)⁻¹ * T := mul_le_mul_of_nonneg_left hme_102 (by positivity)
  have hb1 : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T ≤
      16 * (c ^ 15)⁻¹ := by
    rw [eval_zero_combination_eq_sq]; linarith [e1, matrix_submodule_bound_combined]
  have h_le_4369 : (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
      Real.sqrt (K * lq) ≤ 16 * (c ^ 15)⁻¹ * c ^ 6 :=
    mul_le_mul hb1 hs (Real.sqrt_nonneg _) (by positivity)
  have h_le_3595 : 1000 * 1 * e * T * K ≤ 1000 * (c ^ 19)⁻¹ := by
    have hTi : T⁻¹ ≤ (c ^ 20)⁻¹ := inv_anti₀ h_loc_14917 hme_102
    calc 1000 * 1 * e * T * K = 1000 * (e * T) * K := by ring
      _ ≤ 1000 * (c ^ 20)⁻¹ * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_loc_6344.trans hTi) (by norm_num)) hKc (by linarith)
            (by positivity)
      _ = 1000 * (c ^ 19)⁻¹ := by field_simp; try ring
  have key : 16 * c ^ 10 + 1000 ≤ c ^ 14 := by
    have h4 : (39 : ℝ) ≤ c ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have hlo_156 : (9000 : ℝ) ≤ c ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hc 10
      norm_num at this
      linarith
    have hle_104 : c ^ 14 = c ^ 10 * c ^ 4 := by ring
    nlinarith
  have hfin : 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ ≤ (c ^ 5)⁻¹ := by
    have h_lt_217 : 0 < c ^ 19 := by positivity
    calc 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ = (16 * c ^ 10 + 1000) / c ^ 19 := by
          field_simp; try ring
      _ ≤ c ^ 14 / c ^ 19 := div_le_div_of_nonneg_right key h_lt_217.le
      _ = (c ^ 5)⁻¹ := by field_simp; try ring
  rw [h_loc_14860]
  linarith [h_le_4369, h_le_3595, hfin]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.LocalMassBounds

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 LocalMassBounds

theorem exists_prime_measure_constants : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q]
    [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q →
    h_arg_10194 ≤ Real.log Q → sc.T ^ C * measure_index_size ≤ Q → zc ≤ Real.log measure_index_size →
    ∀ (invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1))
      (B' : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod Q) (Z : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod measure_index_size),
      siegel_uniformization_1 (fun o => (B' o, Z o)) →
      matrix_family_bilinear_form ((eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α).Y fun o => combine_residue_families_1 (B' o) (Z o)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
  obtain ⟨c₁, h₁⟩ := finite_scale_implies_measure_bounds
  obtain ⟨c₂, h₂⟩ := measure_scale_bounds_of_parameters
  obtain ⟨c₃, h₃⟩ := prime_measure_scale_bounds
  refine ⟨max c₁ (max c₂ c₃), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q measure_index_size _ _ _ h_loc_20711 h_loc_2635 h_arg_13861 h_le_3691 h_loc_3091 bounded_integral_weighted_coeff invariant_pair_approx α B' Z h_mem_481
  have hR₁ := FiniteMeasureScaleBounds.mono (le_max_left _ _) h_loc_2635
  have hR₂ := FiniteMeasureScaleBounds.mono ((le_max_left _ _).trans (le_max_right _ _)) h_loc_2635
  have h_loc_19996 := FiniteMeasureScaleBounds.mono ((le_max_right _ _).trans (le_max_right _ _)) h_loc_2635
  have h_loc_7180 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := h_loc_2635.env.exists_small_power_specialization
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_loc_7180.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_22474 : Fintype.card (Unit × Fin (coordinates_of_weight_operator β r + 1)) = coordinates_of_weight_operator β r + 1 := by simp
  have h_le_5071 : (1 : ℝ) ≤ Fintype.card (Unit × Fin (coordinates_of_weight_operator β r + 1)) := by
    rw [h_loc_22474]; push_cast; linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ coordinates_of_weight_operator β r)]
  have h_le_1908 : (Fintype.card (Unit × Fin (coordinates_of_weight_operator β r + 1)) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) := by
    refine le_trans ?_ h_loc_2635.card_le
    exact_mod_cast Fintype.card_le_of_injective
      (fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => ((α, b.2) : AdmissibleScale Φ β r)) fun x y hxy => by
        obtain ⟨⟨⟩, i⟩ := x
        obtain ⟨⟨⟩, j⟩ := y
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.2]
  have hσ : (Fintype.card (Unit × Fin (coordinates_of_weight_operator β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_le_1908.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have hS' := h_arg_13861
  obtain ⟨h_le_4957, -, h_arg_5216, h_arg_52, h_mem_426⟩ := hS'
  have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_loc_13511 : (0 : ℝ) < measure_index_size := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne measure_index_size))
  have hK1 : (1 : ℝ) ≤ (4 : ℝ) ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ coordinates_of_weight_operator β r)]))
      (one_le_pow₀ pol_110)
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := le_trans (le_mul_of_one_le_left h_ne_zero_368.le hK1) h_le_4957
  have h_le_646 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  have h_le_4631 : Real.log Q ≤ Real.log RationalGradedStabilizer := Real.log_le_log h_ne_zero_368 h_loc_18063
  have h_le_5138 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_438 : Real.log Q ≤ US := h_le_4631.trans h_arg_5216
  have h_loc_22326 : (measure_index_size : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_loc_3091
    linarith
  have h_loc_24223 : (measure_index_size : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_loc_13511.le (one_le_pow₀ pol_110)) h_loc_22326
  have h_le_7159 : Real.log measure_index_size ≤ US := (Real.log_le_log h_loc_13511 h_loc_24223).trans h_le_438
  have hsup := h_loc_2635.exists_uniform_prime_thresholds (PrimeResidueMeasure_4.geometric_root_certificate η r k₀) (PrimeResidueMeasure_4.threshold_affine_relations η r k₀)
  rw [← interval_family_eq_concatenate] at hsup
  obtain ⟨complex_block_matrix⟩ := hsup.1 Q h_le_3691 h_le_438
  obtain ⟨ζ, -⟩ := hsup.2 measure_index_size bounded_integral_weighted_coeff h_le_7159
  have hs : nonnegative_function_family_bound sc.n (induction_majorant h η r k₀) := root_family_nonnegative h η k₀ h_loc_2635.r_le
  have h_loc_20222 := (h₁ h_loc_20711 hR₁ h_arg_13861 invariant_pair_approx α).1
  have hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ),
      ∀ E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
        matrix_family_bilinear_form (residue_weight_element h η β r k₀ w sc.n (α.2 : ℕ) P E) (witt_lift_matrix_condition (w.core P).W' B') ≤
          1 * matrix_family_bilinear_form (Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => induction_majorant h η r k₀) E) (witt_lift_matrix_condition (w.core P).W' B') +
            4 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * isi_100 (witt_lift_matrix_condition (w.core P).W' B') := by
    intro P h_loc_14536 h7 E hE
    haveI : (w.core P).W'.IsDense := (w.core P).dense
    obtain ⟨-, h_loc_869, h_loc_1912, h_loc_17295⟩ := h₂ h_loc_20711 hR₂ P h_loc_14536 (α.2 : ℕ)
    obtain ⟨u₀, h_mem_1062, h_mem_1312⟩ := h₃ h_loc_20711 h_loc_19996 P h_loc_14536 (α.2 : ℕ)
    have hle : observable_family_close (prime_power_residue_family_condition.neg_mul_error_bound sc 1) (residue_weight_element h η β r k₀ w sc.n (α.2 : ℕ) P)
        (fun E => Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => induction_majorant h η r k₀) E) := by
      intro E₁ E₂ h12
      have h2 := h_loc_869 E₁ E₂ h12
      beta_reduce at h2 ⊢
      rwa [marked_fiber_observable_of_uniform P h7 hs (FiniteMeasureModels.uniformization_right h12)] at h2
    have hV : Loc B' := (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := B') (E' := Z) h_mem_481).1
    have key := family_equivalence_error_bound (w.sys P h7) hs h_loc_1912 h_loc_17295 hle h_mem_1062
      (fun E hE => (mem_polar_cone_iff_pairing_eq_zero _).1 (h_mem_1312 E hE).1) (fun E hE => (h_mem_1312 E hE).1) (fun E hE => (h_mem_1312 E hE).2.1)
      (fun E hE => (h_mem_1312 E hE).2.2) hE hV
    linarith [key]
  have hε0 : 0 ≤ 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 := mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101.le _)
  have hε : 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ 1 / 4 := small_neg_power_le_quarter hT
  have prime_bound_le : 0 ≤ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 := mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101.le _)
  have h_loc_3471 := PrimeCutoffBounds.scale_sequence_estimate h_loc_7180 hσ (fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => complex_block_matrix) ζ h_loc_22326 h_le_5138
    h_mem_426 h_loc_20222 hε0 hε zero_le_one prime_bound_le h_mem_481 hP
  refine h_loc_3471.trans ?_
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  exact negative_power_error_bound hT h_le_5071 h_le_1908 h_le_646 h_le_5138 h_loc_7180.2.2

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

end
