module

public import P.PrimeMeasureEstimateOfLargePrime_M69444
public import P.WeightedPrimeComponentEq_M13231
public import P.DenMulMatrixEqOne_M29024
public import P.HomogeneousIdealVanishesSmul_M26364
public import P.BoundedMultiplierOfCellBounds_M26407
public import P.DisjointAverageNormDistBounds_M28661
public import P.InvFunApplyProjectiveLift_M51185
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183
public import P.BinarySumComm_M19347
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

private theorem sign_order_smul_indicator_1 {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    sign_order_condition_1 n (t • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ExtendedRiemannHypothesis_1.PrimeIntegrals_3.weighted_prime_component_eq]
  refine com_125.PrimeMeasure_15.family_bound_smul_of_le (com_125.Cone.projection_bound_of_measurable (measurable_const.indicator h_arg_1708) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem common_profile_local_bound (hW : com_125.pri_102) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {norm_kronecker_eq_mul : ℝ≥0} (h_loc_9611 : 1 ≤ norm_kronecker_eq_mul)
    {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) (h_loc_18809 : 𝒥 ⊆ ima_100 p) :
    bou_100 Z (Ari_102.PrimeLocalAnalysis.mat_100 W (norm_kronecker_eq_mul * r) (residue_array_element S norm_kronecker_eq_mul 𝒥 Z)) ∧
    ∀ t : SignOrderData r, sign_order_condition_1 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : marked_geometric_fiber,
      matrix_family_bilinear_form (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u) -
               norm_kronecker_eq_mul * r * κ * sign_weight p n t ≤
        matrix_family_bilinear_form (Ari_102.PrimeLocalAnalysis.mat_100 W (norm_kronecker_eq_mul * r) (residue_array_element S norm_kronecker_eq_mul 𝒥 Z))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u) := by
  have h_lt_1098 : ∀ k, siegel_uniformization_1 fun ω => Z ω k := fun k =>
    int_109.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have h_loc_24996 : ∀ k : Fin κ, observable_relation (fun ω => Z ω k) Z := fun k ω ω' h => by simp only [h]
  have h_loc_15325 : ∀ t : SignOrderData r, sign_order_condition_1 n t → ∀ u : marked_geometric_fiber,
      bou_100 Z (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u) := fun t ht u =>
    (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.prime_power_fiber_scaling_finset_sum fun k _ => (bounded_optional_residue_weight S ht (h_lt_1098 k) u).mono (h_loc_24996 k)
  have h_loc_19966 : bou_100 Z (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) :=
    (closed_fiber_cone_of_bounded (W := W) Z).fib _ _ _ fun x _ => h_loc_15325 _ (sign_order_smul_indicator_1 h_arg_1708 hrn _) _
  refine ⟨bounded_parameter_transform int_109.1 h_loc_19966 _, fun t ht _ u => ?_⟩
  obtain ⟨J, blo_104⟩ := int_109.1
  have h_loc_19782 : observable_relation Z (fin_110 J) := fun ω ω' h => blo_104 fun i hi => congrFun h ⟨i, hi⟩
  have hB : (FilteredNilpotentGenerators.extract_weighted_indices J).Is (fin_110 J) := FiniteMeasureModels.is_iff_ker_eq.mpr (ker_finite_coordinate_projection J)
  have wed_100 := (h_loc_15325 t ht u).mono h_loc_19782
  rw [signed_indicator_eq_and_abs hB (h_loc_19966.mono h_loc_19782)]
  have h1 := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 J)).1 (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 J)).2
    (residue_array_element S norm_kronecker_eq_mul 𝒥 Z ⊞₂ (norm_kronecker_eq_mul * r : ℝ≥0) • (FilteredNilpotentGenerators.extract_weighted_indices J).exi_106 W)).2.2.1 _ wed_100
  have h2 := ContinuousWeights.pairing_box_add_of_opposite (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u)
    (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) ((norm_kronecker_eq_mul * r : ℝ≥0) • (FilteredNilpotentGenerators.extract_weighted_indices J).exi_106 W)
  have h3 := sum_bilinear_form_le ((FilteredNilpotentGenerators.extract_weighted_indices J).exi_106 W) Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u
  have h4 : ∀ k ∈ (Finset.univ : Finset (Fin κ)),
      -sign_weight p n t ≤ matrix_family_bilinear_form ((FilteredNilpotentGenerators.extract_weighted_indices J).exi_106 W) (optional_residue_weight S n t (fun ω => Z ω k) u) := fun k _ => by
    rw [ContinuousWeights.matrix_family_pairing_comm]; exact residue_pairing_base S ht (h_lt_1098 k) u _
  have h5 := Finset.sum_le_sum h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [ContinuousWeights.matrix_family_bilinear_form_smul_right, ContinuousWeights.matrix_family_pairing_comm _ (residue_array_element S norm_kronecker_eq_mul 𝒥 Z),
    ContinuousWeights.matrix_family_pairing_comm _ ((FilteredNilpotentGenerators.extract_weighted_indices J).exi_106 W),
    ContinuousWeights.matrix_family_pairing_comm _ (residue_array_element S norm_kronecker_eq_mul 𝒥 Z ⊞₂ (norm_kronecker_eq_mul * r : ℝ≥0) • (FilteredNilpotentGenerators.extract_weighted_indices J).exi_106 W)] at h2
  have hθ : (0 : ℝ) ≤ ((norm_kronecker_eq_mul * r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have abv_100 := mul_le_mul_of_nonneg_left (h5.trans h3) hθ
  push_cast at abv_100 h2 ⊢
  unfold filtration_level_condition_bounded_filtration_map
  linarith

end ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12
