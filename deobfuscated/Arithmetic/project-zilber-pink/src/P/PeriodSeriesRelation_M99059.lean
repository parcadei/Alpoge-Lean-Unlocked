module
public import P.RankOneModulusNeZero_M25680
import P.LocalSplitCoordinates_M51206
import P.BoxConeOfObservable_M74056
import P.CoordinateMeasureEquivariant_M18102
import P.NormFinsetSumLe_M33164
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
import P.IntegralCoordinateLiftRelation_M04957
import P.ExistsUniformApproximationExponent_M63189
import P.PrimePowerLiftConditionReindex_M74183
import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace VolumeComparison

theorem add_le_pow_sub_pow {x a b : ℝ} (hx : 100 ≤ x) (ha : a ≤ 4 * x ^ 5) (hb : b ≤ x ^ 2) :
    a + b ≤ x ^ 9 - x ^ 8 := by
  have hx0 : 0 ≤ x := by linarith
  have step : ∀ m : ℕ, 100 * x ^ m ≤ x ^ (m + 1) := fun m => by
    rw [pow_succ]
    nlinarith [pow_nonneg hx0 m]
  have h2 : 100 * x ^ 2 ≤ x ^ 3 := step 2
  have h3 : 100 * x ^ 3 ≤ x ^ 4 := step 3
  have h4 : 100 * x ^ 4 ≤ x ^ 5 := step 4
  have h5 : 100 * x ^ 5 ≤ x ^ 6 := step 5
  have abv_100 : 100 * x ^ 6 ≤ x ^ 7 := step 6
  have h7 : 100 * x ^ 7 ≤ x ^ 8 := step 7
  have h_loc_9582 : 100 * x ^ 8 ≤ x ^ 9 := step 8
  have hp : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  linarith

theorem period_series_relation {T A : ℝ} {c₁ k : ℕ} (hT : 2 ≤ T) (hA : A ≤ T * (T ^ (20 * c₁) + 1)) (hk : 20 * c₁ + 2 ≤ k) :
    A ≤ T ^ k := by
  have pol_110 : 1 ≤ T := by linarith
  have h1 : 1 ≤ T ^ (20 * c₁) := one_le_pow₀ pol_110
  have h2 : T * (T ^ (20 * c₁) + 1) ≤ T ^ (20 * c₁ + 2) := by
    rw [pow_add, pow_two]
    have h3 : T ^ (20 * c₁) * 2 ≤ T ^ (20 * c₁) * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ T * (T ^ (20 * c₁) * T - T ^ (20 * c₁) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hA.trans (h2.trans (pow_le_pow_right₀ pol_110 hk))

end VolumeComparison

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace PlaceIntegration_2

theorem rank_one_coordinate_bound [NeZero w.m0] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) (hc₁ : 1 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) {s : RationalUltrascale}
    (hT : s.T = D.ultrascale.T) (J : ∀ α, w.scaled_measure_family s (D.M α) (fun τ' => (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals))
    (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (hX : siegel_uniformization_1 (fun o i => X i o)) :
    mem_polar_cone_1 (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X) ⊞₂ witt_lift_matrix_condition w.W (fun o i => D.coordinate_system_data X i o)) ∧ (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X) ⊞₂ witt_lift_matrix_condition w.W (fun o i => D.coordinate_system_data X i o)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      bou_100 (fun o i => X i o) (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X) ⊞₂ witt_lift_matrix_condition w.W (fun o i => D.coordinate_system_data X i o)) ∧
      isi_100 (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X)) ^ 2 + H (fun o i => D.coordinate_system_data X i o) ≤ D.ultrascale.T ^ 9 - D.ultrascale.T ^ 8 := by
  classical
  have h_loc_15161 : ∀ i, siegel_uniformization_1 (X i) := (joint_iff_marginals_and_independence.mp hX).1
  have hlo_100 : ∀ α, add_le_pow_add_succ α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.factor_eq_prime_prod α]
    simp only [RankOneComparisonData.M, RankOneComparisonData.N₀]
    ring
  have hmid : ∀ i : κ × Fin D.N, siegel_uniformization_1 (coordinate_restriction D X i) := fun i =>
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (change_modulus_split_witt (hlo_100 i.1) (D.eq_mul_factor i.1) (h_loc_15161 i))
  have h_loc_22894 : ∀ i : κ × Fin D.N, observable_relation (coordinate_restriction D X i) (fun o i => X i o) := fun i o o' h => by
    show change_coordinate_modulus w.m0 (D.M i.1) (X i o) = change_coordinate_modulus w.m0 (D.M i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_loc_673 : observable_relation (fun o i => D.coordinate_system_data X i o) (fun o i => X i o) := fun o o' h => by
    funext i
    show split_witt_coordinates w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o) = split_witt_coordinates w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_loc_20643 : Loc (fun o i => D.coordinate_system_data X i o) := hX.1.smooth_curve_pair_function h_loc_673
  have hk' : ∀ i : κ × Fin D.N, bou_100 (coordinate_restriction D X i) (w.coordinate_measure (J i.1) (coordinate_restriction D X i)) ∧ mem_polar_cone_1 (w.coordinate_measure (J i.1) (coordinate_restriction D X i)) :=
    fun i => (box_cone_of_observable w.toMaskedCoefficientBounds (coordinate_restriction D X i)).prime_power_fiber_scaling_finset_sum fun τ' _ =>
      ⟨(FlatUltrafilterModel.EquivariantApproximation.equivariant_filtration_assignment_of_approx w (J i.1 τ').toEquivariantApproximation).eqv.exists_base_coordinates_of_galois_stable_line (hmid i),
        (FlatUltrafilterModel.EquivariantApproximation.equivariant_filtration_assignment_of_approx w (J i.1 τ').toEquivariantApproximation).preserved_under_nonneg_shift _ (hmid i)⟩
  have hY : w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X) ∈ parameter_fiber_set w.toMaskedCoefficientBounds (fun o i => X i o) :=
    (box_cone_of_observable w.toMaskedCoefficientBounds (fun o i => X i o)).prime_power_fiber_scaling_finset_sum fun i _ => ⟨(hk' i).1.mono (h_loc_22894 i), (hk' i).2⟩
  have hR : witt_lift_matrix_condition w.W (fun o i => D.coordinate_system_data X i o) ∈ parameter_fiber_set w.toMaskedCoefficientBounds (fun o i => X i o) :=
    ⟨(bounded_parameter_set_of_loc h_loc_20643).mono h_loc_673, mem_polar_cone_of_local h_loc_20643⟩
  have hS := (box_cone_of_observable w.toMaskedCoefficientBounds (fun o i => X i o)).box _ hY _ hR
  refine ⟨hS.2, hS.2.mul_volume_ball_le_lintegral_of_circle_average, hS.1, ?_⟩
  set T : ℝ := D.sc.T with h_arg_14208
  have h_loc_22210 : (100 : ℝ) ≤ T := D.sc.hundred_le_thirtieth_power
  have h_mem_1604 : D.ultrascale.T = T ^ k := D.local_valuation_condition_30.2.2.2.2.1
  have hT' : D.sc'.T = T ^ 20 := D.inner'.2.2.2.2.1
  set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hd
  have h_loc_20489 : d = (Fintype.card w.D : ℝ) := by
    rw [hd]
    norm_cast
    rw [w.card_eq_finrank_1]
    convert IsGalois.card_aut_eq_finrank ℚ L
    exact Nat.card_eq_fintype_card.symm
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have : 0 < Fintype.card w.D := by rw [w.card_eq_finrank_1]; exact Module.finrank_pos
    exact_mod_cast this
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := hD1.trans w.card_domain_le_bound
  have h_loc_24193 : d ≤ T := by
    rw [h_loc_20489]
    exact w.card_domain_le_bound.trans ((le_self_pow₀ h_ne_85 (by norm_num)).trans D.log_terms_le_fractional_powers.2.2.2)
  have has_matrix_derivative_at_ratio : 0 ≤ d := by rw [h_loc_20489]; linarith
  set A : ℝ := (Fintype.card (κ × Fin D.N) : ℝ) with hA
  have h_ne_zero_861 : 0 ≤ A := Nat.cast_nonneg _
  have h_loc_241 : A ≤ T ^ k := by
    refine VolumeComparison.period_series_relation (by linarith) ?_ hk
    rw [hA, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hN : (D.N : ℝ) ≤ T ^ (20 * c₁) + 1 := by
      have := D.period_index_le_exp
      rw [hT', ← pow_mul] at this
      exact this
    exact mul_le_mul D.card_le hN (Nat.cast_nonneg _) (by linarith)
  have h_le_1005 : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := D.ultrascale.T with hx
  have h_loc_2944 : (100 : ℝ) ≤ x := D.ultrascale.hundred_le_thirtieth_power
  have h_loc_23778 : s.T = x := hT
  have h_loc_24771 : isi_100 (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X)) ≤ A * (d * (2 * √x)) := by
    unfold FlatUltrafilterModel.joint_coordinate_element
    refine (GaloisSubgroups_1.norm_finset_sum_le_1 w _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => GaloisExtensions_1.coordinate_measure_test_bound w (J i.1) (hmid i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_23778]
  have hsq : isi_100 (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X)) ^ 2 ≤ 4 * x ^ 5 := by
    have h0 := matrix_norm_nonneg (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X))
    have h1 : isi_100 (w.joint_coordinate_element (fun i : κ × Fin D.N => J i.1) (coordinate_restriction D X)) ^ 2 ≤ (A * (d * (2 * √x))) ^ 2 :=
      pow_le_pow_left₀ h0 h_loc_24771 2
    have hsx : (√x) ^ 2 = x := Real.sq_sqrt (by linarith)
    have hAx : A ≤ x := by rw [h_mem_1604]; exact h_loc_241
    have hdx : d ≤ x := by rw [h_mem_1604]; exact h_loc_24193.trans h_le_1005
    have h2 : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * x := by
      have e : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * (√x) ^ 2 := by ring
      rw [e, hsx]
    have h3 : A ^ 2 * d ^ 2 ≤ x ^ 2 * x ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ h_ne_zero_861 hAx 2) (pow_le_pow_left₀ has_matrix_derivative_at_ratio hdx 2) (by positivity) (by positivity)
    have h4 : 4 * (A ^ 2 * d ^ 2) * x ≤ 4 * (x ^ 2 * x ^ 2) * x := by
      have : 0 ≤ x := by linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * (x ^ 2 * x ^ 2) * x := h4
      _ = 4 * x ^ 5 := by ring
  have hcard : ∀ α : κ, Real.log (Fintype.card (D.FiniteSystemHypotheses α)) ≤ D.z := by
    intro α
    have hc : Fintype.card (D.FiniteSystemHypotheses α) ≤ representation_mem_of_pair ^ Fintype.card w.D := by
      have e1 : Fintype.card (D.FiniteSystemHypotheses α) = (D.v₁ * D.v' α * w.m0) ^ Fintype.card w.D := by
        simp only [RankOneComparisonData.FiniteSystemHypotheses, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      rw [e1]
      apply Nat.pow_le_pow_left
      have h_loc_18040 : representation_mem_of_pair = w.m0 * D.M α * D.v₁ * D.v' α := (D.eq_mul_factor α).trans (by rw [hlo_100 α])
      have hM : 1 ≤ D.M α := NeZero.one_le
      calc D.v₁ * D.v' α * w.m0 = D.v₁ * D.v' α * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' α * w.m0 * D.M α := Nat.mul_le_mul_left _ hM
        _ = w.m0 * D.M α * D.v₁ * D.v' α := by ring
        _ = representation_mem_of_pair := h_loc_18040.symm
    have hpos : (0 : ℝ) < Fintype.card (D.FiniteSystemHypotheses α) := by exact_mod_cast Fintype.card_pos
    calc Real.log (Fintype.card (D.FiniteSystemHypotheses α)) ≤ Real.log ((representation_mem_of_pair : ℝ) ^ Fintype.card w.D) :=
          Real.log_le_log hpos (by exact_mod_cast hc)
      _ = (Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair := by rw [Real.log_pow]
      _ ≤ D.z := D.card_mul_log_le
  have hH : H (fun o i => D.coordinate_system_data X i o) ≤ A * T := by
    refine (com_125.entropy_le_log_card_of_loc h_loc_20643).trans ?_
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity)]
    calc ∑ i : κ × Fin D.N, Real.log (Fintype.card (D.FiniteSystemHypotheses i.1)) ≤ ∑ _i : κ × Fin D.N, T :=
          Finset.sum_le_sum fun i _ => (hcard i.1).trans D.valuation_bound_of_transcendental_ratio
      _ = A * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hle_122 : H (fun o i => D.coordinate_system_data X i o) ≤ x ^ 2 := by
    refine hH.trans ?_
    have hAx : A ≤ x := by rw [h_mem_1604]; exact h_loc_241
    have h_loc_8028 : T ≤ x := by rw [h_mem_1604]; exact h_le_1005
    rw [pow_two]
    exact mul_le_mul hAx h_loc_8028 (by linarith) (by linarith)
  exact VolumeComparison.add_le_pow_sub_pow h_loc_2944 hsq hle_122

end PlaceIntegration_2
end com_125.Field.Quantitative_1
