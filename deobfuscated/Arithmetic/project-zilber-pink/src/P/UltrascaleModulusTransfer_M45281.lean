module
public import P.NonnegativeFamilyBoundZero_M66618
public import P.SumCharacterEqJointCondition_M34807
public import P.EntropyLeLogCardOfLoc_M03106
public import P.BoxConeOfObservable_M74056

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem FlatUltrafilterModel.ultrascale_modulus_transfer (sc sc₁ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Lp : ℕ} (exists_common_period_mod_ideal : κ → Tow_100 g Lp) (iA is_term_binary_apply : κ → ℕ) {m0 v₁ q : ℕ} {M v' add_le_pow_add_succ : κ → ℕ} [NeZero m0]
    [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (add_le_pow_add_succ k)] [NeZero q]
    (hA : ∀ k, add_le_pow_add_succ k = m0 * M k * v₁) (hq : ∀ k, q = add_le_pow_add_succ k * v' k)
    (unit_scale_pair_approx : ∀ k, w.InvariantPairApproximation sc₁ 1 (add_le_pow_add_succ k) (g.ball_pair_weight (iA k) (is_term_binary_apply k))) (JB : ∀ k, w.InvariantPairApproximation sc σ q ((exists_common_period_mod_ideal k).measure_profile (iA k)))
    (J : ∀ k, w.scaled_measure_family sc (M k) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA k) (is_term_binary_apply k)) ((exists_common_period_mod_ideal k).rank_one_bounds_1 (iA k)) τ').concatenate_intervals))
    {ρ : ℝ}
    (h_loc_19636 : ∀ k (Y : characteristic_locus → mem_of_coordinate_extension w.D q), siegel_uniformization_1 Y →
      dist (((unit_scale_pair_approx k).Y (fun o => reduce_coordinates (add_le_pow_add_succ k) (Y o)) ⊞₂ ((JB k).Y Y ⊞₂ witt_lift_matrix_condition w.W (fun o => integral_coordinate_lift_1 (add_le_pow_add_succ k) (v' k) (Y o)))) ⊞₂
          witt_lift_matrix_condition w.W (fun o => split_modular_coordinates m0 (M k) v₁ (add_le_pow_add_succ k) (Y o)))
        (w.coordinate_measure (J k) (fun o => change_coordinate_modulus m0 (M k) (Y o)) ⊞₂ witt_lift_matrix_condition w.W (fun o => split_witt_coordinates m0 (M k) (v₁ * v' k) (Y o))) ≤ ρ)
    (X : κ → characteristic_locus → mem_of_coordinate_extension w.D q) (hX : siegel_uniformization_1 fun o k => X k o) :
    dist ((w.invariant_approximation_element unit_scale_pair_approx (fun k o => reduce_coordinates (add_le_pow_add_succ k) (X k o)) ⊞₂
          (w.invariant_approximation_element JB X ⊞₂ witt_lift_matrix_condition w.W (fun o k => integral_coordinate_lift_1 (add_le_pow_add_succ k) (v' k) (X k o)))) ⊞₂
        witt_lift_matrix_condition w.W (fun o k => split_modular_coordinates m0 (M k) v₁ (add_le_pow_add_succ k) (X k o)))
      (w.joint_coordinate_element J (fun k o => change_coordinate_modulus m0 (M k) (X k o)) ⊞₂ witt_lift_matrix_condition w.W (fun o k => split_witt_coordinates m0 (M k) (v₁ * v' k) (X k o))) ≤
      ρ * Real.sqrt (Fintype.card κ) := by
  classical
  obtain ⟨h_loc_20584, h_loc_15161⟩ := joint_iff_marginals_and_independence.1 hX
  have hcone : ∀ k, BoxCone (parameter_fiber_set w.toMaskedCoefficientBounds (X k)) := fun k => box_cone_of_observable w.toMaskedCoefficientBounds (X k)
  have hei_109 : ∀ k, siegel_uniformization_1 (fun o => reduce_coordinates (add_le_pow_add_succ k) (X k o)) := fun k =>
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (integral_coordinate_lift_relation (hA k) (hq k) (h_loc_20584 k))
  have hmid : ∀ k, siegel_uniformization_1 (fun o => change_coordinate_modulus m0 (M k) (X k o)) := fun k =>
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (change_modulus_split_witt (hA k) (hq k) (h_loc_20584 k))
  have period_pairing_add_left_1 : ∀ k, (unit_scale_pair_approx k).Y (fun o => reduce_coordinates (add_le_pow_add_succ k) (X k o)) ∈ parameter_fiber_set w.toMaskedCoefficientBounds (X k) := fun k =>
    ⟨((unit_scale_pair_approx k).fix _ (hei_109 k)).mono (fun o o' h => congrArg (reduce_coordinates (add_le_pow_add_succ k)) h), (unit_scale_pair_approx k).preserved_under_nonneg_shift _ (hei_109 k)⟩
  have hfb : ∀ k, (JB k).Y (X k) ∈ parameter_fiber_set w.toMaskedCoefficientBounds (X k) := fun k =>
    ⟨(JB k).fix _ (h_loc_20584 k), (JB k).preserved_under_nonneg_shift _ (h_loc_20584 k)⟩
  have h_loc_17884 : ∀ k {Δ : Type} (f : mem_of_coordinate_extension w.D q → Δ), witt_lift_matrix_condition w.W (fun o => f (X k o)) ∈ parameter_fiber_set w.toMaskedCoefficientBounds (X k) :=
    fun k Δ f => ⟨(bounded_parameter_set_of_loc (W := w.W) ((h_loc_15161.1 k).comp f)).mono (fun o o' h => congrArg f h),
      mem_polar_cone_of_local (W := w.W) ((h_loc_15161.1 k).comp f)⟩
  have hfm : ∀ k, w.coordinate_measure (J k) (fun o => change_coordinate_modulus m0 (M k) (X k o)) ∈ parameter_fiber_set w.toMaskedCoefficientBounds (X k) := fun k =>
    (hcone k).prime_power_fiber_scaling_finset_sum (s := Finset.univ) (u := fun τ' => (J k τ').Y (fun o => change_coordinate_modulus m0 (M k) (X k o)))
      (fun τ' _ => ⟨((J k τ').fix _ (hmid k)).mono (fun o o' h => congrArg (change_coordinate_modulus m0 (M k)) h), (J k τ').preserved_under_nonneg_shift _ (hmid k)⟩)
  have hind : ∀ {Δ : κ → Type} (f : ∀ k, mem_of_coordinate_extension w.D q → Δ k), joint_observable_condition (fun k o => f k (X k o)) := fun f =>
    _root_.com_125.joint_observable_condition.joint_observable_of_related h_loc_15161 (fun k o o' h => congrArg (f k) h)
  have height_bound_scaled_monomial : ∀ {Δ : κ → Type} (f : ∀ k, mem_of_coordinate_extension w.D q → Δ k),
      witt_lift_matrix_condition w.W (fun o k => f k (X k o)) = prime_power_fiber_scaling_finset_sum Finset.univ (fun k => witt_lift_matrix_condition w.W (fun o => f k (X k o))) := fun f =>
    (sum_character_eq_joint_condition w.toMaskedCoefficientBounds (V := fun k o => f k (X k o)) (hind f) (fun k => (h_loc_15161.1 k).comp (f k))).symm
  rw [height_bound_scaled_monomial (fun k x => integral_coordinate_lift_1 (add_le_pow_add_succ k) (v' k) x), height_bound_scaled_monomial (fun k x => split_modular_coordinates m0 (M k) v₁ (add_le_pow_add_succ k) x),
    height_bound_scaled_monomial (fun k x => split_witt_coordinates m0 (M k) (v₁ * v' k) x)]
  unfold FlatUltrafilterModel.invariant_approximation_element FlatUltrafilterModel.joint_coordinate_element
  have hT := fun k => h_loc_17884 k (integral_coordinate_lift_1 (add_le_pow_add_succ k) (v' k))
  have hC := fun k => h_loc_17884 k (split_modular_coordinates m0 (M k) v₁ (add_le_pow_add_succ k))
  have hR := fun k => h_loc_17884 k (split_witt_coordinates m0 (M k) (v₁ * v' k))
  have h_le_5528 := fun k => (hcone k).box _ (hfb k) _ (hT k)
  have h_loc_340 := fun k => (hcone k).box _ (period_pairing_add_left_1 k) _ (h_le_5528 k)
  rw [sum_character_add w.toMaskedCoefficientBounds h_loc_15161 _ _ hfb hT, sum_character_add w.toMaskedCoefficientBounds h_loc_15161 _ _ period_pairing_add_left_1 h_le_5528,
    sum_character_add w.toMaskedCoefficientBounds h_loc_15161 _ _ h_loc_340 hC, sum_character_add w.toMaskedCoefficientBounds h_loc_15161 _ _ hfm hR]
  have hsq := dist_sum_sq_eq_sum w.toMaskedCoefficientBounds h_loc_15161 _ _ (fun k => (hcone k).box _ (h_loc_340 k) _ (hC k))
    (fun k => (hcone k).box _ (hfm k) _ (hR k))
  have hk := fun k => h_loc_19636 k (X k) (h_loc_20584 k)
  rcases isEmpty_or_nonempty κ with he | eva_108
  · have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq.trans (by simp))
    rw [h0]; simp
  · obtain ⟨k₀⟩ := eva_108
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle := hsq.le.trans (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card κ * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card κ) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end com_125.Field.Quantitative_1
