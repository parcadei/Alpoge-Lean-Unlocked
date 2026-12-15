module
public import P.FiniteMeasureScaleBounds_M03453
public import P.LatticePointZeroOne_M61340
public import P.PowLeExpMul_M53659
public import P.FiniteLogComplexityBoundHolds_M66872
public import P.FiniteLogScaleConditionHolds_M72259
public import P.CardCoordinateMemMulModulus_M09853
public import P.FiniteMeasureEstimate_M10273
public import P.FiltrationEstimateOfIndep_M18884
public import P.CardPiZmod_M77798

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def residue_measure_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {q₁ measure_index_size q₂ : ℕ} [NeZero q₁] [NeZero measure_index_size] [NeZero q₂] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ measure_index_size → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z → scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
      ∀ ζ₂ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₂ ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ₂ x)) →
        Le combine_residue_families_1 (change_siegel_modulus h measure_index_size R₀ (Inv_100.wei_100 fun x => (ζ x).toInv_100)) (Inv_100.wei_100 fun x => (ζ₂ x).toInv_100)
          ((C * prime_power_residue_family_condition.neg_mul_error_bound sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

set_option maxHeartbeats 800000 in
theorem finite_log_estimate_holds : residue_measure_condition := by
  obtain ⟨isa_101, CA, hCA, hA⟩ := FiniteMeasureSum_2.finite_log_complexity_bound_holds
  obtain ⟨coordinate_transform, finite_size_condition_1, hCB, hB⟩ := ModularCountingMeasure.finite_log_scale_condition_holds
  obtain ⟨block_matrix_complexity_bound, extend_local_section, hCE, hE⟩ := FiniteIndexMeasure.finite_measure_estimate_4
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := FiniteMeasureSpace_1.finite_exponential_estimate_1 finite_size_condition_1
  refine ⟨max isa_101 (max coordinate_transform (max continuous_dbar_norm_sq_sum block_matrix_complexity_bound)), CA + 2 * finite_size_condition_1 + extend_local_section, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc q₁ measure_index_size q₂ _ _ _ R₀ hN hR hq₁ hq₂ hz₁ hz₂ h_loc_12021 hR₀ h_loc_13880 ζ hζ ζ₂ hζ₂
  have hRA := FiniteMeasureScaleBounds.mono (le_max_left _ _) hR
  have h_loc_13832 := FiniteMeasureScaleBounds.mono (le_max_of_le_right (le_max_left _ _)) hR
  have h_loc_13804 := FiniteMeasureScaleBounds.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR
  have hRE := FiniteMeasureScaleBounds.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hR
  have hbij : ∀ d : ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => q₂),
      Function.Bijective fun b : ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => measure_index_size) => combine_residue_families_1 b d := by
    intro d
    refine ⟨fun a b hab => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod measure_index_size), funext fun α => ?_⟩⟩
    · have := congrFun hab α
      simpa [combine_residue_families_1] using this
    · simp [combine_residue_families_1]
  by_cases first_period_eq : Fintype.card (AdmissibleScale Φ β r) = 0
  · haveI : IsEmpty (AdmissibleScale Φ β r) := Fintype.card_eq_zero_iff.mp first_period_eq
    refine ⟨hbij, fun A X _ => ?_⟩
    have hA : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) = 0 := by rw [first_period_eq]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr first_period_eq
  obtain ⟨Q₂, Q, RationalGradedStabilizer, h_loc_5132, h_ne_zero_368, h_loc_5008, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility, number_field_eq, algebra_identity_eq_1, exponent_condition, card_budget_le, height_mul_size_le, h_loc_16737, h_arg_9075, h_le_3033, blo_104⟩ :=
    hD hN h_loc_13804 hq₁ hq₂ hz₁ hz₂ h_loc_12021
  haveI : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  haveI : NeZero RationalGradedStabilizer := ⟨h_loc_5008.ne'⟩
  obtain ⟨J⟩ := blo_104
  have h_loc_14464 := hA hN hRA m1 dot_product_singleton_words linear_independence_eq number_field_eq algebra_identity_eq_1 height_mul_size_le h_loc_16737 h_arg_9075 core_condition_22 hz₂ h_le_3033 hR₀ h_loc_13880 J ζ₂ hζ₂
  have h_loc_12512 := hB hN h_loc_13832 hM1 m1 hq₁ ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 linear_independence_eq analytic_compatibility number_field_eq algebra_identity_eq_1 hz₁ exponent_condition card_budget_le h_loc_12021 hR₀ h_loc_13880 J ζ hζ
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hn : SquareCornerBounds (square_corner_bounds_map 1 Prod.fst (exi_108 (fun p : (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) ×
        (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size) => combine_residue_families_1 p.1 p.2)
        (FiniteResidueWeights_1.combine_coordinates_pair_uniform (q := fun _ : AdmissibleScale Φ β r => Q) (fun _ => measure_index_size))
        (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))))
      (square_corner_bounds_map 1 Prod.fst (exi_108 Prod.snd snd_projection_condition (change_siegel_modulus h measure_index_size R₀ (Inv_100.wei_100 fun x => (ζ x).toInv_100))))
      (finite_size_condition_1 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
    intro X hX
    have h1 := h_loc_12512 (fun o => (X o).1) (fun o => (X o).2) hX
    show dist ((change_siegel_modulus h Q R₀ _).Y (fun o => combine_residue_families_1 (X o).1 (X o).2) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (X o).1))
      ((change_siegel_modulus h measure_index_size R₀ _).Y (fun o => (X o).2) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (X o).1)) ≤ _
    simpa only [one_smul] using h1
  have h_le_4631 : 0 ≤ Real.log (RationalGradedStabilizer : ℝ) := Real.log_nonneg (by exact_mod_cast h_loc_5008)
  have h_loc_12097 : Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) = Fintype.card (AdmissibleScale Φ β r) * Real.log RationalGradedStabilizer := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMod := analytic_bounds_change_modulus (q' := Q) hN.h_pos hN.one_le_rank R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100) le_rfl
  have first_period_eq : (0 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) := by rw [h_loc_12097]; positivity
  have hS1 : Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) ≤ Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_loc_12097]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) first_period_eq
  have h_loc_7240 := hE hN hRE hM1 hS0 hS1
  have hTm : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg adj_101.le]; norm_cast
  have ht : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * measure_index_size := by
    rw [hTm, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hq₂
  have hτ := ResidueSetBounds.card_box_pairs_bound (σ := AdmissibleScale Φ β r) (Q := Q) (measure_index_size := measure_index_size) (q₂ := q₂) ht
  have h_le_4907 : 0 ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) := by positivity
  have hτ1 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    have hc := hR.card_le
    have h2 : sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add adj_101]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)
    calc (Fintype.card (AdmissibleScale Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := h2
  have hdesc := comparison_of_bijective_action (act := combine_residue_families_1) (act' := combine_residue_families_1) hbij
    (FiniteResidueWeights_1.combine_coordinates_pair_uniform (q := fun _ : AdmissibleScale Φ β r => Q) (fun _ => measure_index_size)) 1 hn hMod h_le_4907 hτ1 (by convert hτ using 2 <;> simp) h_loc_14464
  refine ⟨hdesc.1, fun A X h_le_5470 => (hdesc.2 A X h_le_5470).trans ?_⟩
  have hη : 0 ≤ η := hN.inv_sq_pos.le
  have hx : 0 ≤ (2 * finite_size_condition_1 + extend_local_section) * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [h_loc_7240, hx]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
