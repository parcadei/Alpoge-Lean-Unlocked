module
public import P.FiniteMeasureScaleBounds_M03453
public import P.TransformRootCertificateCoordinates_M48431
public import P.ExistsChartForParameterFiber_M97304
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UniformFamilyValueEqZero_M06797
public import P.FrameMassUnionLeSum_M72227
public import P.NonnegativeFamilyBoundSmul_M95639

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def residue_measure_condition_11 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q h_loc_22155 Q₂ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero h_loc_22155] [NeZero Q₂] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q₂ ≤ h_loc_22155 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → h_arg_10194 ≤ Real.log h_loc_22155 → Real.log h_loc_22155 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), ∀ J₂ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc h_loc_22155 ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ (v : Fin 3) (A : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)
          (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size), siegel_uniformization_1 (fun o => (A o, (B' o, Z o))) →
          dist (((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A) ⊞₂ ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o)))) (((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A) ⊞₂ ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (A o) (combine_residue_families_1 (B' o) (Z o))))) ≤ C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ)

set_option maxHeartbeats 800000 in
theorem finite_polynomial_system_estimate : residue_measure_condition_11 := by
  obtain ⟨submodule_size_bound, hK⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.finite_measure_bounds_of_scale_parameters
  obtain ⟨coordinate_field_const, CP, hP⟩ := FiniteFieldMeasures.finite_log_estimate_1
  refine ⟨max submodule_size_bound coordinate_field_const, 4 + |CP|, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q h_loc_22155 Q₂ measure_index_size _ _ _ _ _ hN hR h_le_4957 h_arg_6469 hY h_loc_969 hl h_le_8002 hl₂ h_arg_389
    J J₂ v A B' Z hU
  have hRK := hR.mono (le_max_left submodule_size_bound coordinate_field_const)
  have h_inj_100 := hR.mono (le_max_right submodule_size_bound coordinate_field_const)
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_6464 : Real.log h_loc_22155 ≤ US := by linarith
  set B : characteristic_locus → ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q) := fun o => combine_residue_families_1 (B' o) (Z o) with h_arg_4920
  have hAB : siegel_uniformization_1 fun o => (A o, B o) := by
    let e : (ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂)) × ((ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q)) ×
        (ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => measure_index_size))) ≃
        ((ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q₂)) × (ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q))) ×
          (ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => measure_index_size)) :=
      { toFun := fun p => ((p.1, combine_residue_families_1 p.2.1 p.2.2), p.2.2)
        invFun := fun p => (p.1.1, (fun α => p.1.2 α - ((p.2 α).val : ZMod Q), p.2))
        left_inv := fun p => Prod.ext rfl (Prod.ext (funext fun α => by simp [combine_residue_families_1]) rfl)
        right_inv := fun p => Prod.ext (Prod.ext rfl (funext fun α => by simp [combine_residue_families_1])) rfl }
    have h2 : siegel_uniformization_1 fun o => ((A o, B o), Z o) := siegel_uniformization_1.comp hU (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
    exact ((uniform_pair_iff (E := fun o => (A o, B o)) (E' := Z)).1 h2).1
  have hA : siegel_uniformization_1 A := ((uniform_pair_iff (E := A) (E' := B)).1 hAB).1
  have hB : siegel_uniformization_1 B := ((uniform_pair_iff (E := A) (E' := B)).1 hAB).2.1
  have hAB' : siegel_uniformization_1 fun o => combine_residue_families_1 (A o) (B o) :=
    siegel_uniformization_translate hAB (fun b : ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q) => fun α => ((b α).val : ZMod Q₂))
  by_cases first_period_eq : Fintype.card (AdmissibleScale Φ β r) = 0
  · haveI : IsEmpty (AdmissibleScale Φ β r) := Fintype.card_eq_zero_iff.mp first_period_eq
    rw [FiniteMeasure_2.uniform_family_value_eq_zero _ A hA, FiniteMeasure_2.uniform_family_value_eq_zero _ B hB,
      FiniteMeasure_2.uniform_family_value_eq_zero _ _ hAB', dist_self]
    simp [first_period_eq]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr first_period_eq)
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := hK hN hRK hl h_le_8002 J
  obtain ⟨h_arg_3655, h_arg_9630⟩ := hK hN hRK hl₂ h_le_6464 J₂
  clear hK
  have hρ : ((scale_threshold β r : ℝ≥0) : ℝ) ≠ 0 := by
    have : scale_threshold β r ≠ 0 := by
      unfold scale_threshold
      have := hN.one_le_rank
      omega
    exact_mod_cast this
  have h_loc_19040 : ∀ {q h_arg_12945 : ℕ} [NeZero q] [NeZero h_arg_12945]
      (h_loc_9413 : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc h_arg_12945 ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η))
      (h_arg_14618 : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc h_arg_12945 (ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      FiniteIndexData.SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (h_loc_9413 x).toEquivariantApproximation.toInv_100)) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) h_arg_14618)
          ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) →
        FiniteIndexData.SquareCornerBounds (change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset v)) q (Inv_100.wei_100 fun x => (h_loc_9413 x).toEquivariantApproximation.toInv_100))
          (Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹)
            (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => q) (some (projective_residue_finset v)) (2 * r : ℝ≥0) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) h_arg_14618)))
          (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
    intro q h_arg_12945 _ _ h_loc_9413 h_arg_14618 h_le_8361 X hX
    have hn := FiniteIndexData.SquareCornerBounds.smul ((scale_threshold β r : ℝ≥0)⁻¹)
      (complex_period_condition.square_corner_comparison (q' := fun _ : AdmissibleScale Φ β r => q) (some (projective_residue_finset v)) (2 * r : ℝ≥0) h_le_8361)
    have h_loc_24594 : (scale_threshold β r : ℝ) ≠ 0 := by exact_mod_cast hρ
    refine (hn X hX).trans (le_of_eq ?_)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h_loc_24594, one_mul]
  have hS := hP hN h_inj_100 h_le_4957 h_arg_6469 hY h_loc_969 hl h_le_8002 hl₂ h_le_6464 invariant_pair_approx h_arg_3655 v A B hAB
  clear hP
  set h_loc_2704 : ℝ≥0 := (scale_threshold β r : ℝ≥0)⁻¹ with h_integrable_55
  set x₂ := (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q₂) (some (projective_residue_finset v)) (2 * r : ℝ≥0) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) h_arg_3655)).Y A
  set y₁ := (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)).Y B
  set y₂ := (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q₂) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
    (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) h_arg_3655)).Y (fun o => combine_residue_families_1 (A o) (B o))
  have h_le_5827 : (h_loc_2704 : ℝ) ≤ 1 := by
    rw [h_integrable_55, NNReal.coe_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ scale_threshold β r := by
      unfold scale_threshold
      have := hN.one_le_rank
      omega
    exact_mod_cast this
  have hmid : dist (h_loc_2704 • x₂ ⊞₂ h_loc_2704 • y₁) (h_loc_2704 • x₂ ⊞₂ h_loc_2704 • y₂) ≤ |CP| * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    rw [← MetricCone.smul_metric_cone_box, ← MetricCone.smul_metric_cone_box, MetricCone.dist_smul_smul_1]
    have h0 : 0 ≤ dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) := dist_nonneg
    calc (h_loc_2704 : ℝ) * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) ≤ 1 * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) :=
          mul_le_mul_of_nonneg_right h_le_5827 h0
      _ ≤ CP * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by rw [one_mul]; exact hS
      _ ≤ |CP| * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
  have h_le_1171 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg (by linarith) _
  set M := Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) with hM
  set a := (change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A
    with ha
  set b := (change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y B
    with hb
  set c := (change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y
    (fun o => combine_residue_families_1 (A o) (B o)) with hc
  have n₁ : dist b (h_loc_2704 • y₁) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * M := h_loc_19040 J invariant_pair_approx h_loc_16190 B hB
  have n₂ : dist a (h_loc_2704 • x₂) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * M := h_loc_19040 J₂ h_arg_3655 h_arg_9630 A hA
  have n₃ : dist c (h_loc_2704 • y₂) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * M := h_loc_19040 J₂ h_arg_3655 h_arg_9630 _ hAB'
  have h_le_7173 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * M ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * M := mul_le_mul_of_nonneg_right h_le_1171 (Real.sqrt_nonneg _)
  have submodule_criterion : |CP| * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ |CP| * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h_le_2983 hM1) (abs_nonneg _)
  have hsplit : (4 + |CP|) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * M = 4 * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * M) + |CP| * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * M) := by ring
  calc dist (a ⊞₂ b) (a ⊞₂ c)
      ≤ dist (a ⊞₂ b) (h_loc_2704 • x₂ ⊞₂ h_loc_2704 • y₁) + dist (h_loc_2704 • x₂ ⊞₂ h_loc_2704 • y₁) (h_loc_2704 • x₂ ⊞₂ h_loc_2704 • y₂) +
          dist (h_loc_2704 • x₂ ⊞₂ h_loc_2704 • y₂) (a ⊞₂ c) := dist_triangle4 _ _ _ _
    _ ≤ (dist a (h_loc_2704 • x₂) + dist b (h_loc_2704 • y₁)) + |CP| * prime_power_residue_family_condition.neg_mul_error_bound sc 5 +
          (dist (h_loc_2704 • x₂) a + dist (h_loc_2704 • y₂) c) :=
        add_le_add_three (MetricCone.dist_translate_scaled_sum _ _ _ _) hmid (MetricCone.dist_translate_scaled_sum _ _ _ _)
    _ ≤ (4 + |CP|) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * M := by
        rw [dist_comm (h_loc_2704 • x₂) a, dist_comm (h_loc_2704 • y₂) c, hsplit]
        linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
