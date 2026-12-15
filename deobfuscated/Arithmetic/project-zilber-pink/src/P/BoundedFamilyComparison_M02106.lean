module
public import P.FiltrationEstimateOfIndep_M42752
public import P.WeightDifferenceBound_M24660
public import P.BilinearFormLowerBound_M98193
public import P.IndependentPairApproximation_M21134
public import P.ExistsUniformWeightPowerBound_M89921
public import P.EventFunctionalMono_M01722
public import P.MatrixBoundsOfEntrywiseApprox_M79006
public import P.FinsetSumCharacterCongr_M50030
public import P.SumIteratesEqIterateSum_M44202
public import P.MaximalIdealMapFixed_M66853

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L}
  {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem distance_sum_bound {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} (l : List ι) (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem bounded_family_comparison {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact distance_sum_bound _ _ _

private theorem foldr_eq_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} (l : List ι) (z : W.M.F)
    (u : ι → W.M.F) : (l.map fun i => matrix_family_bilinear_form z (u i)).sum ≤ matrix_family_bilinear_form z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (pairing_box_add_of_opposite _ _ _)

private theorem bilinear_form_le_sum_form {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (z : W.M.F) : ∑ i ∈ s, matrix_family_bilinear_form (u i) z ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s u) z := by
  rw [matrix_family_pairing_comm]
  simp_rw [matrix_family_pairing_comm (u _) z]
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact foldr_eq_sum _ _ _

private theorem conjugate_disagreement_le {m : ℕ} (X X' : characteristic_locus → mem_of_coordinate_extension w.D m) :
    thi_100 (fun o => w.conjugate_integer_family β X o ≠ w.conjugate_integer_family β X' o) ≤ thi_100 (fun o => X o ≠ X' o) :=
  Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o h heq => h (by simp only [FlatUltrafilterModel.conjugate_integer_family]; rw [heq])

private theorem bounded_parameter_set_zero_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : W.M.F) :=
  fun g _ => pri_109 g

theorem FlatUltrafilterModel.indexed_filtration_entropy_estimate {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (hc : w.extension_set_of_finset ≤ sc.T)
    (X X' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, characteristic_locus → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : siegel_uniformization_1 fun o α => (X α o, W α o))
    (hX' : ∀ α, siegel_uniformization_1 (X' α)) (κ : ∀ α, Δ α → 𝓞 L) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, (Fintype.card w.D : ℝ) * basis_coordinate_size (w.is_transcendence_basis_sum_elim β) (κ α d) ≤ τ₀ * q α)
    (hpr : ∀ α, thi_100 (fun o => X' α o ≠ w.galois_translate β (X α) (fun o => κ α (W α o)) o) ≤ τ₀) :
    dist (w.invariant_approximation_element J X' ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o)) (w.invariant_approximation_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o)) ≤
      Fintype.card σ * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, h_loc_23300⟩ := joint_iff_marginals_and_independence.1 hU
  have h_loc_20584 : ∀ α, siegel_uniformization_1 (X α) := fun α => (uniform_pair_iff.1 (hV1 α)).1
  have h_le_4685 : ∀ α, siegel_uniformization_1 (W α) := fun α => (uniform_pair_iff.1 (hV1 α)).2.1
  have h_le_2645 : ∀ α, Indep (X α) (W α) := fun α => (uniform_pair_iff.1 (hV1 α)).2.2
  have h_loc_13070 : ∀ α, siegel_uniformization_1 (w.galois_translate β (X α) (fun o => κ α (W α o))) := fun α =>
    (Indep.finite_polynomial_system_estimate (h_loc_20584 α) (h_le_2645 α) fun d => Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim β) (q α) (κ α d))).1
  have hΦ : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by unfold exists_uniform_approximation_exponent; positivity
  have h_loc_17559 : joint_observable_condition W := characteristic_family_postcomp h_loc_23300 fun α => Prod.snd
  have h_le_891 : witt_lift_matrix_condition w.W (fun o α => W α o) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.W (W α) := by
    have h := iterate_reindex w.W ⟨(2 : L), two_ne_zero, by norm_num⟩ h_loc_17559 (fun α => (h_le_4685 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold exists_iterate_close_to_constant
    refine finset_sum_character_congr_1 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, mem_polar_cone_1 (witt_lift_matrix_condition w.W (W α)) ∧ bou_100 (fun o => (X α o, W α o)) (witt_lift_matrix_condition w.W (W α)) := fun α =>
    ⟨mem_polar_cone_of_local (h_le_4685 α).1, (bounded_parameter_set_of_loc (h_le_4685 α).1).mono fun o o' h => congrArg Prod.snd h⟩
  have blo_104 : ∀ α, mem_polar_cone_1 ((J α).Y (X α)) ∧ bou_100 (fun o => (X α o, W α o)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toEquivariantApproximation.preserved_under_nonneg_shift _ (h_loc_20584 α), ((J α).toEquivariantApproximation.fix _ (h_loc_20584 α)).mono fun o o' h => congrArg Prod.fst h⟩
  have h_loc_16190 : ∀ α, mem_polar_cone_1 ((J α).Y (w.galois_translate β (X α) (fun o => κ α (W α o)))) ∧
      bou_100 (fun o => (X α o, W α o)) ((J α).Y (w.galois_translate β (X α) (fun o => κ α (W α o)))) := fun α =>
    ⟨(J α).toEquivariantApproximation.preserved_under_nonneg_shift _ (h_loc_13070 α), ((J α).toEquivariantApproximation.fix _ (h_loc_13070 α)).mono fun o o' h => by
      have h1 : X α o = X α o' := congrArg Prod.fst h
      have h2 : W α o = W α o' := congrArg Prod.snd h
      simp only [FlatUltrafilterModel.galois_translate, h1, h2]⟩
  have tendsto_inv_pow_at_top_zero := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) h_loc_23300 blo_104 hF
  have r1 := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) h_loc_23300 h_loc_16190 hF
  calc dist (w.invariant_approximation_element J X' ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o)) (w.invariant_approximation_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o))
      ≤ dist (w.invariant_approximation_element J X' ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o))
          (w.invariant_approximation_element J (fun α => w.galois_translate β (X α) (fun o => κ α (W α o))) ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o)) +
        dist (w.invariant_approximation_element J (fun α => w.galois_translate β (X α) (fun o => κ α (W α o))) ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o))
          (w.invariant_approximation_element J X ⊞₂ witt_lift_matrix_condition w.W (fun o α => W α o)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold FlatUltrafilterModel.invariant_approximation_element
        refine (bounded_family_comparison _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w (J α) hc (J α) (hX' α) (h_loc_13070 α) h_loc_6163
          ((conjugate_disagreement_le w _ _).trans (hpr α))
      · rw [h_le_891]
        unfold FlatUltrafilterModel.invariant_approximation_element
        rw [tendsto_inv_pow_at_top_zero.1, r1.1]
        refine (bounded_family_comparison _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((entropy_le_log_card_of_loc (h_le_4685 α).1).trans (hΔ α)).trans sc.cubic_splitting_bound
        exact FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 w (J α) hc (h_loc_20584 α) (h_le_4685 α).1 (h_le_2645 α) hH (κ α) h_loc_6163 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem FlatUltrafilterModel.siegel_uniformization_comparison_1 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (hc : w.extension_set_of_finset ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hX : ∀ α, siegel_uniformization_1 (X α))
    (hX' : ∀ α, siegel_uniformization_1 (X' α)) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4) (hpr : ∀ α, thi_100 (fun o => X α o ≠ X' α o) ≤ τ₀) :
    dist (w.weighted_approximation_family J s X) (w.weighted_approximation_family J s X') ≤
      Fintype.card σ * s₀ * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold FlatUltrafilterModel.weighted_approximation_family
  refine (bounded_family_comparison _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.ramification_index_pos
    unfold exists_uniform_approximation_exponent
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [MetricCone.dist_smul_smul]
        have h1 := FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w (J α) hc (J α) (hX α) (hX' α) h_loc_6163
          ((conjugate_disagreement_le w _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem FlatUltrafilterModel.siegel_filtered_generator_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (hc : w.extension_set_of_finset ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hX : ∀ α, siegel_uniformization_1 (X α))
    (B : FilteredNilpotentGenerators) (hB : isi_100 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * weight_family_integral sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      matrix_family_bilinear_form (w.weighted_approximation_family J s X) (B.exi_106 w.W) := by
  unfold FlatUltrafilterModel.weighted_approximation_family
  refine le_trans ?_ (bilinear_form_le_sum_form _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.ramification_index_pos
    positivity
  calc -(∑ α, (s α : ℝ) * weight_family_integral sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-weight_family_integral sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, matrix_family_bilinear_form (s α • (J α).Y (X α)) (B.exi_106 w.W) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [bilinear_form_smul_left]
        have h1 := FlatUltrafilterModel.InvariantPairApproximation.integral_bilinear_lower_bound w (J α) hc (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem FlatUltrafilterModel.localized_filtration_lower_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (hc : w.extension_set_of_finset ≤ sc.T)
    (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hX : ∀ α, siegel_uniformization_1 (X α)) {Δ : Type} (Z : characteristic_locus → Δ) (int_109 : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ matrix_family_bilinear_form (w.invariant_approximation_element J X) (witt_lift_matrix_condition w.W Z) := by
  unfold FlatUltrafilterModel.invariant_approximation_element
  refine le_trans ?_ (bilinear_form_le_sum_form _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w (J α) hc (hX α) int_109 hH

theorem FlatUltrafilterModel.invariant_pair_family_bound {b a c : σ → ℕ → ℝ → ℝ≥0} {exponents specialize_first_variable : σ → ℕ} [∀ α, NeZero (exponents α)] [∀ α, NeZero (specialize_first_variable α)]
    (J : ∀ α, w.InvariantPairApproximation sc β (q α) (b α)) (hc : w.extension_set_of_finset ≤ sc.T) (MatrixParameterBounds : ∀ α, w.InvariantPairApproximation sc β (exponents α) (a α))
    (local_section_transform : ∀ α, w.InvariantPairApproximation sc β (specialize_first_variable α) (c α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    (X Z : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (U₀ : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (specialize_first_variable α))
    (hU : siegel_uniformization_1 fun o α => (Z α o, U₀ α o, upper_half_plane_quadruple α o))
    (h_loc_16121 : ∀ α, observable_relation (X α) (fun o => (Z α o, U₀ α o, upper_half_plane_quadruple α o))) (hXY : ∀ α, siegel_uniformization_1 (exi_114 (X α) (upper_half_plane_quadruple α)))
    {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4)
    (hpr : ∀ α, thi_100 (fun o => w.conjugate_integer_family β (X α) o ≠ w.conjugate_integer_family β (Z α) o + w.conjugate_integer_family β (U₀ α) o) ≤ τ₀) :
    ∑ α, (s α : ℝ) * profile_comparison sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      matrix_family_bilinear_form (w.invariant_approximation_element J X) ((w.weighted_approximation_family MatrixParameterBounds s U₀ ⊞₂ w.weighted_approximation_family local_section_transform s upper_half_plane_quadruple) ⊞₂ exists_iterate_close_to_constant w.W Z s) := by
  haveI : w.W.IsDense := w.toMaskedCoefficientBounds.toExt.is_dense_of_hypotheses
  obtain ⟨pol_110, h_loc_20356⟩ := joint_iff_marginals_and_independence.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.ramification_index_pos
    unfold exists_uniform_approximation_exponent
    positivity
  have height_bound_scaled_monomial : ∀ x y : w.W.M.F, mem_polar_cone_1 x → mem_polar_cone_1 y → mem_polar_cone_1 (x ⊞₂ y) := (com_125.Field.Ext.polar_cone_smul_add w.toMaskedCoefficientBounds.toExt).2.1
  have h_loc_20584 : ∀ α, siegel_uniformization_1 (X α) := fun α => (uniform_pair_iff.1 (hXY α)).1
  have h_loc_8499 : ∀ α, siegel_uniformization_1 (Z α) := fun α => (uniform_pair_iff.1 (pol_110 α)).1
  have h_loc_18138 : ∀ α, siegel_uniformization_1 (U₀ α) := fun α => (uniform_pair_iff.1 (uniform_pair_iff.1 (pol_110 α)).2.1).1
  have h_loc_17406 : ∀ α, siegel_uniformization_1 (upper_half_plane_quadruple α) := fun α => (uniform_pair_iff.1 (uniform_pair_iff.1 (pol_110 α)).2.1).2.1
  have hA : ∀ α, mem_polar_cone_1 (s α • (MatrixParameterBounds α).Y (U₀ α)) ∧
      bou_100 (fun o => (Z α o, U₀ α o, upper_half_plane_quadruple α o)) (s α • (MatrixParameterBounds α).Y (U₀ α)) := fun α =>
    ⟨((MatrixParameterBounds α).toEquivariantApproximation.preserved_under_nonneg_shift _ (h_loc_18138 α)).smul _,
      (ModularMeasure_3.bounded_and_zero_smul ((MatrixParameterBounds α).toEquivariantApproximation.fix _ (h_loc_18138 α)) _).mono fun o o' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, mem_polar_cone_1 (s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) ∧
      bou_100 (fun o => (Z α o, U₀ α o, upper_half_plane_quadruple α o)) (s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) := fun α =>
    ⟨((local_section_transform α).toEquivariantApproximation.preserved_under_nonneg_shift _ (h_loc_17406 α)).smul _,
      (ModularMeasure_3.bounded_and_zero_smul ((local_section_transform α).toEquivariantApproximation.fix _ (h_loc_17406 α)) _).mono fun o o' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, mem_polar_cone_1 (s α • witt_lift_matrix_condition w.W (Z α)) ∧
      bou_100 (fun o => (Z α o, U₀ α o, upper_half_plane_quadruple α o)) (s α • witt_lift_matrix_condition w.W (Z α)) := fun α =>
    ⟨(mem_polar_cone_of_local (h_loc_8499 α).1).smul _,
      (ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc (h_loc_8499 α).1) _).mono fun o o' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, mem_polar_cone_1 (s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) ∧
      bou_100 (fun o => (Z α o, U₀ α o, upper_half_plane_quadruple α o)) (s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) := fun α =>
    ⟨height_bound_scaled_monomial _ _ (hA α).1 (hC α).1, ModularMeasure_3.exists_uniform_witt_bound_1 (hA α).2 (hC α).2⟩
  have h_loc_355 : ∀ α, mem_polar_cone_1 ((s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) ⊞₂ s α • witt_lift_matrix_condition w.W (Z α)) ∧
      bou_100 (fun o => (Z α o, U₀ α o, upper_half_plane_quadruple α o))
        ((s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) ⊞₂ s α • witt_lift_matrix_condition w.W (Z α)) := fun α =>
    ⟨height_bound_scaled_monomial _ _ (hAC α).1 (hF α).1, ModularMeasure_3.exists_uniform_witt_bound_1 (hAC α).2 (hF α).2⟩
  have blo_104 : ∀ α, mem_polar_cone_1 ((J α).Y (X α)) ∧ bou_100 (fun o => (Z α o, U₀ α o, upper_half_plane_quadruple α o)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toEquivariantApproximation.preserved_under_nonneg_shift _ (h_loc_20584 α), ((J α).toEquivariantApproximation.fix _ (h_loc_20584 α)).mono (h_loc_16121 α)⟩
  have r1 := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) h_loc_20356 hA hC
  have r2 := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) h_loc_20356 hAC hF
  have add_le_mul_add_div := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) h_loc_20356 blo_104 h_loc_355
  have key : ∀ α, (s α : ℝ) * profile_comparison sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      matrix_family_bilinear_form ((J α).Y (X α)) ((s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) ⊞₂ s α • witt_lift_matrix_condition w.W (Z α)) := by
    intro α
    obtain ⟨map_zeta_ratio, hUY, h_loc_18991⟩ := uniform_pair_iff.1 (pol_110 α)
    have h_loc_10666 : siegel_uniformization_1 (exi_114 (Z α) (U₀ α)) :=
      uniform_pair_iff.2 ⟨map_zeta_ratio, h_loc_18138 α, h_loc_18991.mono (fun _ _ h => h) fun o o' h => congrArg Prod.fst h⟩
    have hg := weight_difference_bound_1 w (J α) hc (MatrixParameterBounds α) (s α) h_loc_10666 (h_loc_20584 α) h_loc_6163 (hpr α)
    have h_loc_20310 : mem_polar_cone_1 (s α • witt_lift_matrix_condition w.W (Z α)) := (mem_polar_cone_of_local (h_loc_8499 α).1).smul _
    have h_finite_2 : bou_100 (exi_114 (U₀ α) (upper_half_plane_quadruple α)) (s α • (MatrixParameterBounds α).Y (U₀ α)) :=
      (ModularMeasure_3.bounded_and_zero_smul ((MatrixParameterBounds α).toEquivariantApproximation.fix _ (h_loc_18138 α)) _).mono fun o o' h => congrArg Prod.fst h
    have hCf : bou_100 (exi_114 (U₀ α) (upper_half_plane_quadruple α)) (s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) :=
      (ModularMeasure_3.bounded_and_zero_smul ((local_section_transform α).toEquivariantApproximation.fix _ (h_loc_17406 α)) _).mono fun o o' h => congrArg Prod.snd h
    have twisted_real_part_cosine_bound : (s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) ⊞₂ s α • witt_lift_matrix_condition w.W (Z α) =
        s α • (local_section_transform α).Y (upper_half_plane_quadruple α) ⊞₂ (s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • witt_lift_matrix_condition w.W (Z α)) := by
      rw [binary_sum_comm _ (s α • witt_lift_matrix_condition w.W (Z α)), binary_sum_comm (s α • (MatrixParameterBounds α).Y (U₀ α)),
        ModularMeasure_3.independent_parameter_bound h_loc_18991 h_loc_20310 (ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc (h_loc_8499 α).1) _) hCf h_finite_2,
        binary_sum_comm (s α • witt_lift_matrix_condition w.W (Z α))]
    have h_le_1955 : mem_polar_cone_1 (s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) := ((local_section_transform α).toEquivariantApproximation.preserved_under_nonneg_shift _ (h_loc_17406 α)).smul _
    have analytic_geometry : matrix_family_bilinear_form (s α • (local_section_transform α).Y (upper_half_plane_quadruple α)) ((J α).Y (X α)) = 0 := by
      have hi := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep (W := w.W) (uniform_pair_iff.1 (hXY α)).2.2.symm (y := 0) h_le_1955
        (ModularMeasure_3.bounded_and_zero_smul ((local_section_transform α).toEquivariantApproximation.fix _ (h_loc_17406 α)) _) (bounded_parameter_set_zero_1 _) ((J α).toEquivariantApproximation.fix _ (h_loc_20584 α))
      rwa [box_zero_eq_top, bilinear_form_zero_left] at hi
    rw [twisted_real_part_cosine_bound]
    have h1 := pairing_box_add_of_opposite ((J α).Y (X α)) (s α • (local_section_transform α).Y (upper_half_plane_quadruple α))
      (s α • (MatrixParameterBounds α).Y (U₀ α) ⊞₂ s α • witt_lift_matrix_condition w.W (Z α))
    rw [matrix_family_pairing_comm _ (s α • (local_section_transform α).Y (upper_half_plane_quadruple α)), analytic_geometry, zero_add] at h1
    have h3 : (s α : ℝ) * (10000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
        s₀ * (10000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE
    have h4 : (s α : ℝ) * profile_comparison sc.n (b α) (a α) -
        10000 * (s α : ℝ) * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) =
        (s α : ℝ) * profile_comparison sc.n (b α) (a α) -
          (s α : ℝ) * (10000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) := by ring
    linarith
  unfold FlatUltrafilterModel.invariant_approximation_element FlatUltrafilterModel.weighted_approximation_family exists_iterate_close_to_constant
  rw [r1.1, r2.1, add_le_mul_add_div.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end com_125.Field.Quantitative_1
