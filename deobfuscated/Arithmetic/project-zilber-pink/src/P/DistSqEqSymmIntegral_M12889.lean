module
public import P.IsTranscendenceBasisSumElim_M90161
import P.SublatticeWeightTop_M83406
import P.FiltrationDegreeResidual_M68759
import P.LintegralWeightedMeasureLe_M36691
import P.BoundedFiltration_M26432
import P.GeneratedSublatticeSinf_M46035
import P.ExistsMaximalIdealOfValuation_M27479
import P.ResidueMapPreservesInvariants_M61309
import P.PrimeWeightBoundOfUniformEstimate_M53282
import P.BinarySumComm_M19347
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.FiltrationLevelConditionBoundedFiltrat_M52114

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.PlaceMeasure_4
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) {y z : h.W.M.F}

theorem diagonal_mass_eq_one : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans h.W.mass

theorem paired_integral_eq_one (q : PadicComplexValuation L) : Ari_102.paired_integrals_eq_diagonal ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  Fin_101.weight_integral_eq_double_sum.trans (h.A.res q.1.P).mass

theorem dist_sq_eq_symm_integral {X : Type*} [MetricSpace X] [MetricCone X] (a b : X) :
    dist a b ^ 2 = isi_100 a ^ 2 + isi_100 b ^ 2 - 2 * matrix_family_bilinear_form a b := by
  unfold matrix_family_bilinear_form; ring

theorem residue_map_add_defect (q : PadicComplexValuation L) (y z : h.W.M.F) :
    dist (h.map_105 q (y ⊞₂ z)) (h.map_105 q y ⊞₂ h.map_105 q z) ^ 2 +
        2 * (matrix_family_bilinear_form (h.map_105 q y).exists_maximal_ideal_of_valuation (h.map_105 q z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation) =
      2 * (isi_100 (h.map_105 q y ⊞₂ h.map_105 q z).exists_maximal_ideal_of_valuation ^ 2 -
        matrix_family_bilinear_form (h.map_105 q (y ⊞₂ z)).exists_maximal_ideal_of_valuation (h.map_105 q y ⊞₂ h.map_105 q z).exists_maximal_ideal_of_valuation) := by
  have hW := diagonal_mass_eq_one h
  have hR := paired_integral_eq_one h q
  obtain ⟨m1, n1⟩ := PlaceMeasure_3.residue_map_preserves_invariants h q y
  obtain ⟨dot_product_singleton_words, power_growth_estimate_of_le_pow⟩ := PlaceMeasure_3.residue_map_preserves_invariants h q z
  obtain ⟨ad_cube_apply_eq_ad_apply, polynomial_bound_by_sixth_power⟩ := PlaceMeasure_3.residue_map_preserves_invariants h q (y ⊞₂ z)
  have mv : (h.map_105 q y ⊞₂ h.map_105 q z).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average + z.mul_volume_ball_le_lintegral_of_circle_average := by rw [Mri_100.filtration_sum_projection, m1, dot_product_singleton_words]
  have monodromy_sup : (h.map_105 q (y ⊞₂ z)).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average + z.mul_volume_ball_le_lintegral_of_circle_average := by rw [ad_cube_apply_eq_ad_apply, Mri_100.filtration_sum_projection]
  have evr_100 := ContinuousWeights.norm_add_sq_1 y z
  have blm_100 := ContinuousWeights.norm_add_sq_1 (h.map_105 q y) (h.map_105 q z)
  rw [n1, power_growth_estimate_of_le_pow] at blm_100
  simp only [Mri_100.bilinear_form_centered hR, Mri_100.bilinear_form_centered hW, Mri_100.centered_norm_sq hR, mv, monodromy_sup, m1, dot_product_singleton_words]
  rw [dist_sq_eq_symm_integral, polynomial_bound_by_sixth_power, evr_100]
  linear_combination -blm_100

theorem pair_form_comparison (hy : h.type_a_weight_parity_condition y) (hz : h.type_a_weight_parity_condition z) {R : ℝ} (hR : 0 < R) :
    dist (h.map_105 p (y ⊞₂ z)) (h.map_105 p y ⊞₂ h.map_105 p z) ^ 2 +
        2 * (matrix_family_bilinear_form (h.map_105 p y).exists_maximal_ideal_of_valuation (h.map_105 p z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation) = 8 * R * h.local_pair_estimate p y z R := by
  rw [residue_map_add_defect, MaskedCoefficientBounds.local_pair_estimate]
  field_simp
  ring

theorem dist_eq_bilinear_expression (q : PadicComplexValuation L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.map_105 q y) (h.map_105 q z) ^ 2 +
      2 * (matrix_family_bilinear_form (h.map_105 q y).exists_maximal_ideal_of_valuation (h.map_105 q z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation) := by
  obtain ⟨m1, n1⟩ := PlaceMeasure_3.residue_map_preserves_invariants h q y
  obtain ⟨dot_product_singleton_words, power_growth_estimate_of_le_pow⟩ := PlaceMeasure_3.residue_map_preserves_invariants h q z
  rw [Mri_100.bilinear_form_centered (paired_integral_eq_one h q), Mri_100.bilinear_form_centered (diagonal_mass_eq_one h), m1, dot_product_singleton_words]
  unfold matrix_family_bilinear_form
  rw [n1, power_growth_estimate_of_le_pow]
  ring

theorem residue_pair_dist_estimate (hy : h.type_a_weight_parity_condition y) (hz : h.type_a_weight_parity_condition z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.local_pair_estimate p y z R ∧
      dist (h.map_105 p (y ⊞₂ z)) (h.map_105 p y ⊞₂ h.map_105 p z) ^ 2 ≤ 8 * R * h.local_pair_estimate p y z R ∧
        dist y z ^ 2 ≤ dist (h.map_105 p y) (h.map_105 p z) ^ 2 + 8 * R * h.local_pair_estimate p y z R := by
  have e := pair_form_comparison h p hy hz hR
  have i := NormalizedMeasureAction_1.bilinear_form_le_residue h p y z
  have d := dist_eq_bilinear_expression h p y z
  have s := sq_nonneg (dist (h.map_105 p (y ⊞₂ z)) (h.map_105 p y ⊞₂ h.map_105 p z))
  have h_loc_9582 : 0 ≤ 8 * R * h.local_pair_estimate p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h_loc_9582, by linarith, by linarith⟩

theorem binary_height_nonneg (hy : h.type_a_weight_parity_condition y) : 0 ≤ h.height_1 y := by
  unfold Ext.height_1
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.sublattice_weight_nonpos _ (hy.2 a)

theorem parity_add (hy : h.type_a_weight_parity_condition y) (hz : h.type_a_weight_parity_condition z) : h.type_a_weight_parity_condition (y ⊞₂ z) :=
  ⟨Mri_100.finite_step_range_add hy.1 hz.1, Mri_100.finite_step_filtration_closure (𝒟 := {U | h.W.GeneratedSublattice U})
    (fun s hs hsub => Fin_101.generated_sublattice_s_sup hs hsub) (fun s hs hsub => Fin_101.generated_sublattice_sinf hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem scale_radius_mono_2 {x : h.W.M.F} {δ r S : ℝ} (hx : scale_radius_condition x δ r) (hr : r ≤ S) : scale_radius_condition_1 x δ S := by
  refine ⟨hx.1, ?_, fun a ha => hx.2.2 a (by linarith)⟩
  have e := x.anti (show -S ≤ -r by linarith)
  rw [hx.2.1] at e
  exact top_unique e

def local_divisor_spaces : h.LocalDivisorSpaces := ⟨∅, fun _ => ProjectiveKobayashiChain.o, fun q => (h.exists_alg_closed_valuation_extension q).map_origin_eq_zero⟩

theorem model_divisor_weight_eq_height (x : h.W.M.F) : h.local_divisor_weight (local_divisor_spaces h) x = h.height_1 x := by
  simp [MaskedCoefficientBounds.local_divisor_weight, local_divisor_spaces]

theorem exists_close_prime_approximation {extension_set_of_finset : ℝ} (hB : h.measure_bound_condition extension_set_of_finset) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : PadicComplexValuation L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.type_a_weight_parity_condition (y' ⊞₂ z') ∧ filtration_level_condition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.height_1 (y' ⊞₂ z') ≤ B + B' + extension_set_of_finset * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (PadicComplexValuation L), ∑ q ∈ T, f q * h.log_place_weight q ≤ B + B' + extension_set_of_finset * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.map_105 q (y' ⊞₂ z')) (h.map_105 q y' ⊞₂ h.map_105 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.map_105 q y') (h.map_105 q z') ^ 2 + 8 * S * f q := by
  have hW := diagonal_mass_eq_one h
  have hlo_118 : 0 ≤ R := hy.range.nonneg_of_filtration_level hW
  have hS : 0 < S := by linarith
  obtain ⟨y', exists_map_of_commuting_action, my, h_loc_18247, exists_gl_of_dyadic_inverse, -⟩ := ArithmeticMeasure_6.modular_transition hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', finite_of_separating_valuations, prime_ideal_matrix_lift, h_loc_7232, derivation_eq_on_transcendence_basis, -⟩ := ArithmeticMeasure_6.modular_transition hz hδ (le_refl (R' + 2 * δ))
  have fb := parity_add h exists_map_of_commuting_action finite_of_separating_valuations
  have key : ∀ s : Finset (PadicComplexValuation L), h.height_1 (y' ⊞₂ z') + ∑ q ∈ s, h.log_place_weight q * h.local_pair_estimate q y' z' S ≤
      h.height_1 y' + h.height_1 z' + extension_set_of_finset * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) exists_map_of_commuting_action finite_of_separating_valuations (scale_radius_mono_2 h my hR) (scale_radius_mono_2 h prime_ideal_matrix_lift hR')
      (local_divisor_spaces h) s (by intro _ _ _ hq; simp [local_divisor_spaces] at hq)
    simpa only [model_divisor_weight_eq_height] using k
  refine ⟨y', z', fun q => h.local_pair_estimate q y' z' S, exists_gl_of_dyadic_inverse, derivation_eq_on_transcendence_basis, fb, ?_, ?_, fun q => (residue_pair_dist_estimate h q exists_map_of_commuting_action finite_of_separating_valuations hS).1,
    ?_, fun q => (residue_pair_dist_estimate h q exists_map_of_commuting_action finite_of_separating_valuations hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box prime_ideal_matrix_lift.2
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    linarith
  · intro T
    have k := key T
    have hn := binary_height_nonneg h fb
    have e : ∑ q ∈ T, h.local_pair_estimate q y' z' S * h.log_place_weight q = ∑ q ∈ T, h.log_place_weight q * h.local_pair_estimate q y' z' S :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    linarith

end com_125.Field.PlaceMeasure_4
