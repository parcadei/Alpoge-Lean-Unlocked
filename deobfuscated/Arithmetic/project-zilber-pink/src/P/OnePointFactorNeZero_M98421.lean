module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsWeightApproximation_M98102
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.FinitePointModificationCongr_M12300

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def unimodular_tuple_degree (w : FlatUltrafilterModel L) {k : ℕ} (E : w.IntegralUnimodularLifts k) : ℝ :=
  2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, w.height_1 (E.z v) + w.extension_set_of_finset * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons))

private theorem one_point_factor_ne_zero {K : Type} [Field K] (s : OnePoint K) : weighted_atlas_transform.field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  | coe a => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]

private theorem projective_cross_det_ne_zero {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (weighted_atlas_transform.field_range_le_of_ratios_generate t).2 - (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (weighted_atlas_transform.field_range_le_of_ratios_generate t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [weighted_atlas_transform.field_range_le_of_ratios_generate, sub_eq_zero] using hab

private theorem pairwise_distinct_mod_prime (w : FlatUltrafilterModel L) {k : ℕ} (E : w.IntegralUnimodularLifts k) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound)
    (nd : Fin k → OnePoint (prime_field_alg_closure P)) (hnd : Function.Injective nd)
    (height_bihomogeneous_le : ∀ v, matrix_pair_value (w.ι P hP) (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) :
    Pairwise fun v v' => w.ι P hP (E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std v' 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std v' 0 0) ≠ 0 := by
  intro v v' hvw hc
  rw [map_sub, map_mul, map_mul] at hc
  have dif_105 : w.ι P hP (E.exists_factorial_unit_threshold_of_std v).det = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at dif_105
  have hx := height_bihomogeneous_le v
  have hy := height_bihomogeneous_le v'
  simp only [matrix_pair_value] at hx hy
  set a0 : prime_field_alg_closure P := w.ι P hP (E.exists_factorial_unit_threshold_of_std v 0 0)
  set a1 : prime_field_alg_closure P := w.ι P hP (E.exists_factorial_unit_threshold_of_std v 0 1)
  set exi_122 : prime_field_alg_closure P := w.ι P hP (E.exists_factorial_unit_threshold_of_std v' 0 0)
  set evr_100 : prime_field_alg_closure P := w.ι P hP (E.exists_factorial_unit_threshold_of_std v' 0 1)
  set x := weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)
  set y := weighted_atlas_transform.field_range_le_of_ratios_generate (nd v')
  have hb : exi_122 ≠ 0 ∨ evr_100 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h_loc_24226 : w.ι P hP (E.exists_factorial_unit_threshold_of_std v').det = 1 := by rw [E.one v']; simp
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at h_loc_24226
    have e0 : w.ι P hP (E.exists_factorial_unit_threshold_of_std v' 0 0) = 0 := hcon.1
    have e1 : w.ι P hP (E.exists_factorial_unit_threshold_of_std v' 0 1) = 0 := hcon.2
    rw [e0, e1] at h_loc_24226
    simp at h_loc_24226
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : exi_122 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : evr_100 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := projective_cross_det_ne_zero (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have harnack_imaginary_part : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, harnack_imaginary_part] at dif_105
  simp at dif_105

open Classical in
theorem vanishing_of_ratio_condition (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {k : ℕ} (E : w.IntegralUnimodularLifts k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (nd : Fin k → OnePoint (prime_field_alg_closure P)), Function.Injective nd →
      (∀ v, matrix_pair_value (w.ι P hP) (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.dist_le_of_rare_residue_error P (E.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : L × L), p ≠ 0 →
        isi_100 ((E.h w.W.mass).exi_113 p) ^ 2 ≤ isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.hol_101 (2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ) fun P => ∀ hP : P ∈ w.GermExpressionBound,
      ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, matrix_pair_value (w.ι P hP) (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.dist_le_of_rare_residue_error P (E.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : L × L), p ≠ 0 →
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ isi_100 ((E.h w.W.mass).exi_113 p) ^ 2 + 1 := by
  obtain ⟨eventually_common_zero_condition, h_arg_2681, hsum, h_loc_10644⟩ := w.radial_contraction.goodReduction E
  have key : ∀ (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (nd : Fin k → OnePoint (prime_field_alg_closure P)), Function.Injective nd →
      (∀ v, matrix_pair_value (w.ι P hP) (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.dist_le_of_rare_residue_error P (E.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : L × L), p ≠ 0 →
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          isi_100 ((E.h w.W.mass).exi_113 p) ^ 2 + 2 * eventually_common_zero_condition (w.pair_of_node_eq_some P hP) := by
    intro P hP nd hnd height_bihomogeneous_le z hz s p hp
    let pr := w.pair_of_node_eq_some P hP
    let E' : weighted_atlas_transform.Data_1 (w.A.res P).M k :=
      { g := fun v => (E.exists_factorial_unit_threshold_of_std v).map (w.ι P hP)
        det := fun v => by rw [det_map_eq_one_1 _ _ (E.one v)]; exact one_ne_zero
        exists_uniform_weight_relation := fun v v' hvv' => weighted_system_of_invariant_form _ (pairwise_distinct_mod_prime w E P hP nd hnd height_bihomogeneous_le hvv')
        z := fun v => w.map_105 pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.residue_map_eq_of_prime hP]; exact w.residue_error_mem_filtration hP (E.int v) }
    have hle_121 : E.IsValuationRingSpecialization pr E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
    have h1 : finite_point_modification (P : ℕ) (Finset.univ.image nd) z s = E'.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) := by
      refine finite_point_modification_eq_data (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := height_bihomogeneous_le v
        simp only [matrix_pair_value] at this
        simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E', Matrix.map_apply]
        exact this
      · intro v
        show w.map_105 pr (E.z v) = z (nd v)
        rw [hz v, w.residue_map_eq_of_prime hP]
    rw [h1]
    exact (h_loc_10644 pr E' hle_121).1 p (weighted_atlas_transform.field_range_le_of_ratios_generate s) hp (one_point_factor_ne_zero s)
  refine ⟨fun P hP nd hnd height_bihomogeneous_le z hz s p hp => ?_, ?_⟩
  · rw [key P hP nd hnd height_bihomogeneous_le z hz s p hp]
    linarith [h_arg_2681 (w.pair_of_node_eq_some P hP)]
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.GermExpressionBound then eventually_common_zero_condition (w.pair_of_node_eq_some P hP) else 0
    have hg0 : ∀ P, 0 ≤ g P := fun P => by
      simp only [g]
      split_ifs
      · exact h_arg_2681 _
      · exact le_rfl
    set exists_continuous_polynomial_divided_difference : ℝ := (Fintype.card w.D : ℝ) with h_diff_20
    have h_loc_1094 : ∑ P ∈ ω.S, g P * Real.log P ≤ exists_continuous_polynomial_divided_difference * unimodular_tuple_degree w E := by
      let pa : ω.S → PadicComplexValuation L := fun P => w.pair_of_node_eq_some P.1 (hω (Finset.mem_coe.2 P.2))
      have hpa : Function.Injective pa := by
        intro a b hab
        have : (pa a).1.P = (pa b).1.P := by rw [hab]
        exact Subtype.ext this
      have hlo_102 : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = exists_continuous_polynomial_divided_difference * (eventually_common_zero_condition (pa P) * w.log_place_weight (pa P)) := by
        intro P _
        have hP : P.1 ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 P.2)
        have h_loc_4993 : exists_continuous_polynomial_divided_difference ≠ 0 := by
          haveI := w.ω.index_nonempty
          rw [h_diff_20]; exact_mod_cast Fintype.card_ne_zero
        have e : ∀ a l : ℝ, a * l = exists_continuous_polynomial_divided_difference * (a * (l / exists_continuous_polynomial_divided_difference)) := fun a l => by field_simp
        simp only [g, dif_pos hP]
        exact e _ _
      calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
            (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
        _ = ∑ P ∈ ω.S.attach, exists_continuous_polynomial_divided_difference * (eventually_common_zero_condition (pa P) * w.log_place_weight (pa P)) := Finset.sum_congr rfl hlo_102
        _ = exists_continuous_polynomial_divided_difference * ∑ r ∈ ω.S.attach.image pa, eventually_common_zero_condition r * w.log_place_weight r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
        _ ≤ exists_continuous_polynomial_divided_difference * unimodular_tuple_degree w E := by
            have h_loc_4993 : 0 ≤ exists_continuous_polynomial_divided_difference := by rw [h_diff_20]; positivity
            gcongr
            exact hsum _
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω g hg0 (K := 1 / 2) (by norm_num) h_loc_1094)
      (le_of_eq (by ring)) ?_
    intro P _ h_loc_5630 hP nd hnd height_bihomogeneous_le z hz s p hp
    have hlt : eventually_common_zero_condition (w.pair_of_node_eq_some P hP) < 1 / 2 := by
      have := h_loc_5630
      simp only [g, dif_pos hP] at this
      exact this
    rw [key P hP nd hnd height_bihomogeneous_le z hz s p hp]
    linarith

end com_125.Field.Quantitative_1
