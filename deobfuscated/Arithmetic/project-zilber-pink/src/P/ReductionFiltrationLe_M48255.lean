module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DegreeFiltrationFormula_M90104
public import P.IntegralBasisReductionMono_M86804
public import P.RelMapLeOfSubgroupBound_M94142
public import P.SumLogBoundsLe_M93608
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.RatioMultiplierMono_M87874

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem reduction_eq_integral_basis_reduction (p : PadicComplexValuation L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.integral_basis_reduction p.1.ι S :=
  h.residue_specialization_of_le p S

theorem map_residue_step (p : PadicComplexValuation L) (y : h.W.M.F) (a : ℝ) : (h.map_105 p y).step a = (h.res p).red (y.step a) := by
  simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]

theorem reduce_weighted_sum_le {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* prime_field_alg_closure P)
    (A : J → h.W.M.Sub Unit) : h.integral_basis_reduction ι (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum A) ≤ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j => h.integral_basis_reduction ι (A j) := by
  unfold weighted_atlas_transform.deriv_eq_sum_of_weighted_sum
  refine le_iInf fun j => (h.integral_basis_reduction_mono ι (iInf_le _ j)).trans ?_
  have h4 := h.integral_basis_reduction_inf_map ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem specialization_unique {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : PadicComplexValuation L) {E₁ E₂ : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k}
    (h₁ : E.IsValuationRingSpecialization p E₁) (h₂ : E.IsValuationRingSpecialization p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', h_loc_2297, ap', z', R', it'⟩
  obtain ⟨hg1, coordinate_height_bound_one, hR1⟩ := h₁
  obtain ⟨hg2, hz2, h_le_389⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (coordinate_height_bound_one v).trans (hz2 v).symm
  have spe_100 : R = R' := hR1.trans h_le_389.symm
  subst e1 e2 spe_100
  rfl

theorem sum_icc_eq_sum_range_succ_1 (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

def unimodular_height {k : ℕ} {K : Type} [Field K] {M' : Fin_101.{0} K} (E : h.IntegralUnimodularLifts k) (E' : weighted_atlas_transform.Data_1 M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e))

variable {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k)

theorem reduction_filtration_le (hE : E.IsValuationRingSpecialization p E') (e : ℕ) : (h.res p).red (E.map_111 e) ≤ E'.map_111 e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.map_111 e = (PrimeMatrixMethods.lam E.z E.R).exi_108 ((block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e).map (algebraMap (𝓞 L) L)) :=
    degree_filtration_formula (algebraMap (𝓞 L) L) E.toData_1 E.exists_factorial_unit_threshold_of_std E.cast E.one e
  have h2 : E'.map_111 e = (PrimeMatrixMethods.lam E'.z E'.R).exi_108 ((block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E'.R e).map p.1.ι) :=
    degree_filtration_formula p.1.ι E' E.exists_factorial_unit_threshold_of_std hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.reduction_eq_integral_basis_reduction]
  have h3 := h.integral_basis_reduction_inf_map p.1.ι (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e) (⊤ : h.W.M.Sub (Fin e)) (PrimeMatrixMethods.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (int_102.Sub.monotone_setoid_comap _ ?_))
  refine (h.reduce_weighted_sum_le p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold PrimeMatrixMethods.lam
  congr 1
  funext i
  rw [← h.reduction_eq_integral_basis_reduction, ← h.map_residue_step, hz]

theorem finite_field_distance_nonneg (hE : E.IsValuationRingSpecialization p E') : 0 ≤ h.unimodular_height E E' := by
  unfold unimodular_height
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := Fin_101.ratio_multiplier_mono (h.reduction_filtration_le E p E' hE e)
  rwa [(h.res p).eventually_exists_bounded_ratio_multiplier_1] at h1

theorem residue_mass_bound (hE : E.IsValuationRingSpecialization p E') (q : L × L) (q' : prime_field_alg_closure p.1.P × prime_field_alg_closure p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    isi_100 ((E'.h (h.A.res p.1.P).mass).exi_113 q') ^ 2 = isi_100 ((E.h h.W.mass).exi_113 q) ^ 2 + 2 * h.unimodular_height E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons; rw [hR]
  have s1 := weighted_atlas_transform.Data_1.sum_bound_of_nonzero_pair E' hq'
  have s2 := weighted_atlas_transform.Data_1.sum_bound_of_nonzero_pair E.toData_1 hq
  have hm : ∀ v, (E'.z v).mul_volume_ball_le_lintegral_of_circle_average = (E.z v).mul_volume_ball_le_lintegral_of_circle_average := fun v => by rw [hz v]; exact (h.residue_map_preserves_invariants p _).1
  have m1 : (h.A.res p.1.P).M.paired_integrals_eq_diagonal = 1 := (h.A.res p.1.P).mass
  have dot_product_singleton_words : h.W.M.paired_integrals_eq_diagonal = 1 := h.W.mass
  simp only [hm, h_loc_4634, m1] at s1
  rw [dot_product_singleton_words] at s2
  rw [unimodular_height, sum_icc_eq_sum_range_succ_1, Finset.sum_sub_distrib, s1, s2]
  simp only [weighted_atlas_transform.Data_1.h]
  ring

theorem eventually_log_condition : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.arithmetic_measure_condition extension_set_of_finset := by
  classical
  obtain ⟨c, hc⟩ := GaloisCardinality.unimodular_tuple_estimate_1 h
  refine ⟨max c 0, fun extension_set_of_finset extension_size_le k E => ?_⟩
  let ex : PadicComplexValuation L → ℝ := fun p =>
    if hx : ∃ E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k, E.IsValuationRingSpecialization p E' then h.unimodular_height E hx.choose else 0
  have hex : ∀ p (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k), E.IsValuationRingSpecialization p E' → ex p = h.unimodular_height E E' := by
    intro p E' hE
    have hx : ∃ E'' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k, E.IsValuationRingSpecialization p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.specialization_unique E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.finite_field_distance_nonneg E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.log_place_weight p =
        ∑ p ∈ s.filter (fun p => ∃ E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k, E.IsValuationRingSpecialization p E'), ex p * h.log_place_weight p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have exh_100 : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
        rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ extension_set_of_finset := le_trans (le_max_left _ _) extension_size_le
      have key : c * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) exh_100
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.residue_mass_bound E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact EmbeddingMeasure.residue_fiber_dist_le h E p E' hE q hq

end MaskedCoefficientBounds

end com_125.Field
