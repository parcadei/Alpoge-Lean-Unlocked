module
public import P.InvariantSiegelFamily_M42020
public import P.FoldEqFilterOfZero_M82388
public import P.FilteredPairCompatible_M28274
public import P.BilinearFormLowerBound_M98193
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.EventFunctionalMono_M01722
public import P.DisjointAverageNormDistBounds_M28661

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.AdelicIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

namespace NumberFieldMeasure_19

theorem sum_pairing_le_fold (z : w.W.M.F) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    (l.map fun i => matrix_family_bilinear_form z (u i)).sum ≤ matrix_family_bilinear_form z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    linarith [pairing_box_add_of_opposite z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]

theorem pairing_le_pairing_sum (z : w.W.M.F) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    ∑ i ∈ s, matrix_family_bilinear_form z (u i) ≤ matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) := by
  have h := sum_pairing_le_fold w z u s.toList
  rw [Finset.sum_map_toList] at h
  exact h

theorem pairing_fold_eq_sum {n n' : w.W.M.F} (h_loc_8599 : Mri_100.compatible_ring_filtrations n n') {σ : Type} (u : σ → w.W.M.F) (l : List σ)
    (hu : ∀ i ∈ l, Mri_100.weighted_witt_matrix_condition n n' (u i)) :
    matrix_family_bilinear_form n ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => matrix_family_bilinear_form n (u i)).sum ∧
      Mri_100.weighted_witt_matrix_condition n n' ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ⟨by simp, (h_loc_8599.filtration_split_iff 0).2 (by simp)⟩
  | cons a l ih =>
    have ih' := ih fun i hi => hu i (List.mem_cons_of_mem a hi)
    have ha := hu a List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨by rw [h_loc_8599.pairing_add_of_complementary ha ih'.2, ih'.1], h_loc_8599.weighted_matrix_condition_add_2 ha ih'.2⟩

theorem polar_family_comparison_1 {n n' : w.W.M.F} (h_loc_8599 : Mri_100.compatible_ring_filtrations n n') {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition n n' (u i)) : matrix_family_bilinear_form n (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form n (u i) := by
  have h := (pairing_fold_eq_sum w h_loc_8599 u s.toList fun i hi => hu i (Finset.mem_toList.1 hi)).1
  rw [Finset.sum_map_toList] at h
  exact h

theorem weight_integral_zero (n : ℕ) : weight_family_integral n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [weight_family_integral]

theorem ultrascale_bounds (sc : RationalUltrascale) (g : ℝ) (hg : 1 ≤ g) :
    g * (100 * sc.e * sc.T) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 ∧
      g * (100 * sc.e * sc.T ^ 2) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 := by
  have he := sc.ramification_index_pos
  have hT := sc.hundred_le_thirtieth_power
  have h0 : 0 ≤ g * sc.e * sc.T := by positivity
  have h1 : (1 : ℝ) ≤ 10 * g * sc.T := by nlinarith
  have h2 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left hg h2]

end NumberFieldMeasure_19

open Classical in
theorem zero_pair_approximation_bound {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) (hc : w.extension_set_of_finset ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (w.invariant_pair_sum reindex_coefficients J γ X) (witt_lift_matrix_condition w.W X) - FlatUltrafilterModel.ultrascale_orbit_weight sc a γ| ≤ o := by
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hX (ResidueSums.indep_const_of_loc hX.1)
  have hB' : Setoid.ker X = B.exists_complex_lattice_realization := hB
  have h_loc_17884 : witt_lift_matrix_condition w.W X = B.top w.W := by
    unfold witt_lift_matrix_condition FilteredNilpotentGenerators.top; rw [hB']
  have h_loc_8599 := subspace_bound_condition.filtered_pair_compatible w.toMaskedCoefficientBounds B
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ reindex_coefficients then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have mul_map_div_of_fixed : w.invariant_pair_sum reindex_coefficients J γ X = prime_power_fiber_scaling_finset_sum Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hk : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ reindex_coefficients
    · rw [hy]; simp only [dif_pos h]
      exact subspace_bound_condition.top_matrix_condition w.toMaskedCoefficientBounds B (bou_100.on ((J ⟨(γ, τ'), h⟩).fix X hX) (show B.filtered_generator_condition_1 X from hB'.ge))
    · rw [hy]; simp only [dif_neg h]
      exact (h_loc_8599.filtration_split_iff 0).2 (by simp)
  have h_loc_5629 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      |matrix_family_bilinear_form (B.top w.W) (y τ') - weight_family_integral sc.n (a (γ, τ'))| ≤ 100 * sc.e * sc.T := by
    intro τ' _
    by_cases h : (γ, τ') ∈ reindex_coefficients
    · rw [hy]; simp only [dif_pos h]
      rw [matrix_family_pairing_comm, ← h_loc_17884]
      exact FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_integral_error w (J ⟨(γ, τ'), h⟩) hc hX
    · rw [hy]; simp only [dif_neg h, bilinear_form_zero_right, ha0 _ h, NumberFieldMeasure_19.weight_integral_zero, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.ramification_index_pos.le) (by linarith [sc.hundred_le_thirtieth_power])
  rw [mul_map_div_of_fixed, h_loc_17884, matrix_family_pairing_comm, NumberFieldMeasure_19.polar_family_comparison_1 w h_loc_8599 _ _ hk, FlatUltrafilterModel.ultrascale_orbit_weight, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_loc_5629).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (NumberFieldMeasure_19.ultrascale_bounds sc _ hg).1.trans ho

open Classical in
theorem invariant_pair_sum_bilinear_form_lower_bound {sc : RationalUltrascale} {ν : Type} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ reindex_coefficients, a i = 0)
    (J : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc i.1.2 (Alg_100 i.1.1) (a i.1)) (hc : w.extension_set_of_finset ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 X) (B : FilteredNilpotentGenerators) (hB : isi_100 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -FlatUltrafilterModel.ultrascale_orbit_weight sc a γ - o ≤ matrix_family_bilinear_form (w.invariant_pair_sum reindex_coefficients J γ X) (B.exi_106 w.W) := by
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ reindex_coefficients then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have mul_map_div_of_fixed : w.invariant_pair_sum reindex_coefficients J γ X = prime_power_fiber_scaling_finset_sum Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have h_loc_5629 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      -weight_family_integral sc.n (a (γ, τ')) - 100 * sc.e * sc.T ^ 2 ≤ matrix_family_bilinear_form (B.exi_106 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ reindex_coefficients
    · rw [hy]; simp only [dif_pos h]
      rw [matrix_family_pairing_comm]
      exact FlatUltrafilterModel.InvariantPairApproximation.integral_bilinear_lower_bound w (J ⟨(γ, τ'), h⟩) hc hX B hB
    · rw [hy]; simp only [dif_neg h, bilinear_form_zero_right, ha0 _ h, NumberFieldMeasure_19.weight_integral_zero]
      have := sc.ramification_index_pos
      nlinarith [sq_nonneg sc.T]
  have hs := (Finset.sum_le_sum h_loc_5629).trans (NumberFieldMeasure_19.pairing_le_pairing_sum w (B.exi_106 w.W) Finset.univ y)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb := (NumberFieldMeasure_19.ultrascale_bounds sc _ hg).2
  rw [mul_map_div_of_fixed, matrix_family_pairing_comm]
  unfold FlatUltrafilterModel.ultrascale_orbit_weight
  linarith

end com_125.Field.Quantitative_1.AdelicIntegration
