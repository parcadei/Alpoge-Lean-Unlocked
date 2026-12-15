module
public import P.ScalarExtensionEstimates_M95462
public import P.RealLineMeasureUniv_M47574
public import P.SuccessiveMeasureBounds_M36440

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1 com_125.IntegrableFunctions_10

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D)


theorem uniform_projective_subset_estimate (hw : pri_102) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PositiveScaleParameters t lam e S k i₀ n om) {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (ResiduePairEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  classical
  have exc_101 : 0 < t := h.prime_measure_estimate_pos
  have hpos : ∀ μ ∈ ima_100 p, 0 < μ := fun μ hμ => one_pos.trans (one_lt_and_lt_prime_of_mem hw hμ).1
  have h_le_7154 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hng : (i₀ : ℝ) + 3 ≤ n := by
    have h1 := h.measure_eq_of_bound
    have h2 : 0 < 1 / (2 * e) := by have := h.ramification_index_pos; positivity
    linarith
  have hi₀ : i₀ ≤ n := by exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)] : (1 : ℝ) ≤ n)
  set tt : ℝ≥0 := t.toNNReal with h_arg_12519
  have h_loc_16547 : (tt : ℝ) = t := Real.coe_toNNReal t exc_101.le
  obtain ⟨hpS, h_mem_1460, h_loc_23044, h_loc_9271⟩ := auxiliary_family_bounds h
  obtain ⟨-, -, h_mem_621, -⟩ := coordinate_family_bounds h
  obtain ⟨h_le_7290, h_loc_2453⟩ := induction_family_bounds h
  obtain ⟨h_ne_zero_72, extension_size_le, h_le_4539, haN⟩ := PrimeIntegrals_1.theta_matrix_family_bounds h
  have hom : nonnegative_function_family_bound n om := family_bound_mono h.concatenate_intervals hi₀
  obtain ⟨Int_101, hBc⟩ := h_mem_621.2.1
  obtain ⟨subgroup_coefficient_ring, h_loc_19980⟩ := hpS.2.1
  have h_loc_19800 : ∀ μ, (PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ : ℝ) ≤ t := fun μ => by
    simp only [PrimeIntegrals_1.lie_representation_of_adjoint_generation, Real.coe_toNNReal']; exact max_le (min_le_right _ _) exc_101.le
  have h_le_2368 : ∀ μ, PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ ≤ tt := fun μ => Real.toNNReal_le_toNNReal (min_le_right _ _)
  have h_mem_148 : ∀ μ ∈ ima_100 p, (PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ : ℝ) ≤ μ := fun μ hμ => by
    simp only [PrimeIntegrals_1.lie_representation_of_adjoint_generation, Real.coe_toNNReal']; exact max_le (min_le_left _ _) (hpos μ hμ).le
  have h_measurable_25 : Measurable (PrimeIntegrals_1.lie_representation_of_adjoint_generation t) := (measurable_id.min measurable_const).real_toNNReal
  have dependent_of_height_axioms : ∀ μ, 0 < μ → t * PrimeMeasureWeights.exists_bounded_projective_scaling t μ = min μ t := fun μ hμ => by
    simp only [PrimeMeasureWeights.exists_bounded_projective_scaling, real_weight_2, max_eq_left hμ.le]
    rw [mul_min_of_nonneg _ _ exc_101.le, mul_one, mul_div_cancel₀ _ exc_101.ne', min_comm]
  have h_ne_zero_218 : ∀ μ, 0 ≤ PrimeMeasureWeights.exists_bounded_projective_scaling t μ := fun μ => by
    simp only [PrimeMeasureWeights.exists_bounded_projective_scaling, real_weight_2]; exact le_min zero_le_one (div_nonneg (le_max_right _ _) exc_101.le)
  have hτ1 : ∀ m, ∀ μ ∈ ima_100 p, ((pS t lam e om n m μ - rescaled_profile t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hp, hq, -⟩ := scaled_coefficients_eq h (hpos μ hμ) m
    have h1 := analytic_differentiability_condition_24.weierstrass_bound_of_root_heights (cubic_splitting_height_rescale h (hpos μ hμ)) m
    have h2 := h_ne_zero_218 μ
    have h3 : pS t lam e om n m μ ≤ rescaled_profile t lam e om n m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hp, hq]; unfold analytic_differentiability_condition_24.p; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have h_le_711 : ∀ m, ∀ μ ∈ ima_100 p, rescaled_profile t lam e om n m μ ≤ pS t lam e om n m μ :=
    fun m μ hμ => (successive_measure_bounds h m (hpos μ hμ)).1.1
  have hb_le_iterate_two_pow : ∀ m, ∀ μ ∈ ima_100 p, perturbed_bound e om m μ ≤ rescaled_error_bound t lam e om m μ :=
    fun m μ hμ => (successive_measure_bounds h m (hpos μ hμ)).2.2.2.1
  have hb1 : ∀ m, ∀ μ ∈ ima_100 p, ((rescaled_error_bound t lam e om m μ - perturbed_bound e om m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hX, hY⟩ := coe_scale_bound_eq t lam e om m μ
    obtain ⟨h1, h2⟩ := analytic_differentiability_condition_24.recursive_weight_max_mem_unit_interval (cubic_splitting_height_rescale h (hpos μ hμ)) m
    have h3 : rescaled_error_bound t lam e om m μ ≤ perturbed_bound e om m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      simp only [rescaled_error_bound, perturbed_bound]; rw [hX, hY]; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have hlo_101 : ∀ R : ℝ, R ≤ n * (t * 1 * Real.log p) →
      4 * n * (N'.card : ℝ)⁻¹ * R + δ ≤ t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) := by
    intro R hR
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ) * R ≤ t * M ^ 2 := by
      calc (n : ℝ) * R ≤ n * (n * (t * 1 * Real.log p)) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
        _ = t * (n * (n * Real.log p)) := by ring
        _ ≤ t * (M * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hn hnp (mul_nonneg (Nat.cast_nonneg n) h_le_7154) (by linarith)) exc_101.le
        _ = t * M ^ 2 := by ring
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ t * M ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ t * M ^ 2), mul_le_mul_of_nonneg_right h2 hδ.le]
  have hlo_133 : ∀ g : ℝ, g ≤ n * (1 * 1 * Real.log p) →
      (N'.card : ℝ)⁻¹ * √(2 * g) + δ ≤ 10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ) := by
    intro g hg
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h1 : √(2 * g) ≤ 10 * M ^ 2 := by
      calc √(2 * g) ≤ √((10 * M ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 10 * M ^ 2 := Real.sqrt_sq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_right hM2 hδ.le]
  have h_mem_1895 : sum_100 p n (pS t lam e om n - rescaled_profile t lam e om n) (pS t lam e om n - rescaled_profile t lam e om n) ≤
      n * (1 * 1 * Real.log p) := profile_pairing_integral_bound zero_le_one zero_le_one hτ1 hτ1
  have hgb : sum_100 p n (rescaled_error_bound t lam e om - perturbed_bound e om) (rescaled_error_bound t lam e om - perturbed_bound e om) ≤
      n * (1 * 1 * Real.log p) := profile_pairing_integral_bound zero_le_one zero_le_one hb1 hb1
  let hge_100 : ℕ → ℝ → ℝ≥0 := fun m μ =>
    if rescaled_profile t lam e om n m μ < pS t lam e om n m μ then tt * (rescaled_weights t lam e om n m μ - transform_weight t lam e om n m μ) else 0
  have h_lt_1338 : ∀ m μ, rescaled_profile t lam e om n m μ < pS t lam e om n m μ → m < n := by
    intro m μ hlt
    by_contra hm
    rw [hpS.2.2.2 m (not_lt.1 hm)] at hlt
    exact (not_lt_zero hlt)
  have h_loc_11599 : ∀ m, ∀ μ ∈ ima_100 p, (hge_100 m μ : ℝ) ≤ min μ t := by
    intro m μ hμ
    have hμ0 := hpos μ hμ
    by_cases hlt : rescaled_profile t lam e om n m μ < pS t lam e om n m μ
    · have hm := h_lt_1338 m μ hlt
      obtain ⟨hp, hq, hx, -⟩ := scaled_coefficients_eq h hμ0 m
      obtain ⟨h_arg_5850, h_arg_6431, -⟩ := hx hm
      have hxy := (successive_measure_bounds h m hμ0).2.1.1
      have hτ : 0 < analytic_differentiability_condition_24.local_component_lifting e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) m := by
        have : (rescaled_profile t lam e om n m μ : ℝ) < pS t lam e om n m μ := by exact_mod_cast hlt
        rw [hp, hq] at this; unfold analytic_differentiability_condition_24.p at this; linarith
      obtain ⟨-, hd⟩ := analytic_differentiability_condition_24.normalized_ratio_distance_le (cubic_splitting_height_rescale h hμ0) m hm hτ
      have com_102 : (hge_100 m μ : ℝ) = t * ((rescaled_weights t lam e om n m μ : ℝ) - transform_weight t lam e om n m μ) := by
        simp only [hge_100, hlt, ↓reduceIte]; push_cast [NNReal.coe_sub hxy, h_loc_16547]; ring
      rw [com_102, ← dependent_of_height_axioms μ hμ0, h_arg_5850, h_arg_6431]
      unfold analytic_differentiability_condition_24.d at hd
      exact mul_le_mul_of_nonneg_left hd exc_101.le
    · simp only [hge_100, hlt, ↓reduceIte, NNReal.coe_zero]; exact le_min hμ0.le exc_101.le
  have h_measurable_57 : ∀ m, Measurable (hge_100 m) := fun m =>
    Measurable.ite (measurableSet_lt (h_mem_1460.1 m) (hpS.1 m))
      (measurable_const.mul ((h_loc_23044.1 m).sub (h_loc_9271.1 m))) measurable_const
  let combine_residue_coordinates_with_add_hom : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • theta_conjugation_inverse_matrix t lam e om n else tt • rescaled_weights t lam e om n
  let relation_idempotent_presentation : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • coordinate_subspace t lam e om n else tt • transform_weight t lam e om n
  let h_ge_4 : Bool → ℕ → ℝ → ℝ≥0 := fun j m => bif j then PrimeIntegrals_1.lie_representation_of_adjoint_generation t else hge_100 m
  have h_lt_1217 : ∀ j m, ∀ μ ∈ ima_100 p, rescaled_profile t lam e om n m μ < pS t lam e om n m μ →
      relation_idempotent_presentation j m μ + h_ge_4 j m μ ≤ combine_residue_coordinates_with_add_hom j m μ := by
    intro j m μ hμ hlt
    have hμ0 := hpos μ hμ
    have hm := h_lt_1338 m μ hlt
    cases j
    · show tt * transform_weight t lam e om n m μ + hge_100 m μ ≤ tt * rescaled_weights t lam e om n m μ
      have hxy := (successive_measure_bounds h m hμ0).2.1.1
      simp only [hge_100, hlt, ↓reduceIte]
      rw [← mul_add, add_tsub_cancel_of_le hxy]
    · show tt * coordinate_subspace t lam e om n m μ + PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ ≤ tt * theta_conjugation_inverse_matrix t lam e om n m μ
      obtain ⟨-, -, hx, ha⟩ := scaled_coefficients_eq h hμ0 m
      have hc := (hx hm).2.2.2.2
      have haS := ha hm.le
      have hτ := analytic_differentiability_condition_24.weierstrass_bound_of_root_heights (cubic_splitting_height_rescale h hμ0) m
      have h_loc_21566 : theta_conjugation_inverse_matrix t lam e om n m μ = subring_mem_of_generators t lam e om n m μ := by simp [theta_conjugation_inverse_matrix, hm]
      have hr : (PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ : ℝ) = min μ t := by
        simp only [PrimeIntegrals_1.lie_representation_of_adjoint_generation, Real.coe_toNNReal']; exact max_eq_left (le_min hμ0.le exc_101.le)
      rw [← NNReal.coe_le_coe]; push_cast
      rw [h_loc_21566, h_loc_16547, hc, haS, hr, ← dependent_of_height_axioms μ hμ0]
      have := mul_le_mul_of_nonneg_left hτ exc_101.le
      simp only [analytic_differentiability_condition_24.a', analytic_differentiability_condition_24.c', analytic_differentiability_condition_24.p]
      nlinarith
  have h_exists_190 : ∀ j, (∃ t0 : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, h_ge_4 j m μ ≤ t0 ∧ t0 ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ := by
    intro j
    cases j
    · right
      intro m μ hμ
      have hi := (successive_measure_bounds h m (hpos μ hμ)).2.1
      exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity), mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩
    · left
      refine ⟨tt, fun m μ hμ => ⟨h_le_2368 μ, ?_⟩⟩
      show tt ≤ tt * theta_conjugation_inverse_matrix t lam e om n (n - 1) μ
      have hμ0 := hpos μ hμ
      have hlt : n - 1 < n := by omega
      obtain ⟨hp, hq, -, ha⟩ := scaled_coefficients_eq h hμ0 (n - 1)
      have tan_101 := (analytic_differentiability_condition_24.splitting_index_bounds (cubic_splitting_height_rescale h hμ0) (n - 1)).1
      have h1 : 1 ≤ theta_conjugation_inverse_matrix t lam e om n (n - 1) μ := by
        have h_loc_21566 : theta_conjugation_inverse_matrix t lam e om n (n - 1) μ = subring_mem_of_generators t lam e om n (n - 1) μ := by simp [theta_conjugation_inverse_matrix, hlt]
        rw [h_loc_21566, ← NNReal.coe_le_coe, ha hlt.le]
        simp only [analytic_differentiability_condition_24.a', PrimeMeasureWeights.exists_polynomial_testing_sequence, NNReal.coe_one]
        have := (om (n - 1) μ).2
        linarith
      exact le_mul_of_one_le_right (by positivity) h1
  obtain ⟨η₁, h_loc_14115, h_loc_10762, h_arg_13209, h_arg_12603, hpos₁, h_arg_12043, h_arg_9141, h_loc_10892⟩ :=
    projective_interlacing_bound OrthogonalMatrixSplitting hw hN' (A := pS t lam e om n) (C := rescaled_profile t lam e om n) hpS h_mem_1460
      (fun m μ hμ => (successive_measure_bounds h m (hpos μ hμ)).1) hE hδ combine_residue_coordinates_with_add_hom relation_idempotent_presentation h_ge_4
      (fun j => by cases j; exacts [smul_concatenate_intervals h_loc_23044 tt, smul_concatenate_intervals haN tt])
      (fun j => by cases j; exacts [smul_concatenate_intervals h_loc_9271 tt, smul_concatenate_intervals h_mem_621 tt])
      (fun j m => by
        cases j
        exacts [⟨h_measurable_57 m, fun μ hμ => (h_loc_11599 m μ hμ).trans (min_le_left _ _)⟩, ⟨h_measurable_25, h_mem_148⟩])
      h_lt_1217 h_exists_190
  have h_loc_4186 : ∀ (_ : Unit) m, ∀ μ ∈ ima_100 p, perturbed_bound e om m μ < rescaled_error_bound t lam e om m μ →
      shift_profile_2 t om m μ + PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ ≤ rescale_weights t om n m μ := by
    intro _ m μ _ hlt
    have hm : m < n := by
      by_contra hm
      rw [show rescaled_error_bound t lam e om m = 0 from h_le_7290.2.2.2 m (not_lt.1 hm)] at hlt
      exact not_lt_zero hlt
    calc shift_profile_2 t om m μ + PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ ≤ tt * om m μ + tt := add_le_add le_rfl (h_le_2368 μ)
      _ = rescale_weights t om n m μ := by simp [rescale_weights, hm, mul_add, tt]
  obtain ⟨η₂, h_loc_17712, h_loc_1670, h_arg_6416, h_arg_324, hpos₂, h_arg_7304, h_arg_2772, h_le_4438⟩ :=
    projective_interlacing_bound OrthogonalMatrixSplitting hw hN' (A := rescaled_error_bound t lam e om) (C := perturbed_bound e om) (J := Unit) h_le_7290 h_loc_2453
      (fun m μ hμ => (successive_measure_bounds h m (hpos μ hμ)).2.2.2) hE hδ
      (fun _ => rescale_weights t om n) (fun _ => shift_profile_2 t om) (fun _ _ => PrimeIntegrals_1.lie_representation_of_adjoint_generation t)
      (fun _ => h_ne_zero_72) (fun _ => extension_size_le) (fun _ _ => ⟨h_measurable_25, h_mem_148⟩) h_loc_4186
      (fun _ => Or.inl ⟨tt, fun m μ _ => ⟨h_le_2368 μ, by
        show tt ≤ rescale_weights t om n (n - 1) μ
        rw [show rescale_weights t om n (n - 1) μ = tt * (om (n - 1) μ + 1) from by simp [rescale_weights, (by omega : n - 1 < n), tt]]
        exact le_mul_of_one_le_right (by positivity) le_add_self⟩⟩)
  refine ⟨⟨⟨η₁, h_loc_14115, h_loc_10762, fun s => (h_arg_13209 s).trans (hlo_133 _ h_mem_1895), h_arg_12603, hpos₁, h_arg_12043, h_arg_9141⟩,
    ⟨η₂, h_loc_17712, h_loc_1670, fun s => (h_arg_6416 s).trans (hlo_133 _ hgb), h_arg_324, hpos₂, h_arg_7304, h_arg_2772⟩, ?_, ?_, ?_⟩⟩
  · intro s hs L L' hF
    have h_le_2234 := uniformization_trace hE hF
    have key := h_loc_10892 {s} (Finset.disjoint_singleton_left.2 hs) (fun _ => true) (fun _ => L) (fun _ => L')
      (fun v wed_100 => by rw [Finset.mem_singleton.1 wed_100]; exact hF)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : sum_100 p n (combine_residue_coordinates_with_add_hom true + relation_idempotent_presentation true) (rescaled_profile t lam e om n) =
          t * sum_100 p n (fun i μ => theta_conjugation_inverse_matrix t lam e om n i μ + coordinate_subspace t lam e om n i μ) (rescaled_profile t lam e om n) := by
        have := pairing_convex_combination (p := p) n tt (theta_conjugation_inverse_matrix t lam e om n) (coordinate_subspace t lam e om n) (rescaled_profile t lam e om n)
        rw [h_loc_16547] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation true m + h_ge_4 true m))
            (com_125.mat_100 p (pS t lam e om n m - rescaled_profile t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (coordinate_subspace t lam e om n m)) (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) +
            ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (PrimeIntegrals_1.lie_representation_of_adjoint_generation t)) (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := local_profile_add (p := p) (f := tt • coordinate_subspace t lam e om n m) (g := PrimeIntegrals_1.lie_representation_of_adjoint_generation t)
          (h := rescaled_error_profile t lam e om n m) ((h_mem_621.1 m).const_smul tt) h_measurable_25 ((hpS.1 m).sub (h_mem_1460.1 m))
          ⟨tt * Int_101, fun μ => mul_le_mul_of_nonneg_left (hBc m μ) (by positivity)⟩ ⟨tt, h_le_2368⟩
          ⟨subgroup_coefficient_ring, fun μ => tsub_le_self.trans (h_loc_19980 m μ)⟩
        rw [local_mean_pairing_smul_left, h_loc_16547] at this; exact this
      have spe_100 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (h_ge_4 true m))
            (com_125.mat_100 p (pS t lam e om n m - rescaled_profile t lam e om n m)) =
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (PrimeIntegrals_1.lie_representation_of_adjoint_generation t)) (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) := rfl
      have finite_prime_condition_of_max_valuation_diff : ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((pS t lam e om n m μ : ℝ) - rescaled_profile t lam e om n m μ) * μ ∂rea_101 p =
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) (com_125.mat_100 p nonnegative_weight) :=
        Finset.sum_congr rfl fun m _ => (integral_sub_mul_coordinate hw (h_le_711 m)).symm
      have integral_polynomial_hypothesis_of_aux_conditions := PrimeIntegrals_1.sum_error_pairing_eq (p := p) hw h
      have hR := profile_pairing_integral_bound (p := p) (n := n) (f := fun _ => PrimeIntegrals_1.lie_representation_of_adjoint_generation t) (g := rescaled_error_profile t lam e om n)
        exc_101.le zero_le_one (fun _ μ _ => h_loc_19800 μ) hτ1
      have := hlo_101 _ hR
      rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
      unfold PrimeIntegrals_1.prime_weighted_sum
      linarith
    · congr 1; funext v
      show sum_filtration_increments OrthogonalMatrixSplitting n (tt • theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (tt • coordinate_subspace t lam e om n) L' =
        tt • (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L')
      rw [sum_filtration_increments_smul OrthogonalMatrixSplitting haN tt (siegel_uniformization_fst h_le_2234), sum_filtration_increments_smul OrthogonalMatrixSplitting h_mem_621 tt (siegel_uniformization_snd_1 h_le_2234), smul_metric_cone_box]
  · intro N hN hcard L L' hF
    have key := h_loc_10892 N hN (fun _ => false) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : sum_100 p n (combine_residue_coordinates_with_add_hom false + relation_idempotent_presentation false) (rescaled_profile t lam e om n) =
          t * sum_100 p n (fun i μ => rescaled_weights t lam e om n i μ + transform_weight t lam e om n i μ) (rescaled_profile t lam e om n) := by
        have := pairing_convex_combination (p := p) n tt (rescaled_weights t lam e om n) (transform_weight t lam e om n) (rescaled_profile t lam e om n)
        rw [h_loc_16547] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation false m + h_ge_4 false m))
            (com_125.mat_100 p (pS t lam e om n m - rescaled_profile t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (rescaled_weights t lam e om n m)) (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show t * pri_101 p (com_125.mat_100 p (rescaled_weights t lam e om n m)) (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) =
          pri_101 p (com_125.mat_100 p (tt • rescaled_weights t lam e om n m)) (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) by rw [local_mean_pairing_smul_left, h_loc_16547]]
        refine mean_square_limit_compatible fun μ hμ => ?_
        show (tt * transform_weight t lam e om n m μ + hge_100 m μ) * (pS t lam e om n m μ - rescaled_profile t lam e om n m μ) =
          (tt * rescaled_weights t lam e om n m μ) * (pS t lam e om n m μ - rescaled_profile t lam e om n m μ)
        by_cases hlt : rescaled_profile t lam e om n m μ < pS t lam e om n m μ
        · have hxy := (successive_measure_bounds h m (hpos μ hμ)).2.1.1
          simp only [hge_100, hlt, ↓reduceIte]
          rw [← mul_add, add_tsub_cancel_of_le hxy]
        · rw [tsub_eq_zero_of_le (not_lt.1 hlt), mul_zero, mul_zero]
      have spe_100 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (h_ge_4 false m))
            (com_125.mat_100 p (pS t lam e om n m - rescaled_profile t lam e om n m)) =
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (hge_100 m)) (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) := rfl
      have finite_prime_condition_of_max_valuation_diff : ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((pS t lam e om n m μ : ℝ) - rescaled_profile t lam e om n m μ) * μ ∂rea_101 p =
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (rescaled_error_profile t lam e om n m)) (com_125.mat_100 p nonnegative_weight) :=
        Finset.sum_congr rfl fun m _ => (integral_sub_mul_coordinate hw (h_le_711 m)).symm
      have integral_polynomial_hypothesis_of_aux_conditions := PrimeIntegrals_1.rescaled_pairing_expansion (p := p) hw h
      have hR := profile_pairing_integral_bound (p := p) (n := n) (f := hge_100) (g := rescaled_error_profile t lam e om n) exc_101.le zero_le_one
        (fun m μ hμ => (h_loc_11599 m μ hμ).trans (min_le_right _ _)) hτ1
      have abv_100 := mul_le_mul_of_nonneg_left (hlo_101 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.log_node_product_eq_sum]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
      linarith
    · refine weighted_rank_congr fun v wed_100 => ?_
      have h_le_2234 := uniformization_trace hE (hF v wed_100)
      simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
      show sum_filtration_increments OrthogonalMatrixSplitting n (tt • rescaled_weights t lam e om n) (L v) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (tt • transform_weight t lam e om n) (L' v) =
        tt • (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (L v) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (transform_weight t lam e om n) (L' v))
      rw [sum_filtration_increments_smul OrthogonalMatrixSplitting h_loc_23044 tt (siegel_uniformization_fst h_le_2234), sum_filtration_increments_smul OrthogonalMatrixSplitting h_loc_9271 tt (siegel_uniformization_snd_1 h_le_2234), smul_metric_cone_box]
  · intro N hN hcard L L' hF
    have key := h_le_4438 N hN (fun _ => ()) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : sum_100 p n (rescale_weights t om n + shift_profile_2 t om) (perturbed_bound e om) =
          sum_100 p n (fun i μ => rescale_weights t om n i μ + shift_profile_2 t om i μ) (perturbed_bound e om) := rfl
      have e2 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (shift_profile_2 t om m + PrimeIntegrals_1.lie_representation_of_adjoint_generation t))
            (com_125.mat_100 p (rescaled_error_bound t lam e om m - perturbed_bound e om m)) =
          ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (fun μ => shift_profile_2 t om i μ + PrimeIntegrals_1.lie_representation_of_adjoint_generation t μ))
            (com_125.mat_100 p (fun μ => rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have spe_100 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (PrimeIntegrals_1.lie_representation_of_adjoint_generation t))
            (com_125.mat_100 p (rescaled_error_bound t lam e om m - perturbed_bound e om m)) =
          ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (PrimeIntegrals_1.lie_representation_of_adjoint_generation t))
            (com_125.mat_100 p (fun μ => rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have finite_prime_condition_of_max_valuation_diff : ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((rescaled_error_bound t lam e om m μ : ℝ) - perturbed_bound e om m μ) * μ ∂rea_101 p =
          ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (fun μ => rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ))
            (com_125.mat_100 p nonnegative_weight) :=
        Finset.sum_congr rfl fun m _ => (integral_sub_mul_coordinate hw (hb_le_iterate_two_pow m)).symm
      have integral_polynomial_hypothesis_of_aux_conditions := PrimeIntegrals_1.eventually_plane_integral_estimate (p := p) hw h
      have hR := profile_pairing_integral_bound (p := p) (n := n) (f := fun _ => PrimeIntegrals_1.lie_representation_of_adjoint_generation t)
        (g := fun i μ => rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ) exc_101.le zero_le_one (fun _ μ _ => h_loc_19800 μ) hb1
      have abv_100 := mul_le_mul_of_nonneg_left (hlo_101 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.log_node_product_eq_sum]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
      linarith
    · refine weighted_rank_congr fun v wed_100 => ?_
      have h_le_2234 := uniformization_trace hE (hF v wed_100)
      simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
      have hA : rescale_weights t om n = tt • extend_witt_coordinate_lift om n := by
        funext i μ
        simp only [rescale_weights, extend_witt_coordinate_lift, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [tt]
      show sum_filtration_increments OrthogonalMatrixSplitting n (rescale_weights t om n) (L v) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (shift_profile_2 t om) (L' v) =
        tt • (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L v) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' v))
      rw [hA, show shift_profile_2 t om = tt • om from rfl, sum_filtration_increments_smul OrthogonalMatrixSplitting h_le_4539 tt (siegel_uniformization_fst h_le_2234),
        sum_filtration_increments_smul OrthogonalMatrixSplitting hom tt (siegel_uniformization_snd_1 h_le_2234), smul_metric_cone_box]

end com_125
