module
public import P.DistReductionZeroLeZero_M90451
public import P.MapFinsetSum_M10057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem weighted_exception_bound (ω : indexed_polynomial_family_parameter_condition) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.hol_101 (M / t) fun P => f P ≤ t := by
  unfold indexed_polynomial_family_parameter_condition.hol_101
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem residue_distance_eq_reduction (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P y = w.map_105 (w.pair_of_node_eq_some P hP) y := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  rw [dif_pos hP]
  rfl

private theorem residue_error_subgroup_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {S : Subgroup residue_coordinate_space} {N : ℕ}
    (θ : Fin N → S) (v : w.W.M.F) (i : ℕ) :
    w.dist_le_of_rare_residue_error P (Lift.residue_orbit_step θ v i) = Lift.residue_orbit_step θ (w.dist_le_of_rare_residue_error P v) i := by
  rw [residue_distance_eq_reduction w hP, residue_distance_eq_reduction w hP]
  unfold Lift.residue_orbit_step
  by_cases hi : i < N
  · simp only [hi, ↓reduceDIte, NormalizedMeasureAction.smul_eq_left_mul_matrix, MaskedCoefficientBounds.residue_map_permute]
    rfl
  · simp only [hi, ↓reduceDIte]
    rfl

theorem rational_box_estimate (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.extension_set_of_finset ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {v : w.W.M.F} (wed_100 : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_loc_6297 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.extension_set_of_finset * N * (R + 1) * Real.log S) ∧
      dist u (filtration_level_condition_bounded_filtration_map Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.hol_101 (σ + δ) fun P => dist (w.dist_le_of_rare_residue_error P u) (filtration_level_condition_bounded_filtration_map Z (w.dist_le_of_rare_residue_error P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_loc_21909 : isi_100 v ≤ R := (wed_100.range.exists_uniform_weight_power_bound w.W.mass).1
  have hlo_118 : 0 ≤ R := wed_100.range.nonneg_of_filtration_level w.W.mass
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.eventually_filtration_dist_le_1 int_109 v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.eventually_filtration_dist_le_1 int_109 (w.dist_le_of_rare_residue_error P v) hε)).exists
  haveI : Finite (Lift.finite_coordinate_stabilizer Z I) := Lift.finite_coordinate_stabilizer_finite Z I
  letI : Fintype (Lift.finite_coordinate_stabilizer Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.finite_coordinate_stabilizer Z I) → ℝ := fun θ =>
    dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.finite_coordinate_stabilizer Z I) → ℝ := fun P θ =>
    dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (w.dist_le_of_rare_residue_error P v)) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (w.dist_le_of_rare_residue_error P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.expected_sq_dist_average_le _ h_loc_21909 hN₀
  have component_mul_projection_apply : ∀ P ∈ ω.S, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P hP =>
    Lift.expected_sq_dist_average_le _ (by
      rw [residue_distance_eq_reduction w (hω hP)]; exact (MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds _ v).2.trans_le h_loc_21909) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (component_mul_projection_apply P hP) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have nor_101 : w.extension_set_of_finset ≤ S ^ 2 := by nlinarith
  have h_le_3439 : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, w.IsRat (Lift.residue_orbit_step θ v i) R B := fun i hi => by
    unfold Lift.residue_orbit_step
    rw [dif_pos hi, NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact wed_100.aeval_preserves_congruence _
  obtain ⟨y, hy, h_loc_14963, h_mem_436⟩ := uniform_rational_box_bound w ω hω hS2 nor_101 hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have exh_100 : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_le_1119.le]; ring
  have h_mem_710 : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by rw [exh_100]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 y (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) (filtration_level_condition_bounded_filtration_map Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with h_arg_6956
    have h_le_764 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos h_le_764 (by positivity)
    have hMk := weighted_exception_bound ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have h_loc_20095 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_arg_6956, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_mem_436 hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => w.dist_le_of_rare_residue_error P (Lift.residue_orbit_step θ v i)) = Lift.residue_orbit_step θ (w.dist_le_of_rare_residue_error P v) :=
      funext fun i => residue_error_subgroup_bound w (hω hP) θ v i
    rw [e] at h₂
    have h_le_5838 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_le_1119.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_le_5838]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (w.dist_le_of_rare_residue_error P v)) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (w.dist_le_of_rare_residue_error P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (w.dist_le_of_rare_residue_error P y) (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (w.dist_le_of_rare_residue_error P v)) N)
      (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (w.dist_le_of_rare_residue_error P v)) (filtration_level_condition_bounded_filtration_map Z (w.dist_le_of_rare_residue_error P v))]

theorem FlatUltrafilterModel.local_rational_estimate (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.extension_set_of_finset ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {v : w.W.M.F} (wed_100 : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_loc_6297 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.extension_set_of_finset * N * (R + 1) * Real.log S) ∧
      dist u (filtration_level_condition_bounded_filtration_map Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.hol_101 (σ + δ) fun P => ∀ x : (w.core P).W'.M.F,
        dist (w.dist_le_of_rare_residue_error P u) ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map Z x)) ≤
          dist (w.dist_le_of_rare_residue_error P v) ((w.core P).exi_102 x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, h_mem_1160⟩ := rational_box_estimate w ω hω hS hc hδ hδ₁ hR hB int_109 wed_100 hN₀ hN hσ h_loc_6297 hΛ
  refine ⟨u, hu, hud, indexed_polynomial_family_parameter_condition.hol_101.mono ω h_mem_1160 le_rfl fun P _ hP x => ?_⟩
  rw [bounded_filtration_map_commutes (w.core P) int_109 x]
  have hl : dist (filtration_level_condition_bounded_filtration_map Z (w.dist_le_of_rare_residue_error P v)) (filtration_level_condition_bounded_filtration_map Z ((w.core P).exi_102 x)) ≤ dist (w.dist_le_of_rare_residue_error P v) ((w.core P).exi_102 x) := by
    have := (Had_100.lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul (w.dist_le_of_rare_residue_error P v) ((w.core P).exi_102 x)
    simpa [filtration_level_condition_bounded_filtration_map] using this
  linarith [dist_triangle (w.dist_le_of_rare_residue_error P u) (filtration_level_condition_bounded_filtration_map Z (w.dist_le_of_rare_residue_error P v)) (filtration_level_condition_bounded_filtration_map Z ((w.core P).exi_102 x))]

end com_125.Field.Quantitative_1
