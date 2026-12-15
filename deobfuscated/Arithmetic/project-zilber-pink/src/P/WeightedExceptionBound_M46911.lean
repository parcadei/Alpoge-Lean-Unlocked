module
public import P.DistReductionZeroLeZero_M58125
public import P.MapFinsetSum_M10057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

theorem weighted_exception_bound (ω : indexed_polynomial_family_parameter_condition) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.hol_101 (M / t) fun P => f P ≤ t := by
  unfold indexed_polynomial_family_parameter_condition.hol_101
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

theorem rational_box_estimate (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {v : A.M.F} (wed_100 : IsRat d v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_loc_6297 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 4 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧
      dist w (filtration_level_condition_bounded_filtration_map Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.hol_101 (σ + δ) fun P => dist (A.map_105 P w) (filtration_level_condition_bounded_filtration_map Z (A.map_105 P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_loc_21909 : isi_100 v ≤ R := (wed_100.range.exists_uniform_weight_power_bound (paired_integrals_unit A)).1
  have hlo_118 : 0 ≤ R := wed_100.range.nonneg_of_filtration_level (paired_integrals_unit A)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.eventually_filtration_dist_le_1 int_109 v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.eventually_filtration_dist_le_1 int_109 (A.map_105 P v) hε)).exists
  haveI : Finite (Lift.finite_coordinate_stabilizer Z I) := Lift.finite_coordinate_stabilizer_finite Z I
  letI : Fintype (Lift.finite_coordinate_stabilizer Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.finite_coordinate_stabilizer Z I) → ℝ := fun θ =>
    dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.finite_coordinate_stabilizer Z I) → ℝ := fun P θ =>
    dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (A.map_105 P v)) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (A.map_105 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.expected_sq_dist_average_le _ h_loc_21909 hN₀
  have component_mul_projection_apply : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.expected_sq_dist_average_le _ (by rw [(residue_map_preserves_invariants P v).2]; exact h_loc_21909) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (component_mul_projection_apply P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have h_le_3439 : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, IsRat d (Lift.residue_orbit_step θ v i) R B := fun i hi => by
    unfold Lift.residue_orbit_step
    rw [dif_pos hi]
    exact wed_100.g hA _
  obtain ⟨w, hw, h_loc_18223, h_mem_1975⟩ := uniform_rational_box_bound hA ω hS2 hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have exh_100 : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_le_1119.le]; ring
  have h_mem_710 : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨w, hw.mono (by linarith) (le_of_eq (by rw [exh_100]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 w (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ v) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) v) (filtration_level_condition_bounded_filtration_map Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with h_arg_6956
    have h_le_764 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos h_le_764 (by positivity)
    have hMk := weighted_exception_bound ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have h_loc_20095 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_arg_6956, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_mem_1975 hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => A.map_105 P (Lift.residue_orbit_step θ v i)) = Lift.residue_orbit_step θ (A.map_105 P v) :=
      funext fun i => Lift.residue_map_orbit_step P θ v i
    rw [e] at h₂
    have h_le_5838 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_le_1119.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_le_5838]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (A.map_105 P v)) N) (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (A.map_105 P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (A.map_105 P w) (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (A.map_105 P v)) N)
      (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (A.map_105 P v)) (filtration_level_condition_bounded_filtration_map Z (A.map_105 P v))]

theorem FlatUltrafilterModel.local_rational_estimate (W : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {v : W.A.M.F} (wed_100 : IsRat W.d v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_loc_6297 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, IsRat W.d u (R + δ) (B + 4 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧
      dist u (filtration_level_condition_bounded_filtration_map Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.hol_101 (σ + δ) fun P => ∀ x : (W.core P).W'.M.F,
        dist (W.A.map_105 P u) ((W.core P).exi_102 (filtration_level_condition_bounded_filtration_map Z x)) ≤
          dist (W.A.map_105 P v) ((W.core P).exi_102 x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, h_mem_1160⟩ := rational_box_estimate W.exists_bihomogeneous_coordinates ω hS hδ hδ₁ hR hB int_109 wed_100 hN₀ hN hσ h_loc_6297 hΛ
  refine ⟨u, hu, hud, indexed_polynomial_family_parameter_condition.hol_101.mono ω h_mem_1160 le_rfl fun P _ hP x => ?_⟩
  rw [bounded_filtration_map_commutes (W.core P) int_109 x]
  have hl : dist (filtration_level_condition_bounded_filtration_map Z (W.A.map_105 P v)) (filtration_level_condition_bounded_filtration_map Z ((W.core P).exi_102 x)) ≤ dist (W.A.map_105 P v) ((W.core P).exi_102 x) := by
    have := (Had_100.lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul (W.A.map_105 P v) ((W.core P).exi_102 x)
    simpa [filtration_level_condition_bounded_filtration_map] using this
  linarith [dist_triangle (W.A.map_105 P u) (filtration_level_condition_bounded_filtration_map Z (W.A.map_105 P v)) (filtration_level_condition_bounded_filtration_map Z ((W.core P).exi_102 x))]

end com_125
