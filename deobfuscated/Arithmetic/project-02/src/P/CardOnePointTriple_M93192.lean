module

public import P.SubmoduleLeOfPrimeScale_M81604
public import P.GradingOfComplementaryFiltration_M74278
public import P.WeightedFiltrationTransfer_M34042

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMass_1
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section coprime_plane_polynomial_conditions
omit [CharP K p] [IsAlgClosed K]
theorem one_point_map_zero : exists_intermediate_field_with_indep_generators (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem exists_polynomial_multiplier_of_growth : exists_intermediate_field_with_indep_generators (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem representative_infty : exists_intermediate_field_with_indep_generators (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def filtration_data_of_injective_cast : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_one_point_triple : (filtration_data_of_injective_cast p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold filtration_data_of_injective_cast; congr⟩

open Classical in
theorem marked_embedding_map_frame : (filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [filtration_data_of_injective_cast, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty, eq_comm]
end coprime_plane_polynomial_conditions

theorem exists_uniform_step_approximation {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) (j : ℕ) :
    ∃ S : SpecialLinearAction M, (∀ y, filtration_family_condition L y → ∀ a, S.UniformTestBounds (y.step a)) ∧
      (∀ i : ℤ, S.toSquareSummableGrading.finrank_le_sum_local_contributions i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toSquareSummableGrading.finrank_le_sum_local_contributions i).transform_submodule (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toSquareSummableGrading.weight_lt_of_boundary_bound i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have h_loc_18639 : Mri_100.compatible_ring_filtrations (L (0 : K)) (L OnePoint.infty) :=
    one_point_map_zero (K := K) p ▸ hL.adj_100 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : Mri_100.compatible_ring_filtrations (L (1 : K)) (L OnePoint.infty) :=
    exists_polynomial_multiplier_of_growth (K := K) p ▸ hL.adj_100 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : Mri_100.compatible_ring_filtrations (L (1 : K)) (L (0 : K)) :=
    exists_polynomial_multiplier_of_growth (K := K) p ▸ one_point_map_zero (K := K) p ▸ hL.adj_100 (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).exists_computable_theta_level {a} = 0 := one_point_map_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).exists_computable_theta_level {a} = 0 := exists_polynomial_multiplier_of_growth (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, trace_span_of_paired_scalars⟩ := exi_147 h_loc_18639 (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.finrank_le_sum_local_contributions (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → PeriodPairCorrespondence M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := grading_filtration_bounds G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.submodule_le_of_prime_scale p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, der_100⟩ := grading_of_complementary_filtration G P anti (fun i => lt i ▸ o₁.is_compl_step_of_mass_zero (a₁ _))
    (fun i => ge' i ▸ o₂.is_compl_step_of_mass_zero (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.projective_pair_bound
  refine ⟨S, fun y hy a => der_100 _ (trace_span_of_paired_scalars _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.com_101 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.com_101 _).1 (hy.1 a).symm _ (a₁ _)

theorem rounded_step_dist_le {L : Type*} [CompleteValuedLattice L] {x w : Mri_100 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(paired_integrals_eq_diagonal L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [Mri_100.smul_step_bounds (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine Mri_100.dist_le_of_mutual_shift (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, Mri_100.shift_step]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [Mri_100.shift_step, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem uniform_test_zero_step (S : GradedOperatorFamilies M) (a : ℝ) : S.UniformTestBounds ((0 : BoundedLieFiltration M).step a) := by
  rw [Mri_100.zero_step]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (int_102.Sub.transform_submodule_bot _).le, fun _ => ⟨(int_102.Sub.transform_submodule_bot _).le, (int_102.Sub.transform_submodule_bot _).le⟩⟩

theorem mapped_action_fixed (S : SpecialLinearAction M) (s : OnePoint (ZMod p)) :
    finite_point_modification p ((filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators p)) S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s) = S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s) := by
  obtain ⟨field_tower_derivation_property_of_uniformity, line⟩ := projective_weight_estimate (filtration_data_of_injective_cast p) 1 (by norm_num [card_one_point_triple]) le_rfl
  have one : projective_set_weight (filtration_data_of_injective_cast p) 1 = 1 := NNReal.eq (by rw [field_tower_derivation_property_of_uniformity, card_one_point_triple]; norm_num)
  have := S.weighted_filtration_transfer p (filtration_data_of_injective_cast p) (fun _ => 0) (fun _ _ => uniform_test_zero_step _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show projective_weight_sum_2 _ _ = 1 from one, show weighted_point_map _ _ = id from line (one_pos.trans_eq one.symm), finite_point_modification_zero] at this
  simpa using this

theorem scaled_action_fixed (S : SpecialLinearAction M) (j : ℕ) (s : OnePoint (ZMod p)) :
    finite_point_modification p ((filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family v) (exists_intermediate_field_with_indep_generators p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := rectification_map p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family v) (exists_intermediate_field_with_indep_generators p s) (filtration_data_of_injective_cast p) j
  simp only [(specialization_independent p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← mapped_action_fixed p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem projective_pair_bound {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) (j : ℕ) :
    ∃ S : SpecialLinearAction M, (∀ y, filtration_family_condition L y → ∀ a, S.UniformTestBounds (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s)) ≤ 3 / 2 * √M.paired_integrals_eq_diagonal / p ^ j := by
  obtain ⟨S, der_100, f₀, f₁, f₂⟩ := exists_uniform_step_approximation p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have mab_100 : ∀ v ∈ (filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family v) (L v) ≤ 1 / 2 * √M.paired_integrals_eq_diagonal / p ^ j := fun v wed_100 => by
    refine (rounded_step_dist_le pos fun a => ?_).trans_eq (by simp [Fin_101.weight_integral_eq_double_sum])
    simp only [marked_embedding_map_frame, Finset.mem_insert, Finset.mem_singleton] at wed_100
    push_cast
    rcases wed_100 with rfl | rfl | rfl
    · rw [S.valuation_family_zero_eq_weight, SquareSummableGrading.coordinate_weight_step_eq_ceil, f₀]
    · rw [S.step_one_eq_transformed_ceiling, f₁]
    · rw [S.valuation_family_infty, SquareSummableGrading.step_eq_weight_neg_ceil, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, der_100, fun s => ?_⟩
  rw [← scaled_action_fixed, ← hL.place_outside s, ← marked_embedding_map_frame p]
  refine (dist_finite_modification_le p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ mab_100).trans_eq ?_)
  rw [Finset.card_map, card_one_point_triple, nsmul_eq_mul]
  push_cast
  ring
end Ari_102.PrimeLocalAnalysis.PrimeMass_1
