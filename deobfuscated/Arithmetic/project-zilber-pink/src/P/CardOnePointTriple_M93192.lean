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
theorem one_point_map_zero : exists_intermediate_field_with_indep_generators (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem exists_polynomial_multiplier_of_growth : exists_intermediate_field_with_indep_generators (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem representative_infty : exists_intermediate_field_with_indep_generators (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def filtration_data_of_injective_cast : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_one_point_triple : (filtration_data_of_injective_cast p).card = 3 := by
  simp [filtration_data_of_injective_cast]

open Classical in
theorem marked_embedding_map_frame : (filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [filtration_data_of_injective_cast, one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty]
end coprime_plane_polynomial_conditions

theorem exists_uniform_step_approximation {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) (j : ℕ) :
    ∃ S : SpecialLinearAction M, (∀ y, filtration_family_condition L y → ∀ a, S.UniformTestBounds (y.step a)) ∧
      (∀ i : ℤ, S.toSquareSummableGrading.finrank_le_sum_local_contributions i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toSquareSummableGrading.finrank_le_sum_local_contributions i).transform_submodule (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toSquareSummableGrading.weight_lt_of_boundary_bound i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have a₀ := one_point_map_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := exists_polynomial_multiplier_of_growth (K := K) p ▸ ha (1 : ZMod p)
  have h_loc_18639 := one_point_map_zero (K := K) p ▸ hL.adj_100 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ := exists_polynomial_multiplier_of_growth (K := K) p ▸ hL.adj_100 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have h_loc_657 := one_point_map_zero (K := K) p ▸ exists_polynomial_multiplier_of_growth (K := K) p ▸ hL.adj_100 (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, trace_span_of_paired_scalars⟩ := exi_147 h_loc_18639
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have lt_one_of_mul_lt_1 := fun i : ℤ => lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h => by gcongr
  have k := hL.submodule_le_of_prime_scale p ha j G fun i => ⟨ge i, lt_one_of_mul_lt_1 i⟩
  obtain ⟨k₁, k₂⟩ := grading_filtration_bounds G P anti fun n i => by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, h_loc_22808, hu, hst⟩ := grading_of_complementary_filtration G P anti (fun i => by rw [lt_one_of_mul_lt_1]; exact o₁.is_compl_step_of_mass_zero (a₁ _))
    (fun i => by rw [ge, Int.cast_neg, neg_div]; exact h_loc_657.is_compl_step_of_mass_zero (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.projective_pair_bound
  subst h_loc_22808
  refine ⟨S', fun y hy a => hst _ (fun i => trace_span_of_paired_scalars _ (hy.2.1 a) i) (fun i => ?_) (fun i => ?_), ge, hu, lt_one_of_mul_lt_1⟩
  · rw [lt_one_of_mul_lt_1]
    exact (o₁.com_101 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (h_loc_657.com_101 _).1 (hy.1 a).symm _ (a₁ _)

theorem rounded_step_dist_le {L : Type*} [CompleteValuedLattice L] {x w : Mri_100 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(paired_integrals_eq_diagonal L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [Mri_100.smul_step_bounds (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a => by field_simp
  refine (Mri_100.dist_le_of_mutual_shift (δ := 1 / (2 * Q)) (by positivity) (fun a => ?_) (fun a => ?_)).trans_eq (by ring)
  all_goals simp only [step, Mri_100.shift_step]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem uniform_test_zero_step (S : GradedOperatorFamilies M) (a : ℝ) : S.UniformTestBounds ((0 : BoundedLieFiltration M).step a) := by
  rw [Mri_100.zero_step]
  split_ifs <;> simp [GradedOperatorFamilies.UniformTestBounds, Stab, int_102.Sub.transform_submodule_bot]

theorem mapped_action_fixed (S : SpecialLinearAction M) (s : OnePoint (ZMod p)) :
    finite_point_modification p ((filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators p)) S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s) = S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s) := by
  have h := S.weighted_filtration_transfer p (filtration_data_of_injective_cast p) (fun _ => 0) (fun _ _ a => uniform_test_zero_step S.toGradedOperatorFamilies a) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) s
  obtain ⟨d, φ⟩ := projective_weight_estimate (filtration_data_of_injective_cast p) 1 (by norm_num [card_one_point_triple]) le_rfl
  have d₁ : projective_weight_sum_2 (filtration_data_of_injective_cast p) (fun _ => (1 : ℝ≥0)) = 1 := by norm_num [card_one_point_triple] at d; exact d
  rw [d₁, show weighted_point_map (filtration_data_of_injective_cast p) (fun _ => (1 : ℝ≥0)) = id from
    φ (by rw [show projective_set_weight (filtration_data_of_injective_cast p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, box_zero_eq_top, finite_point_modification_zero, id_eq] using h

theorem scaled_action_fixed (S : SpecialLinearAction M) (j : ℕ) (s : OnePoint (ZMod p)) :
    finite_point_modification p ((filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family v) (exists_intermediate_field_with_indep_generators p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := rectification_map p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family v) (exists_intermediate_field_with_indep_generators p s) (filtration_data_of_injective_cast p) j
  simp only [smul_inv_smul₀ hq, (specialization_independent p j s).1, mapped_action_fixed] at h
  rw [h, inv_smul_smul₀ hq]

theorem projective_pair_bound {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) (j : ℕ) :
    ∃ S : SpecialLinearAction M, (∀ y, filtration_family_condition L y → ∀ a, S.UniformTestBounds (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s)) ≤ 3 / 2 * √M.paired_integrals_eq_diagonal / p ^ j := by
  obtain ⟨S, der_100, ge, u, lt⟩ := exists_uniform_step_approximation p hL ha j
  refine ⟨S, der_100, fun s => ?_⟩
  have flag : ∀ x w : BoundedLieFiltration M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.paired_integrals_eq_diagonal / p ^ j := fun x w hw => by
    have := rounded_step_dist_le (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a => by simpa using hw a
    rwa [show paired_integrals_eq_diagonal (PeriodPairCorrespondence M) = M.paired_integrals_eq_diagonal from Fin_101.weight_integral_eq_double_sum, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (filtration_data_of_injective_cast p).map (exists_intermediate_field_with_indep_generators (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.exists_compatible_valuation_family v) (L v) ≤ 1 / 2 * √M.paired_integrals_eq_diagonal / p ^ j := fun v wed_100 => by
    simp only [marked_embedding_map_frame, Finset.mem_insert, Finset.mem_singleton] at wed_100
    rcases wed_100 with rfl | rfl | rfl <;> refine flag _ _ fun a => ?_
    · rw [S.valuation_family_zero_eq_weight]; exact ge _
    · rw [S.step_one_eq_transformed_ceiling, u]
    · rw [S.valuation_family_infty]
      show S.toSquareSummableGrading.weight_lt_of_boundary_bound (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.place_outside s
  rw [← marked_embedding_map_frame (K := K) p] at e₂
  rw [← scaled_action_fixed, ← e₂]
  refine (dist_finite_modification_le p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [Finset.card_map, card_one_point_triple, nsmul_eq_mul]
  push_cast
  ring
end Ari_102.PrimeLocalAnalysis.PrimeMass_1
