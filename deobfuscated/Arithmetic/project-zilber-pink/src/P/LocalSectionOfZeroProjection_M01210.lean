module
public import P.ScaledDistanceComparison_M31661
public import P.ExistsDisjointRenaming_M12358
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.PrimeWeightBoundOfUniformEstimate_M53282
public import P.BoundedParameterSetOfLoc_M68071
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.ValCongrOfEqOnSupport_M58202
public import P.ExistsResidueSpecialization_M85227

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L}

theorem local_section_of_zero_projection (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {I₀ local_section_transform : Finset prime_measure_index} (hd : Disjoint I₀ local_section_transform)
    {a : configuration_space prime_measure_index} (ha : a.EventualResidueModel) (hu : supported_on_variables I₀ (h.W.F a)) {x : h.W.M.F} (hx : supported_on_variables local_section_transform x)
    (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : (h.exists_alg_closed_valuation_extension p).b (h.W.F a) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) ≤ 0 := by
  obtain ⟨I, haI⟩ := ha
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := com_125.exists_disjoint_renaming haI (I \ I₀) (I ∪ I₀ ∪ local_section_transform) (fun n hn => by simp [hn])
  have h_loc_5696 : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have h_loc_12137 : Disjoint T' local_section_transform := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : h.W.F (a.move g₀.1) = h.W.F a := by
    have h1 : g₀ • h.W.F a = h.W.F a :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, h_loc_5696.symm⟩)
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.configuration_map_equivariant _ _ ⟨I, haI⟩] at h1
    exact h1
  set p₂ := a.move g₀.1 with h_arg_2193
  set I₂ := (I \ (I \ I₀)) ∪ T' with h_arg_11915
  have hI₂ : Disjoint I₂ local_section_transform := by
    refine Finset.disjoint_union_left.mpr ⟨?_, h_loc_12137⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have h_loc_6887 : p₂.EventualResidueModel := ⟨I₂, hp₂⟩
  have hvol : (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) = 0 := ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties x x).2.1
  set β := (h.exists_alg_closed_valuation_extension p).b (h.W.F a) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : configuration_space prime_measure_index) (K : Finset prime_measure_index), q.FiniteLeftContinuousFiltration K ∧ Disjoint K local_section_transform ∧
      isi_100 (h.W.F q) ^ 2 = N * isi_100 (h.W.F a) ^ 2 ∧ (N : ℝ) * β ≤ (h.exists_alg_closed_valuation_extension p).b (h.W.F q) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, h_loc_11889, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := com_125.exists_disjoint_renaming hp₂ I₂ (I₂ ∪ K ∪ local_section_transform) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).FiniteLeftContinuousFiltration J' := hp₃.finite_left_continuous_filtration_mono (by intro n hn; simp at hn ⊢; tauto)
      have h_loc_25237 : Disjoint J' local_section_transform := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have h_loc_6544 : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, h_loc_25237.symm⟩)
      have hu' : h.W.F (p₂.move g.1) = g • h.W.F a := by
        rw [← hF, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.configuration_map_equivariant _ _ h_loc_6887]
      have h_loc_17231 : q.EventualResidueModel := ⟨K, h_loc_11889⟩
      have h_loc_18426 : (p₂.move g.1).EventualResidueModel := ⟨J', hp₃'⟩
      have tan_101 : (h.W.F q).mul_volume_ball_le_lintegral_of_circle_average = 0 := (h.W.eventual_residue_invariants h_loc_17231).1
      have h_ne_zero_415 : (h.W.F (p₂.move g.1)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (h.W.eventual_residue_invariants h_loc_18426).1
      have h_loc_12229 : isi_100 (h.W.F (p₂.move g.1)) = isi_100 (h.W.F a) := by
        rw [(h.W.eventual_residue_invariants h_loc_18426).2, configuration_space.EventualResidueModel.norm_move h_loc_6887 (show admissible_permutation g.1 from g.2),
          ← (h.W.eventual_residue_invariants h_loc_6887).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', h_loc_11889.add hp₃' h_loc_6544, Finset.disjoint_union_left.mpr ⟨hK, h_loc_25237⟩, ?_, ?_⟩
      · rw [h.W.add K J' q _ h_loc_11889 hp₃' h_loc_6544, norm_add_sq_1, h.W.pairing_eq_zero_of_disjoint_support h_loc_11889 hp₃' h_loc_6544, hn, h_loc_12229]
        push_cast
        ring
      · rw [h.W.add K J' q _ h_loc_11889 hp₃' h_loc_6544]
        have hiso : ∀ t : ℝ≥0, dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • h.W.F q)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • h.W.F (p₂.move g.1))) =
            t * dist (h.W.F q) (h.W.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((h.exists_alg_closed_valuation_extension p).filtration_projection_properties (h.W.F q) (h.W.F q)).2.2.2.1,
              ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties (h.W.F (p₂.move g.1)) (h.W.F q)).2.2.2.1]
            simp
          · have h_lt_269 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := h.W.scale t q ht h_loc_17231
            have finite_family_of_valuation_bound := h.W.scale t (p₂.move g.1) ht h_loc_18426
            have hqs : (q.eval_weighted_homogeneous_scale t).EventualResidueModel := ⟨K, h_loc_11889.eval_weighted_homogeneous_scale h_lt_269⟩
            have hus : ((p₂.move g.1).eval_weighted_homogeneous_scale t).EventualResidueModel := ⟨J', hp₃'.eval_weighted_homogeneous_scale h_lt_269⟩
            rw [← hsq, ← finite_family_of_valuation_bound, hI p _ _ hqs hus, normalize_eq_self_of_zero (h.W.eventual_residue_invariants hqs).1,
              normalize_eq_self_of_zero (h.W.eventual_residue_invariants hus).1, hsq, finite_family_of_valuation_bound, MetricCone.dist_smul_smul]
        have height_bound_scaled_monomial := pair_weight_le_of_density_zero (h.exists_alg_closed_valuation_extension p) tan_101 h_ne_zero_415 hiso hvol
        have hb' : (h.exists_alg_closed_valuation_extension p).b (h.W.F (p₂.move g.1)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) = β := by
          rw [hu', NormalizedMeasureAction.smul_eq_left_mul_matrix]
          conv_lhs => rw [← hgx, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction_1.equivariant_permutation h p g x,
            NormalizedMeasureAction_1.pairing_action_invariant h p g (h.W.F a) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x)]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := isi_100 (h.W.F a) * isi_100 x with hc
  have hc0 : 0 ≤ c := mul_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have h_lt_149 : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, h_loc_11889, -, hn, hb⟩ := key N hN1
  have tan_101 : (h.W.F q).mul_volume_ball_le_lintegral_of_circle_average = 0 := (h.W.eventual_residue_invariants ⟨K, h_loc_11889⟩).1
  have habs := (h.exists_alg_closed_valuation_extension p).abs_coordinate_le_mul_dist (h.W.F q) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x)
  rw [(h.exists_alg_closed_valuation_extension p).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero tan_101, normalize_eq_self_of_zero hx0] at habs
  have h1 : (N : ℝ) * β ≤ isi_100 (h.W.F q) * isi_100 x := hb.trans (le_abs_self _ |>.trans habs)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (isi_100 (h.W.F q) * isi_100 x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h_le_1119.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * isi_100 (h.W.F a) ^ 2 * isi_100 x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this h_le_1119
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at h_lt_149
  linarith

theorem bounded_parameter_of_zero_component (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (int_109 : Indep Z Z') {a : configuration_space prime_measure_index} (ha : a.EventualResidueModel) (hu : bou_100 Z (h.W.F a)) {x : h.W.M.F} (hx : bou_100 Z' x)
    (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : (h.exists_alg_closed_valuation_extension p).b (h.W.F a) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) ≤ 0 := by
  classical
  obtain ⟨B, h_mem_481, h_loc_23800⟩ := int_109.periodic_relation_of_coefficients
  have hon := FiniteMeasureModels.filtered_generator_condition_move h_mem_481 B.g⁻¹
  have hoff := FiniteMeasureModels.filtered_generator_move h_loc_23800 B.g⁻¹
  rw [FiniteMeasureModels.move_inverse_eq_indices] at hon hoff
  have h_linIndep_45 : DependsOn (prime_power_lift_condition_reindex B.g⁻¹ Z) (B.I : Set prime_measure_index) := by
    rw [depends_on_iff_kernel_condition]
    simpa [FilteredNilpotentGenerators.filtered_generator_condition_1, FilteredNilpotentGenerators.exists_complex_lattice_realization, FilteredNilpotentGenerators.extract_weighted_indices, RelationTerm.power_series_evaluation_condition, RelationTerm.move_one] using hon
  obtain ⟨J, blo_104⟩ := hoff.1
  have h_le_3606 : exists_common_exceptional_integer B.I ≤ Setoid.ker (prime_power_lift_condition_reindex B.g⁻¹ Z') := by
    simpa [FilteredNilpotentGenerators.filtered_generator_condition, FilteredNilpotentGenerators.local_orbit_comparison, FilteredNilpotentGenerators.extract_weighted_indices, RelationTerm.move_one] using hoff.2
  have h_loc_1795 : DependsOn (prime_power_lift_condition_reindex B.g⁻¹ Z') ((J \ B.I : Finset prime_measure_index) : Set prime_measure_index) := by
    intro ω ω' hω
    let h_loc_8995 : characteristic_locus := fun n => if n ∈ B.I then ω' n else ω n
    have h1 : prime_power_lift_condition_reindex B.g⁻¹ Z' h_loc_8995 = prime_power_lift_condition_reindex B.g⁻¹ Z' ω :=
      h_le_3606 (show (fun n : {n // n ∉ B.I} => h_loc_8995 n.1) = fun n : {n // n ∉ B.I} => ω n.1 from
        funext fun n => by simp [h_loc_8995, n.2])
    have h2 : prime_power_lift_condition_reindex B.g⁻¹ Z' h_loc_8995 = prime_power_lift_condition_reindex B.g⁻¹ Z' ω' := blo_104 (fun n hn => by
      by_cases hnI : n ∈ B.I
      · simp [h_loc_8995, hnI]
      · simp only [h_loc_8995, hnI, if_false]
        exact hω n (by simp [hn, hnI]))
    rw [← h1, h2]
  have hu₁ : supported_on_variables B.I (B.g⁻¹ • h.W.F a) := (hu.smul B.g⁻¹).supported_on_of_depends_on h_linIndep_45
  have hx₁ : supported_on_variables (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).supported_on_of_depends_on h_loc_1795
  have hF : B.g⁻¹ • h.W.F a = h.W.F (a.move (B.g⁻¹).1) := by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.configuration_map_equivariant _ _ ha]
  rw [hF] at hu₁
  have h_ne_zero_642 : (B.g⁻¹ • x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [(smul_preserves_invariants (W := h.W) B.g⁻¹ x).2, hx0]
  have hb := local_section_of_zero_projection hI p Finset.disjoint_sdiff (ha.move (show admissible_permutation (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ h_ne_zero_642
  rw [← hF, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction_1.equivariant_permutation h p B.g⁻¹ x,
    NormalizedMeasureAction_1.pairing_action_invariant h p B.g⁻¹ (h.W.F a) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x)] at hb
  exact hb

end com_125.Field.Quantitative_1
