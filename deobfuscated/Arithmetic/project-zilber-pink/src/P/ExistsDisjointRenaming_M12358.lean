module

public import P.ScaledDistanceComparison_M31661
public import P.SatisfiesMaskedBounds_M82434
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
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

theorem exists_disjoint_renaming {p : configuration_space prime_measure_index} {I : Finset prime_measure_index} (hp : p.FiniteLeftContinuousFiltration I) (J B : Finset prime_measure_index) (hIB : I ⊆ B) :
    ∃ (g : residue_coordinate_space) (J' : Finset prime_measure_index), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).FiniteLeftContinuousFiltration ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := FiniteCounting_2.exists_negating_reindexing J B
  have hs : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have h_loc_25116 : Renaming (FiniteCounting_2.residue_space_permutation σ hs) (J ∪ J.image σ) := FiniteCounting_2.renaming_of_fixed_complement_1 hs hfix
  refine ⟨⟨FiniteCounting_2.residue_space_permutation σ hs, show admissible_permutation _ from ⟨_, h_loc_25116⟩⟩, J.image σ, hd, h_loc_25116, ?_⟩
  have homogeneous_component_mem_move := hp.move (FiniteCounting_2.integral_tuple_move_eq_image hs I) (FiniteCounting_2.exceptional_integer_move_eq_image hs I)
  refine homogeneous_component_mem_move.finite_left_continuous_filtration_mono ?_
  intro m hm
  rw [Finset.mem_image] at hm
  obtain ⟨n, hnI, rfl⟩ := hm
  by_cases h_mem_733 : n ∈ J
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ h_mem_733)
  · have hn' : n ∉ J.image σ := fun h =>
      Finset.disjoint_left.mp hd h (Finset.mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [h_mem_733, hn'])]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI, h_mem_733⟩)

variable {A : DenseRationalPlaceSystem}

theorem local_section_of_zero_projection (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {I₀ local_section_transform : Finset prime_measure_index} (hd : Disjoint I₀ local_section_transform)
    {p : configuration_space prime_measure_index} (hp : p.EventualResidueModel) (hu : supported_on_variables I₀ (A.F p)) {x : A.M.F} (hx : supported_on_variables local_section_transform x)
    (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) ≤ 0 := by
  obtain ⟨I, hpI⟩ := hp
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := exists_disjoint_renaming hpI (I \ I₀) (I ∪ I₀ ∪ local_section_transform) (fun n hn => by simp [hn])
  have h_loc_5696 : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have h_loc_12137 : Disjoint T' local_section_transform := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : A.F (p.move g₀.1) = A.F p := by
    have h1 : g₀ • A.F p = A.F p :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, h_loc_5696.symm⟩)
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.configuration_map_equivariant _ _ ⟨I, hpI⟩] at h1
    exact h1
  set p₂ := p.move g₀.1 with h_arg_2193
  set I₂ := (I \ (I \ I₀)) ∪ T' with h_arg_11915
  have hI₂ : Disjoint I₂ local_section_transform := by
    refine Finset.disjoint_union_left.mpr ⟨?_, h_loc_12137⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have h_loc_6887 : p₂.EventualResidueModel := ⟨I₂, hp₂⟩
  have hvol : (A.pl ℓ).compact_chart_density_gluing ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) = 0 := ((A.pl ℓ).filtration_projection_properties x x).2.1
  set β := (A.pl ℓ).b (A.F p) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : configuration_space prime_measure_index) (K : Finset prime_measure_index), q.FiniteLeftContinuousFiltration K ∧ Disjoint K local_section_transform ∧
      isi_100 (A.F q) ^ 2 = N * isi_100 (A.F p) ^ 2 ∧ (N : ℝ) * β ≤ (A.pl ℓ).b (A.F q) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, h_loc_11889, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := exists_disjoint_renaming hp₂ I₂ (I₂ ∪ K ∪ local_section_transform) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).FiniteLeftContinuousFiltration J' := hp₃.finite_left_continuous_filtration_mono (by intro n hn; simp at hn ⊢; tauto)
      have h_loc_25237 : Disjoint J' local_section_transform := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have h_loc_6544 : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, h_loc_25237.symm⟩)
      have hu' : A.F (p₂.move g.1) = g • A.F p := by
        rw [← hF, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.configuration_map_equivariant _ _ h_loc_6887]
      have h_loc_17231 : q.EventualResidueModel := ⟨K, h_loc_11889⟩
      have h_loc_18426 : (p₂.move g.1).EventualResidueModel := ⟨J', hp₃'⟩
      have tan_101 : (A.F q).mul_volume_ball_le_lintegral_of_circle_average = 0 := (A.toNormalizedMeasureAction.eventual_residue_invariants h_loc_17231).1
      have h_ne_zero_415 : (A.F (p₂.move g.1)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (A.toNormalizedMeasureAction.eventual_residue_invariants h_loc_18426).1
      have h_loc_12229 : isi_100 (A.F (p₂.move g.1)) = isi_100 (A.F p) := by
        rw [(A.toNormalizedMeasureAction.eventual_residue_invariants h_loc_18426).2, configuration_space.EventualResidueModel.norm_move h_loc_6887 (show admissible_permutation g.1 from g.2),
          ← (A.toNormalizedMeasureAction.eventual_residue_invariants h_loc_6887).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', h_loc_11889.add hp₃' h_loc_6544, Finset.disjoint_union_left.mpr ⟨hK, h_loc_25237⟩, ?_, ?_⟩
      · rw [A.toNormalizedMeasureAction.add K J' q _ h_loc_11889 hp₃' h_loc_6544, norm_add_sq_1, A.toNormalizedMeasureAction.pairing_eq_zero_of_disjoint_support h_loc_11889 hp₃' h_loc_6544, hn,
          h_loc_12229]
        push_cast
        ring
      · rw [A.toNormalizedMeasureAction.add K J' q _ h_loc_11889 hp₃' h_loc_6544]
        have hiso : ∀ t : ℝ≥0, dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (t • A.F q)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (t • A.F (p₂.move g.1))) =
            t * dist (A.F q) (A.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((A.pl ℓ).filtration_projection_properties (A.F q) (A.F q)).2.2.2.1,
              ((A.pl ℓ).filtration_projection_properties (A.F (p₂.move g.1)) (A.F q)).2.2.2.1]
            simp
          · have h_lt_269 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := A.toNormalizedMeasureAction.scale t q ht h_loc_17231
            have finite_family_of_valuation_bound := A.toNormalizedMeasureAction.scale t (p₂.move g.1) ht h_loc_18426
            have hqs : (q.eval_weighted_homogeneous_scale t).EventualResidueModel := ⟨K, h_loc_11889.eval_weighted_homogeneous_scale h_lt_269⟩
            have hus : ((p₂.move g.1).eval_weighted_homogeneous_scale t).EventualResidueModel := ⟨J', hp₃'.eval_weighted_homogeneous_scale h_lt_269⟩
            rw [← hsq, ← finite_family_of_valuation_bound, hI ℓ _ _ hqs hus, normalize_eq_self_of_zero (A.toNormalizedMeasureAction.eventual_residue_invariants hqs).1,
              normalize_eq_self_of_zero (A.toNormalizedMeasureAction.eventual_residue_invariants hus).1, hsq, finite_family_of_valuation_bound, MetricCone.dist_smul_smul]
        have height_bound_scaled_monomial := pair_weight_le_of_density_zero (A.pl ℓ) tan_101 h_ne_zero_415 hiso hvol
        have hb' : (A.pl ℓ).b (A.F (p₂.move g.1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) = β := by
          have e1 := (DenseRationalPlaceSystem.action_equivariant_and_weight_invariant (A := A) ℓ g x (A.F p) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x))
          rw [hu', NormalizedMeasureAction.smul_eq_left_mul_matrix]
          conv_lhs => rw [← hgx, NormalizedMeasureAction.smul_eq_left_mul_matrix, e1.1, e1.2]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := isi_100 (A.F p) * isi_100 x with hc
  have hc0 : 0 ≤ c := mul_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have h_lt_149 : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, h_loc_11889, -, hn, hb⟩ := key N hN1
  have tan_101 : (A.F q).mul_volume_ball_le_lintegral_of_circle_average = 0 := (A.toNormalizedMeasureAction.eventual_residue_invariants ⟨K, h_loc_11889⟩).1
  have habs := (A.pl ℓ).abs_coordinate_le_mul_dist (A.F q) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x)
  rw [(A.pl ℓ).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero tan_101, normalize_eq_self_of_zero hx0] at habs
  have h1 : (N : ℝ) * β ≤ isi_100 (A.F q) * isi_100 x := hb.trans (le_abs_self _ |>.trans habs)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (isi_100 (A.F q) * isi_100 x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h_le_1119.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * isi_100 (A.F p) ^ 2 * isi_100 x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this h_le_1119
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at h_lt_149
  linarith

theorem bounded_parameter_of_zero_component (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    (int_109 : Indep Z Z') {p : configuration_space prime_measure_index} (hp : p.EventualResidueModel) (hu : bou_100 Z (A.F p)) {x : A.M.F} (hx : bou_100 Z' x)
    (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) ≤ 0 := by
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
  have hu₁ : supported_on_variables B.I (B.g⁻¹ • A.F p) := (hu.smul B.g⁻¹).supported_on_of_depends_on h_linIndep_45
  have hx₁ : supported_on_variables (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).supported_on_of_depends_on h_loc_1795
  have hF : B.g⁻¹ • A.F p = A.F (p.move (B.g⁻¹).1) := by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.configuration_map_equivariant _ _ hp]
  rw [hF] at hu₁
  have h_ne_zero_642 : (B.g⁻¹ • x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [(smul_preserves_invariants (W := A.toNormalizedMeasureAction) B.g⁻¹ x).2, hx0]
  have hb := local_section_of_zero_projection hI ℓ Finset.disjoint_sdiff (hp.move (show admissible_permutation (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ h_ne_zero_642
  rw [← hF, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, (DenseRationalPlaceSystem.action_equivariant_and_weight_invariant (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x)).1,
    (DenseRationalPlaceSystem.action_equivariant_and_weight_invariant (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x)).2] at hb
  exact hb

end com_125
