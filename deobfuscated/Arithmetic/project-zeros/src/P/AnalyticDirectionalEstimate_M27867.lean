module

public import P.ResidueDerivationData_M44821
public import P.PrimeWeightBoundOfUniformEstimate_M53282

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ResidueDerivationData

private theorem projection_action_invariant (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : (g • x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant]

private theorem permutation_smul_zero (g : configuration_permutation_subgroup prime_measure_index) : g • (0 : h.W.M.F) = 0 := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.eventually_bounded_scaled_displacement]

private theorem integral_test_smul (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : isi_100 (g • x) = isi_100 x := by
  show dist (g • x) 0 = dist x 0
  conv_lhs => rw [← permutation_smul_zero (h := h) g]
  exact _root_.dist_smul g x 0

private theorem smul_pair (g : configuration_permutation_subgroup prime_measure_index) (x x' : h.W.M.F) : g • (x ⊞₂ x') = g • x ⊞₂ g • x' := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_map_add]

private theorem sum_index_map_apply (x : h.W.M.F) : (sum_index_at h.toExt).φ x =
    Fin_101.map_mem_cone_of_maps_generators (exists_computable_bound (extension_finite_condition h.toExt)) (fun B => computable_bound_measure_preserving (extension_finite_condition h.toExt) Unit B) x := rfl

private theorem sum_index_preserves_projection (x : h.W.M.F) : ((sum_index_at h.toExt).φ x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [sum_index_map_apply]
  exact PrimeLocalAnalysis.cone_map_preserves_coordinate _ _ x

private theorem dist_extension_eq (x x' : h.W.M.F) :
    dist ((sum_index_at h.toExt).φ x) ((sum_index_at h.toExt).φ x') = dist x x' := by
  rw [sum_index_map_apply, sum_index_map_apply]
  exact (Fin_101.isometry_cone_map _ _).dist_eq x x'

private theorem integrality_invariant_under_extension (x : h.W.M.F) : isi_100 ((sum_index_at h.toExt).φ x) = isi_100 x := by
  rw [sum_index_map_apply]
  exact PrimeLocalAnalysis.map_preserves_integral_test _ _ x

private theorem sum_index_map_add (x x' : h.W.M.F) :
    (sum_index_at h.toExt).φ (x ⊞₂ x') = (sum_index_at h.toExt).φ x ⊞₂ (sum_index_at h.toExt).φ x' := by
  rw [sum_index_map_apply, sum_index_map_apply, sum_index_map_apply]
  exact Fin_101.map_binary_sum _ _ x x'

private theorem sum_index_equivariant (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) :
    (sum_index_at h.toExt).φ (g • x) = exists_map_of_aeval_eq_zero_iff g • (sum_index_at h.toExt).φ x :=
  matrix_projection_smul (extension_finite_condition h.toExt) g x

private theorem bounds_smul_transport (g : configuration_permutation_subgroup prime_measure_index) {Λ : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X} (hΛ : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g Λ = Λ)
    (x : h.W.M.F) (n : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X) :
    (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction Λ (g • x) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g n) =
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction Λ x n := by
  have e1 := NormalizedMeasureAction_1.pairing_action_invariant h p g x n
  have e2 := NormalizedMeasureAction_1.pairing_action_invariant h p g x Λ
  rw [hΛ] at e2
  show (h.exists_alg_closed_valuation_extension p).b (g • x) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g n) - (h.exists_alg_closed_valuation_extension p).b (g • x) Λ =
    (h.exists_alg_closed_valuation_extension p).b x n - (h.exists_alg_closed_valuation_extension p).b x Λ
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, e1, e2]

private theorem chart_density_bound (g : configuration_permutation_subgroup prime_measure_index) (n : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X) :
    (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.compact_chart_density_gluing ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g n) = (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.compact_chart_density_gluing n :=
  (h.exists_universal_polynomial_system p).compact_chart_density_gluing g n.pt.2

private theorem field_range_invariant (s : RationalShadowApproximation h p) (g : configuration_permutation_subgroup prime_measure_index) : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem (exists_map_of_aeval_eq_zero_iff g) s.field_range_le_of_ratios_generate = s.field_range_le_of_ratios_generate :=
  ProjectiveKobayashiChain.ext (Subtype.ext (s.exists_base_coordinates_of_galois_stable_line g))

private theorem comap_height_origin (s : RationalShadowApproximation h p) : trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 ProjectiveKobayashiChain.o = s.field_range_le_of_ratios_generate :=
  ProjectiveKobayashiChain.ext (Subtype.ext (reduction_origin_lattice s.combined_coordinates_mem_range.2))

private theorem gluing_valuation_eq_zero (s : RationalShadowApproximation h p) {m : s.differential_height_of_lattice_pairs.X} (hm : s.differential_height_of_lattice_pairs.compact_chart_density_gluing m = 0) :
    (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.compact_chart_density_gluing (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 m) = 0 := by
  have h0 : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing s.field_range_le_of_ratios_generate.pt.1 = 0 := s.combined_coordinates_mem_range.1
  have hm' : ((h.eval_sum_elim_eq_algebra_map_mul p).T.prime_condition_change_point s.field_range_le_of_ratios_generate.pt.1 s.combined_coordinates_mem_range.2).toCommensurableSublatticeFamily.compact_chart_density_gluing m.pt.1 = 0 := hm
  rw [chart_density_difference s.combined_coordinates_mem_range.2 m.pt.2, h0] at hm'
  have e : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 m).pt.1 = (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing m.pt.1 :=
    congrArg (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing (change_point_fst s.combined_coordinates_mem_range.2 m)
  exact e.trans (by simpa using hm')

private theorem abs_weighted_diff_le_dist_mul_dist {𝔏 X : Type*} [CompleteValuedLattice 𝔏] [MetricSpace X] (S : MetricApproximationData 𝔏 X) {Λ M : X}
    (hΛ : Λ ∈ S.Z) (hM : M ∈ S.Z) {a a' : Mri_100 𝔏} (ha : admissible_field_set a) (ha' : admissible_field_set a') :
    |S.local_exponent_sum_sub_correction Λ a M - S.local_exponent_sum_sub_correction Λ a' M| ≤ dist a a' * dist M Λ := by
  have e := S.abs_sub_le_mul_dist M hM Λ hΛ a a' ha ha'
  unfold MetricApproximationData.local_exponent_sum_sub_correction
  convert e using 2
  ring

private theorem exists_common_list_support (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset prime_measure_index, supported_on_variables I x) :
    ∃ J₀ : Finset prime_measure_index, ∀ x ∈ l, supported_on_variables J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, blo_104⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (blo_104 x hx).mono Finset.subset_union_right

theorem ana_100 (U : ResidueDerivationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → ∀ z : h.W.M.F, projective_point_field_condition h.toExt ρ z →
      quadruple_pair_condition h.toExt {y} {z} → ∀ m : U.s.differential_height_of_lattice_pairs.X, U.s.differential_height_of_lattice_pairs.compact_chart_density_gluing m = 0 → dist m ProjectiveKobayashiChain.o ≤ A * ρ →
        U.s.differential_height_of_lattice_pairs.b y m + U.s.differential_height_of_lattice_pairs.b z m - A * γ ≤ U.s.differential_height_of_lattice_pairs.b (y ⊞₂ z) m := by
  intro y u h_loc_99 z hz hyz m hm hmo
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_loc_99
  set S := PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p) with hS
  set φ := (sum_index_at h.toExt).φ with hφ
  obtain ⟨k, I, J, h_arg_1655, -, h_loc_24641, h_loc_22556⟩ := finsupp_dual_coordinate_relation h.toExt hyz g⁻¹ U.I₀
  have h_loc_646 : k • y = g⁻¹ • y := (h_loc_24641 y rfl).1
  have h_loc_22265 : supported_on_variables J (k • z) := h_loc_22556 z rfl
  obtain ⟨J₀, hJ₀⟩ := exists_common_list_support U.s.bounded_complexity_polynomial_locus
    (fun x hx => let ⟨I', _, hI'⟩ := U.s.nonproportional_of_distinct_unit_residues x hx; ⟨I', hI'⟩)
  obtain ⟨σ, h_arg_11871, h_loc_2414, invariant_pair_approx, h_arg_4955, -, h_le_3401⟩ := exists_permutation_fixing_field_range U.s J₀ hJ₀ h_arg_1655.symm
  set Λ := U.s.field_range_le_of_ratios_generate with h_arg_9361
  set M := (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem (exists_map_of_aeval_eq_zero_iff k) (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 m)) with hM
  have hb : ∀ x : h.W.M.F, U.s.differential_height_of_lattice_pairs.b x m = S.local_exponent_sum_sub_correction Λ (σ • φ (k • x)) M := by
    intro x
    rw [U.s.comap_height_valuation_bound_1 x hm, hM, bounds_smul_transport σ h_arg_11871, hφ, sum_index_equivariant, bounds_smul_transport (exists_map_of_aeval_eq_zero_iff k) (field_range_invariant U.s k)]
  have h_le_4271 : M ∈ S.Z := by
    show (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.compact_chart_density_gluing M = 0
    rw [hM, chart_density_bound, chart_density_bound]
    exact gluing_valuation_eq_zero U.s hm
  have h_lt_1094 : Λ ∈ S.AnalyticParametrization := U.s.combined_coordinates_mem_range
  have h_mem_2220 : Λ ∈ S.Z := S.parametrization_subset h_lt_1094
  have hD : dist M Λ ≤ A * ρ := by
    have e1 : dist M Λ = dist (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 m) Λ := by
      calc dist M Λ = dist ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem (exists_map_of_aeval_eq_zero_iff k) (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 m)))
            ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem (exists_map_of_aeval_eq_zero_iff k) Λ)) := by rw [field_range_invariant U.s k, h_arg_11871]
        _ = dist (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 m) Λ := by
          rw [((h.exists_universal_polynomial_system p).isometry_action σ).dist_eq, ((h.exists_universal_polynomial_system p).isometry_action (exists_map_of_aeval_eq_zero_iff k)).dist_eq]
    have e2 : dist (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 m) Λ = dist m ProjectiveKobayashiChain.o := by
      calc dist (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 m) Λ = dist (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 m) (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2 ProjectiveKobayashiChain.o) := by
            rw [comap_height_origin U.s]
        _ = dist m ProjectiveKobayashiChain.o := (trdeg_of_independent_coordinate_polynomials U.s.combined_coordinates_mem_range.2).dist_eq m ProjectiveKobayashiChain.o
    rw [e1, e2]
    exact hmo
  have hD0 : 0 ≤ dist M Λ := dist_nonneg
  set y₁ := φ (U.galois_coordinate_eq i).1 with hy₁
  have h_mem_170 : y₁ ∈ U.Y := (U.mem i).1
  have h_loc_22165 : admissible_field_set y₁ := (U.presentation_polynomials.1 y₁ h_mem_170).1
  set pol_105 := σ • φ (k • y) with h_mem_1528
  set ScaledDerivationConditions := σ • φ (k • z) with h_diff
  have h_loc_4175 : admissible_field_set pol_105 := by
    show pol_105.mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [h_mem_1528, projection_action_invariant, sum_index_preserves_projection, projection_action_invariant]
    exact hy0
  have h_loc_22324 : ScaledDerivationConditions.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [h_diff, projection_action_invariant, sum_index_preserves_projection, projection_action_invariant]
    exact hz.1
  have h_le_4537 : isi_100 ScaledDerivationConditions ≤ ρ := by
    rw [h_diff, integral_test_smul, integrality_invariant_under_extension, integral_test_smul]
    exact hz.2
  have h_loc_12048 : supported_on_variables invariant_pair_approx ScaledDerivationConditions := h_le_3401 (k • z) h_loc_22265
  obtain ⟨h_loc_21597, h_arg_5705, h_arg_3837, h_arg_7202, h_arg_9671⟩ := exists_supported_approximation h.toExt h_loc_22324 h_loc_12048 U.theta_pos_3
  have h_le_7818 : isi_100 h_loc_21597 ≤ ρ + U.θ := by
    have := dist_triangle h_loc_21597 ScaledDerivationConditions 0
    have e : isi_100 h_loc_21597 = dist h_loc_21597 0 := rfl
    have e' : isi_100 ScaledDerivationConditions = dist ScaledDerivationConditions 0 := rfl
    rw [dist_comm] at h_arg_9671
    linarith
  have h_loc_7232 : U.t • h_loc_21597 ∈ local_field_ball h.toExt U.r' := by
    refine ⟨MetricApproximationData.admissible_field_set_smul h_arg_5705 U.t, ?_, ?_, invariant_pair_approx, h_arg_4955, ?_⟩
    · obtain ⟨a, ha⟩ := h_arg_3837
      exact ⟨U.t * a, ha.smul U.t⟩
    · rw [MetricCone.gauss_valuation_smul]
      calc (U.t : ℝ) * isi_100 h_loc_21597 ≤ U.t * (ρ + U.θ) := mul_le_mul_of_nonneg_left h_le_7818 U.t.2
        _ ≤ U.r' := U.le_of_maximal_lie_bound
    · intro g' I' hg' hd
      have e := h_arg_7202 g' I' hg' hd
      rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
      rw [NormalizedMeasureAction.permutation_smul, e]
  have hsup := MetricApproximationData.UniformTestBounds.ana_100 S h_lt_1094 U.der_100 U.presentation_polynomials U.adm h_mem_170 h_arg_5705 h_arg_3837 U.prime_measure_estimate_pos h_loc_7232 h_le_4271
  have hdy : dist pol_105 y₁ ≤ U.θ := by
    have hfix : σ • y₁ = y₁ := h_loc_2414 (U.galois_coordinate_eq i).1 (U.support_condition i).1
    rw [h_mem_1528, ← hfix, _root_.dist_smul, hy₁, dist_extension_eq, h_loc_646]
    have e1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have e2 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.galois_coordinate_eq i).1
    have spe_100 := (U.mab_100 i).1
    rw [dist_comm (U.galois_coordinate_eq i).1] at spe_100
    linarith
  have h_lt_573 : dist ScaledDerivationConditions h_loc_21597 ≤ U.θ := h_arg_9671
  have hdb : dist (pol_105 ⊞₂ ScaledDerivationConditions) (y₁ ⊞₂ h_loc_21597) ≤ 2 * U.θ := by
    have := dist_translate_scaled_sum pol_105 ScaledDerivationConditions y₁ h_loc_21597
    linarith
  have height_bound_scaled_monomial : σ • φ (k • (y ⊞₂ z)) = pol_105 ⊞₂ ScaledDerivationConditions := by
    rw [smul_pair, hφ, sum_index_map_add, smul_pair]
  have h_loc_2862 : admissible_field_set (pol_105 ⊞₂ ScaledDerivationConditions) := by
    show (pol_105 ⊞₂ ScaledDerivationConditions).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.filtration_sum_projection, h_loc_4175, h_loc_22324, add_zero]
  have h_loc_12815 : admissible_field_set (y₁ ⊞₂ h_loc_21597) := by
    show (y₁ ⊞₂ h_loc_21597).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.filtration_sum_projection, h_loc_22165, h_arg_5705, add_zero]
  have l1 := abs_weighted_diff_le_dist_mul_dist S h_mem_2220 h_le_4271 h_loc_4175 h_loc_22165
  have exists_square_decomposition_of_quartic := abs_weighted_diff_le_dist_mul_dist S h_mem_2220 h_le_4271 h_loc_22324 h_arg_5705
  have exi_119 := abs_weighted_diff_le_dist_mul_dist S h_mem_2220 h_le_4271 h_loc_12815 h_loc_2862
  rw [dist_comm] at exi_119
  rw [hb y, hb z, hb (y ⊞₂ z), height_bound_scaled_monomial]
  have hθ := U.theta_pos_3
  have h_le_5217 : 0 ≤ (A : ℝ) * ρ := hD0.trans hD
  have m1 : dist pol_105 y₁ * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hdy hD hD0 hθ.le
  have dot_product_singleton_words : dist ScaledDerivationConditions h_loc_21597 * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul h_lt_573 hD hD0 hθ.le
  have ad_cube_apply_eq_ad_apply : dist (pol_105 ⊞₂ ScaledDerivationConditions) (y₁ ⊞₂ h_loc_21597) * dist M Λ ≤ 2 * U.θ * (A * ρ) :=
    mul_le_mul hdb hD hD0 (by linarith)
  have hq : dist Λ M ^ 2 / (2 * U.t) ≤ (A * ρ) ^ 2 / (2 * U.t) := by
    have ht : (0 : ℝ) < 2 * U.t := by have := U.prime_measure_estimate_pos; positivity
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm]
    exact pow_le_pow_left₀ hD0 hD 2
  have a1 := (abs_le.1 l1).2
  have a2 := (abs_le.1 exists_square_decomposition_of_quartic).2
  have a3 := (abs_le.1 exi_119).2
  nlinarith [mul_nonneg hθ.le h_le_5217]

end ResidueDerivationData

end ExtendedRiemannHypothesis_1.Sub_100
