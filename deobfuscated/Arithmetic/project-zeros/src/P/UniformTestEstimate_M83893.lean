module

public import P.ResidueDerivationData_M44821
public import P.SelfPairingsEquivariant_M95018
public import P.PairingActionInvariant_M21962
public import P.PrimeWeightBoundOfUniformEstimate_M53282
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

namespace GaloisArithmetic_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subgroup_smul_dist_eq (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) (a b : h.W.M.F) : dist (g • a) (g • b) = dist a b :=
  (h.W.isometry_configuration_permutation g).dist_eq a b

theorem prime_local_test_smul (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) (a : h.W.M.F) : isi_100 (g • a) = isi_100 a := by
  show dist (g • a) 0 = dist a 0
  rw [← subgroup_smul_dist_eq h g a 0]
  congr 1
  exact (h.W.eventually_bounded_scaled_displacement g).symm

theorem projection_coloring_action (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) (a : h.W.M.F) : (g • a).mul_volume_ball_le_lintegral_of_circle_average = a.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant]

theorem permutation_smul_comm_2 (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.permutation_smul, ← NormalizedMeasureAction.smul_eq_left_mul_matrix]

theorem permutation_scaled_sum (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.permutation_smul, NormalizedMeasureAction.action_map_add]

theorem supported_variables_smul (h : Ext L) {I : Finset prime_measure_index} {a : h.W.M.F} (ha : supported_on_variables I a) (c : ℝ≥0) :
    supported_on_variables I (c • a) := fun g I' hg hd => by
  rw [permutation_smul_comm_2 h g c a, ha g I' hg hd]

theorem supported_on_union (h : Ext L) {I : Finset prime_measure_index} {a b : h.W.M.F} (ha : supported_on_variables I a) (hb : supported_on_variables I b) :
    supported_on_variables I (a ⊞₂ b) := fun g I' hg hd => by
  have e1 : g • a = a := ha g I' hg hd
  have e2 : g • b = b := hb g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e1 e2 ⊢
  rw [NormalizedMeasureAction.action_map_add, e1, e2]

theorem exists_common_list_support (h : Ext L) : ∀ l : List h.W.M.F, (∀ x ∈ l, ∃ I : Finset prime_measure_index, supported_on_variables I x) →
    ∃ J₀ : Finset prime_measure_index, ∀ x ∈ l, supported_on_variables J₀ x
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨Ia, ha⟩ := hl a (by simp)
    obtain ⟨J₀, hJ₀⟩ := exists_common_list_support h l fun x hx => hl x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono (by intro n hn; simp [hn])
    · exact (hJ₀ x hx).mono (by intro n hn; simp [hn])

theorem zero_admissible_1 (h : Ext L) : admissible_field_set (0 : h.W.M.F) := by
  show (0 : h.W.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0
  rw [← MetricCone.nnreal_zero_smul (0 : h.W.M.F), Mri_100.residue_weight_eq_succ]
  simp

theorem admissible_field_set_comparison {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {n : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset (h.eval_sum_elim_eq_algebra_map_mul p))
    {Y Y₀ U₂ U₀ W₂ w : h.W.M.F} {A : ℝ≥0} {θ ρ : ℝ}
    (hY : admissible_field_set Y) (h_mem_2286 : admissible_field_set Y₀) (hU₂ : admissible_field_set U₂) (hU₀ : admissible_field_set U₀) (hW₂ : admissible_field_set W₂)
    (hw : admissible_field_set w) (h_le_7812 : dist Y Y₀ ≤ θ) (hdU : dist U₂ U₀ ≤ θ) (h_loc_4118 : dist (A • W₂) (A • w) ≤ θ)
    (h_loc_21665 : isi_100 W₂ ≤ ρ) (h_le_1367 : isi_100 Y₀ ≤ ρ) (hθ : 0 ≤ θ) (hA : 1 ≤ (A : ℝ)) :
    |(h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • (U₂ ⊞₂ W₂))) -
        (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • U₂))| ≤
      |(h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y₀ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • (U₀ ⊞₂ w))) -
        (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y₀ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • U₀))| + 4 * A * θ * ρ := by
  have hρ : 0 ≤ ρ := (MetricCone.matrix_norm_nonneg _).trans h_le_1367
  have cs : ∀ a : h.W.M.F, admissible_field_set a → admissible_field_set (A • a) := fun a ha => by
    have e : a.mul_volume_ball_le_lintegral_of_circle_average = 0 := ha
    show (A • a).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.residue_weight_eq_succ, e, mul_zero]
  have valuation_det_le_of_span : ∀ a b : h.W.M.F, admissible_field_set a → admissible_field_set b → admissible_field_set (a ⊞₂ b) := fun a b ha hb => by
    have e : a.mul_volume_ball_le_lintegral_of_circle_average = 0 := ha
    have e' : b.mul_volume_ball_le_lintegral_of_circle_average = 0 := hb
    show (a ⊞₂ b).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.filtration_sum_projection, e, e', add_zero]
  have hm : ∀ z : h.W.M.F, admissible_field_set z → difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n z ∈ principal_part_locus (h.eval_sum_elim_eq_algebra_map_mul p) :=
    fun z hz => (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).maps_into_target n hn z hz
  have shifted_commutator_sandwich_eq_zero := cs _ (valuation_det_le_of_span _ _ hU₂ hW₂)
  have mul_106 := cs _ hU₂
  have k1' := cs _ (valuation_det_le_of_span _ _ hU₀ hw)
  have ad_inclusion_eq := cs _ hU₀
  have decode_assignment := abs_mixed_difference_le (hm _ shifted_commutator_sandwich_eq_zero) (hm _ mul_106) hY h_mem_2286
  have E2 := abs_mixed_difference_le (hm _ shifted_commutator_sandwich_eq_zero) (hm _ k1') h_mem_2286 (zero_admissible_1 h.toExt)
  have indexed_polynomial_row := abs_mixed_difference_le (hm _ mul_106) (hm _ ad_inclusion_eq) h_mem_2286 (zero_admissible_1 h.toExt)
  have rational_matrix_subspace_power_bounds := base_coefficient_zero (hm _ shifted_commutator_sandwich_eq_zero)
  have h_loc_14477 := base_coefficient_zero (hm _ k1')
  have polynomial_identity_property_1 := base_coefficient_zero (hm _ mul_106)
  have h_loc_8266 := base_coefficient_zero (hm _ ad_inclusion_eq)
  have hypersurface_presentation_fst_snd : dist (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • (U₂ ⊞₂ W₂))) (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • U₂)) ≤ A * ρ := by
    refine (dist_pairing_difference_le hn shifted_commutator_sandwich_eq_zero mul_106).trans ?_
    rw [MetricCone.dist_smul_smul, dist_comm, MetricCone.dist_add_right_1]
    exact mul_le_mul_of_nonneg_left h_loc_21665 (NNReal.coe_nonneg A)
  have h_loc_23538 : dist (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • (U₂ ⊞₂ W₂))) (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • (U₀ ⊞₂ w))) ≤
      A * θ + θ := by
    refine (dist_pairing_difference_le hn shifted_commutator_sandwich_eq_zero k1').trans ?_
    rw [MetricCone.smul_metric_cone_box, MetricCone.smul_metric_cone_box]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul]
    have := mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
    linarith
  have h_le_6989 : dist (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • U₂)) (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • U₀)) ≤ A * θ := by
    refine (dist_pairing_difference_le hn mul_106 ad_inclusion_eq).trans ?_
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
  have h_le_753 : dist Y₀ 0 ≤ ρ := h_le_1367
  have scaled_corrections_mem_valuation_subring := mul_le_mul h_le_7812 hypersurface_presentation_fst_snd dist_nonneg hθ
  have BinaryPolynomial_1 := mul_le_mul h_le_753 h_loc_23538 dist_nonneg hρ
  have finite_place_chordal_distance_properties := mul_le_mul h_le_753 h_le_6989 dist_nonneg hρ
  have has_maximal_galois_displacement : θ * ρ ≤ A * (θ * ρ) := le_mul_of_one_le_left (mul_nonneg hθ hρ) hA
  have L1 := le_abs_self ((h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y₀ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • (U₀ ⊞₂ w))) -
    (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y₀ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • U₀)))
  have L2 := neg_abs_le ((h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y₀ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • (U₀ ⊞₂ w))) -
    (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y₀ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n (A • U₀)))
  rw [abs_le] at decode_assignment E2 indexed_polynomial_row ⊢
  constructor <;>
    linarith [decode_assignment.1, decode_assignment.2, E2.1, E2.2, indexed_polynomial_row.1, indexed_polynomial_row.2, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, has_maximal_galois_displacement, rational_matrix_subspace_power_bounds, h_loc_14477, polynomial_identity_property_1, h_loc_8266, L1, L2]

end GaloisArithmetic_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ResidueDerivationData

theorem uniform_test_estimate (U : ResidueDerivationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z →
      projective_point_field_condition h.toExt ρ w → quadruple_pair_condition h.toExt {y, u} {z, w} →
        |U.s.differential_height_of_lattice_pairs.b y (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) - U.s.differential_height_of_lattice_pairs.b y (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • u))| ≤ A * γ := by
  intro y u h_loc_99 z w _ hw hap
  simp only [WeightReflectionOrbit, Set.mem_setOf_eq] at h_loc_99
  obtain ⟨hy0, hu0, i, g, hdy, hdu⟩ := h_loc_99
  obtain ⟨hw0, h_lt_517⟩ := hw
  obtain ⟨k, I, J, h_arg_1655, -, hA, hB⟩ := finsupp_dual_coordinate_relation h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_loc_646, hyI⟩ := hA y (Set.mem_insert _ _)
  obtain ⟨hku, h_mem_1432⟩ := hA u (Set.mem_insert_of_mem _ (Set.mem_singleton u))
  have h_le_8654 : supported_on_variables J (k • w) := hB w (Set.mem_insert_of_mem _ (Set.mem_singleton w))
  obtain ⟨J₀, hJ₀⟩ := GaloisArithmetic_2.exists_common_list_support h.toExt U.s.bounded_complexity_polynomial_locus fun x hx =>
    let ⟨I', _, hI'⟩ := U.s.nonproportional_of_distinct_unit_residues x hx; ⟨I', hI'⟩
  obtain ⟨σ, h_arg_11871, h_arg_10035, invariant_pair_approx, h_le_8549, -, h_le_3401⟩ := exists_permutation_fixing_field_range U.s J₀ hJ₀ h_arg_1655.symm
  obtain ⟨g₀, hg₀⟩ := (sum_index_at h.toExt).spec (I ∪ J ∪ U.I₀)
  have hK1 : I ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hK2 : J ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have h_loc_1336 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have exists_residue_unit_generator : (sum_index_at h.toExt).φ (k • y) = g₀ • k • y := hg₀ _ (hyI.mono hK1)
  have eventually_one_le_weighted_norm_sq : (sum_index_at h.toExt).φ (k • u) = g₀ • k • u := hg₀ _ (h_mem_1432.mono hK1)
  have bounded_weighted_family_estimate : (sum_index_at h.toExt).φ (k • w) = g₀ • k • w := hg₀ _ (h_le_8654.mono hK2)
  have c1 : (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 = g₀ • (U.galois_coordinate_eq i).1 := hg₀ _ ((U.support_condition i).1.mono h_loc_1336)
  have c2 : (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 = g₀ • (U.galois_coordinate_eq i).2 := hg₀ _ ((U.support_condition i).2.mono h_loc_1336)
  have h_loc_603 : (sum_index_at h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((sum_index_at h.toExt).φ (k • u) ⊞₂ (sum_index_at h.toExt).φ (k • w)) := by
    rw [hg₀ _ (GaloisArithmetic_2.supported_variables_smul h.toExt
      (GaloisArithmetic_2.supported_on_union h.toExt (h_mem_1432.mono hK1) (h_le_8654.mono hK2)) A), eventually_one_le_weighted_norm_sq, bounded_weighted_family_estimate,
      GaloisArithmetic_2.permutation_scaled_sum h.toExt]
  have h_loc_4036 : (sum_index_at h.toExt).φ (A • (k • u)) = A • (sum_index_at h.toExt).φ (k • u) := by
    rw [hg₀ _ (GaloisArithmetic_2.supported_variables_smul h.toExt (h_mem_1432.mono hK1) A), eventually_one_le_weighted_norm_sq, GaloisArithmetic_2.permutation_smul_comm_2 h.toExt]
  have valuation_cutoff_1 : σ • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 = (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1 := h_arg_10035 _ (U.support_condition i).1
  have fU : σ • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 = (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 := h_arg_10035 _ (U.support_condition i).2
  have eg : ∀ a b : h.W.M.F, dist (g⁻¹ • a) b = dist a (g • b) := fun a b => by
    rw [← GaloisArithmetic_2.subgroup_smul_dist_eq h.toExt g (g⁻¹ • a) b, smul_inv_smul]
  have lift_radius : dist (σ • (sum_index_at h.toExt).φ (k • y)) ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) ≤ U.θ := by
    rw [← valuation_cutoff_1, GaloisArithmetic_2.subgroup_smul_dist_eq h.toExt, exists_residue_unit_generator, c1, GaloisArithmetic_2.subgroup_smul_dist_eq h.toExt, h_loc_646]
    have t1 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.galois_coordinate_eq i).1
    have matrix_submodule_bound_combined : dist (g⁻¹ • y) (ℓ i).1 ≤ o := by rw [eg]; exact hdy
    linarith [(U.mab_100 i).1, dist_comm (U.galois_coordinate_eq i).1 (ℓ i).1]
  have matrix_relation_complexity_bound : dist (σ • (sum_index_at h.toExt).φ (k • u)) ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) ≤ U.θ := by
    rw [← fU, GaloisArithmetic_2.subgroup_smul_dist_eq h.toExt, eventually_one_le_weighted_norm_sq, c2, GaloisArithmetic_2.subgroup_smul_dist_eq h.toExt, hku]
    have t1 := dist_triangle (g⁻¹ • u) (ℓ i).2 (U.galois_coordinate_eq i).2
    have matrix_submodule_bound_combined : dist (g⁻¹ • u) (ℓ i).2 ≤ o := by rw [eg]; exact hdu
    linarith [(U.mab_100 i).2, dist_comm (U.galois_coordinate_eq i).2 (ℓ i).2]
  have measure_normalization_constant : admissible_field_set (σ • (sum_index_at h.toExt).φ (k • y)) := by
    show (σ • (sum_index_at h.toExt).φ (k • y)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [exists_residue_unit_generator, GaloisArithmetic_2.projection_coloring_action h.toExt, GaloisArithmetic_2.projection_coloring_action h.toExt, GaloisArithmetic_2.projection_coloring_action h.toExt]
    exact hy0
  have mU : admissible_field_set (σ • (sum_index_at h.toExt).φ (k • u)) := by
    show (σ • (sum_index_at h.toExt).φ (k • u)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [eventually_one_le_weighted_norm_sq, GaloisArithmetic_2.projection_coloring_action h.toExt, GaloisArithmetic_2.projection_coloring_action h.toExt, GaloisArithmetic_2.projection_coloring_action h.toExt]
    exact hu0
  have mem_sup_multiples_iff : admissible_field_set (σ • (sum_index_at h.toExt).φ (k • w)) := by
    show (σ • (sum_index_at h.toExt).φ (k • w)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [bounded_weighted_family_estimate, GaloisArithmetic_2.projection_coloring_action h.toExt, GaloisArithmetic_2.projection_coloring_action h.toExt, GaloisArithmetic_2.projection_coloring_action h.toExt]
    exact hw0
  have h_loc_21665 : isi_100 (σ • (sum_index_at h.toExt).φ (k • w)) = isi_100 w := by
    rw [bounded_weighted_family_estimate, GaloisArithmetic_2.prime_local_test_smul h.toExt, GaloisArithmetic_2.prime_local_test_smul h.toExt, GaloisArithmetic_2.prime_local_test_smul h.toExt]
  have h_le_1367 : isi_100 ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) ≤ ρ := by
    rw [c1, GaloisArithmetic_2.prime_local_test_smul h.toExt]; exact (U.norm_le i).1
  have hρ : 0 ≤ ρ := (MetricCone.matrix_norm_nonneg _).trans (U.norm_le i).1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.le_auxiliary_bound
  have h_ne_zero_861 : A ≠ 0 := fun h0 => by
    have := U.le_auxiliary_bound
    rw [h0] at this
    exact absurd this (by norm_num)
  have h_loc_19417 : (A : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hA1).ne'
  obtain ⟨h_loc_10063, -⟩ := U.presentation_polynomials
  have h_mem_2286 : admissible_field_set ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) := (h_loc_10063 _ (U.mem i).1).1
  have hU₀ : admissible_field_set ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) := by
    have e1 : (A • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2).mul_volume_ball_le_lintegral_of_circle_average = 0 := (h_loc_10063 _ (U.mem i).2.1).1
    rw [Mri_100.residue_weight_eq_succ] at e1
    exact (mul_eq_zero.1 e1).resolve_left h_loc_19417
  have h_loc_19809 : (A • σ • (sum_index_at h.toExt).φ (k • w)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    have e : (σ • (sum_index_at h.toExt).φ (k • w)).mul_volume_ball_le_lintegral_of_circle_average = 0 := mem_sup_multiples_iff
    rw [Mri_100.residue_weight_eq_succ, e, mul_zero]
  obtain ⟨h_loc_21597, bounded_integral_weighted_coeff, hzb, hzJ, h_lt_573⟩ :=
    exists_supported_approximation h.toExt h_loc_19809 (GaloisArithmetic_2.supported_variables_smul h.toExt (h_le_3401 _ h_le_8654) A) U.theta_pos_3
  have h_loc_7099 : A • (A⁻¹ • h_loc_21597) = h_loc_21597 := by rw [smul_smul, mul_inv_cancel₀ h_ne_zero_861, one_smul]
  have hwc : admissible_field_set (A⁻¹ • h_loc_21597) := by
    have e : h_loc_21597.mul_volume_ball_le_lintegral_of_circle_average = 0 := bounded_integral_weighted_coeff
    show (A⁻¹ • h_loc_21597).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.residue_weight_eq_succ, e, mul_zero]
  have h_loc_5708 : A • (A⁻¹ • h_loc_21597) ∈ local_field_ball h.toExt U.r' := by
    rw [h_loc_7099]
    simp only [local_field_ball, Set.mem_setOf_eq]
    refine ⟨bounded_integral_weighted_coeff, hzb, ?_, invariant_pair_approx, h_le_8549, hzJ⟩
    have t1 : isi_100 h_loc_21597 ≤ dist h_loc_21597 (A • σ • (sum_index_at h.toExt).φ (k • w)) +
        isi_100 (A • σ • (sum_index_at h.toExt).φ (k • w)) := dist_triangle h_loc_21597 (A • σ • (sum_index_at h.toExt).φ (k • w)) 0
    rw [MetricCone.gauss_valuation_smul, h_loc_21665, dist_comm] at t1
    have t2 := mul_le_mul_of_nonneg_left h_lt_517 (NNReal.coe_nonneg A)
    have matrix_submodule_bound_combined := U.generated_subring_le
    have integral_base_of_positive_level : U.θ ≤ A * U.θ := le_mul_of_one_le_left U.theta_pos_3.le hA1
    linarith
  have hst := MetricApproximationData.UniformTestBounds.uniform_test_estimate (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)) U.s.combined_coordinates_mem_range U.der_100 U.presentation_polynomials U.adm
    (U.mem i).2.2.1 hU₀ hwc h_loc_5708 U.parameter_nonneg_4
  have hg : ∀ (Y : h.W.M.F) (m m' : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X),
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate Y m - (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate Y m' =
        (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y m - (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y m' := fun Y m m' => by
    show (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y m - (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y U.s.field_range_le_of_ratios_generate -
      ((h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y m' - (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y U.s.field_range_le_of_ratios_generate) = _
    ring
  have hst' : |(h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1)
        (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate (A • ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 ⊞₂ A⁻¹ • h_loc_21597))) -
      (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1)
        (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate (A • (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2))| ≤ U.r * √(2 * (U.e + U.κ)) + U.ε := by
    rw [← hg]; exact hst
  have h_loc_4118 : dist (A • σ • (sum_index_at h.toExt).φ (k • w)) (A • (A⁻¹ • h_loc_21597)) ≤ U.θ := by rw [h_loc_7099]; exact h_lt_573
  have h_le_6159 : isi_100 (σ • (sum_index_at h.toExt).φ (k • w)) ≤ ρ := by rw [h_loc_21665]; exact h_lt_517
  have h_loc_19040 := GaloisArithmetic_2.admissible_field_set_comparison U.s.combined_coordinates_mem_range measure_normalization_constant h_mem_2286 mU hU₀ mem_sup_multiples_iff hwc lift_radius matrix_relation_complexity_bound h_loc_4118 h_le_6159 h_le_1367 U.theta_pos_3.le hA1
  have h_mem_2089 : ∀ Z : h.W.M.F, (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate Z) = difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate (σ • Z) := by
    intro Z
    rw [self_pairings_equivariant (h.eval_sum_elim_eq_algebra_map_mul p) (h.exists_universal_polynomial_system p) (⟨h.W.act, h.W.ratio_multiplier_eq⟩ : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) h.W.M)
      (by intro g' κ _ S; exact h.average_equivariant p g' S) σ U.s.field_range_le_of_ratios_generate Z, h_arg_11871]
    rfl
  have hb : ∀ (Y : h.W.M.F) (m : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X),
      (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b Y m = (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b (σ • Y) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ m) :=
    fun Y m => (NormalizedMeasureAction_1.pairing_action_invariant h p σ Y m).symm
  have e1 : (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b ((sum_index_at h.toExt).φ (k • y))
      (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate (A • ((sum_index_at h.toExt).φ (k • u) ⊞₂ (sum_index_at h.toExt).φ (k • w)))) =
      (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b (σ • (sum_index_at h.toExt).φ (k • y)) (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate
        (A • (σ • (sum_index_at h.toExt).φ (k • u) ⊞₂ σ • (sum_index_at h.toExt).φ (k • w)))) := by
    rw [hb, h_mem_2089, GaloisArithmetic_2.permutation_scaled_sum h.toExt]
  have e2 : (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b ((sum_index_at h.toExt).φ (k • y))
      (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate (A • (sum_index_at h.toExt).φ (k • u))) =
      (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension.b (σ • (sum_index_at h.toExt).φ (k • y)) (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) U.s.field_range_le_of_ratios_generate
        (A • σ • (sum_index_at h.toExt).φ (k • u))) := by
    rw [hb, h_mem_2089, GaloisArithmetic_2.permutation_smul_comm_2 h.toExt]
  have h_loc_16293 : ∀ x : h.W.M.F, U.s.differential_height_of_lattice_pairs.b y (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent x) = U.s.differential_height_of_lattice_pairs.b (k • y) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (k • x)) :=
    fun x => by rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.equivariant_permutation U.s.differential_height_of_lattice_pairs k x, ExtendedRiemannHypothesis_1.EquivariantResidueModel.pairing_action_invariant U.s.differential_height_of_lattice_pairs k y]
  have hvol : ∀ x : h.W.M.F, U.s.differential_height_of_lattice_pairs.compact_chart_density_gluing (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent x) = 0 := fun x => by
    show U.s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.compact_chart_density_gluing (U.s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.filtration_point x.exists_maximal_ideal_of_valuation) = 0
    rw [Ari_102.Place_1.filtration_point_value]
    exact Mri_100.filtration_invariant_eq_zero (ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt) x
  rw [h_loc_16293, h_loc_16293, GaloisArithmetic_2.permutation_scaled_sum h.toExt, GaloisArithmetic_2.permutation_smul_comm_2 h.toExt,
    U.s.comap_height_valuation_bound_1 (k • y) (hvol _), U.s.comap_height_valuation_bound_1 (k • y) (hvol _), U.s.extension_point_image, U.s.extension_point_image, h_loc_603, h_loc_4036,
    hg, e1, e2]
  have key : 0 ≤ (A : ℝ) * U.θ * (6 * ρ + 5 * U.θ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg A) U.theta_pos_3.le) (by linarith [U.theta_pos_3])
  linarith [h_loc_19040, hst', hγ, key]

end ResidueDerivationData

end ExtendedRiemannHypothesis_1.Sub_100
