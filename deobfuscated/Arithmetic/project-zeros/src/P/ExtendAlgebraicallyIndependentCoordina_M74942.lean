module

public import P.ResidueDerivationData_M44821
public import P.PairingActionInvariant_M21962
public import P.PrimeWeightBoundOfUniformEstimate_M53282

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.MetricWeights

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100 ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem supported_smul_and_projection_eq_zero {h : Ext L} {I : Finset prime_measure_index} {x : h.W.M.F} (c : ℝ≥0) (hx : supported_on_variables I x) :
    supported_on_variables I (c • x) := by
  intro g I' hg hd
  have e : h.W.aeval_preserves_congruence g x = x := hx g I' hg hd
  show h.W.aeval_preserves_congruence g (c • x) = c • x
  rw [h.W.permutation_smul, e]

theorem supported_on_union {h : Ext L} {I : Finset prime_measure_index} {x x' : h.W.M.F} (hx : supported_on_variables I x)
    (hx' : supported_on_variables I x') : supported_on_variables I (x ⊞₂ x') := by
  intro g I' hg hd
  have e : h.W.aeval_preserves_congruence g x = x := hx g I' hg hd
  have e' : h.W.aeval_preserves_congruence g x' = x' := hx' g I' hg hd
  show h.W.aeval_preserves_congruence g (x ⊞₂ x') = x ⊞₂ x'
  rw [h.W.action_map_add, e, e']

theorem dist_permutation_smul {h : Ext L} (g : configuration_permutation_subgroup prime_measure_index) (x x' : h.W.M.F) : dist (g • x) (g • x') = dist x x' :=
  (h.W.isometry_configuration_permutation g).dist_eq x x'

theorem integrality_invariant_under_action {h : Ext L} (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : isi_100 (g • x) = isi_100 x := by
  show dist (h.W.aeval_preserves_congruence g x) 0 = dist x 0
  calc dist (h.W.aeval_preserves_congruence g x) 0 = dist (h.W.aeval_preserves_congruence g x) (h.W.aeval_preserves_congruence g 0) := by rw [h.W.eventually_bounded_scaled_displacement]
    _ = dist x 0 := (h.W.isometry_configuration_permutation g).dist_eq x 0

theorem projection_coloring_smul {h : Ext L} (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : (g • x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := h.W.projection_coloring_invariant g x

theorem permutation_smul_scaled_sum {h : Ext L} (g : configuration_permutation_subgroup prime_measure_index) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  show h.W.aeval_preserves_congruence g (c • (a ⊞₂ b)) = c • (h.W.aeval_preserves_congruence g a ⊞₂ h.W.aeval_preserves_congruence g b)
  rw [h.W.permutation_smul, h.W.action_map_add]

theorem permutation_commutes_smul {h : Ext L} (g : configuration_permutation_subgroup prime_measure_index) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) :=
  h.W.permutation_smul g c a

theorem exists_common_list_support {h : Ext L} (l : List h.W.M.F) (H : ∀ x ∈ l, ∃ I : Finset prime_measure_index, supported_on_variables I x) :
    ∃ J₀ : Finset prime_measure_index, ∀ x ∈ l, supported_on_variables J₀ x := by
  induction l with
  | nil => exact ⟨∅, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Ia, ha⟩ := H a (by simp)
    obtain ⟨J₀, blo_104⟩ := ih fun x hx => H x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono Finset.subset_union_left
    · exact (blo_104 x hx).mono Finset.subset_union_right

theorem galois_action_pairing {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} (s : RationalShadowApproximation h p) (σ : configuration_permutation_subgroup prime_measure_index)
    (hσ : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ s.field_range_le_of_ratios_generate = s.field_range_le_of_ratios_generate) (Y X : h.W.M.F) :
    (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction s.field_range_le_of_ratios_generate (σ • Y) ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R s.field_range_le_of_ratios_generate (σ • X)) =
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction s.field_range_le_of_ratios_generate Y ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R s.field_range_le_of_ratios_generate X) := by
  have h_mem_2089 : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem σ (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) s.field_range_le_of_ratios_generate X) = difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) s.field_range_le_of_ratios_generate (h.W.aeval_preserves_congruence σ X) := by
    rw [self_pairings_equivariant (h.eval_sum_elim_eq_algebra_map_mul p) (h.exists_universal_polynomial_system p) (⟨h.W.act, h.W.ratio_multiplier_eq⟩ : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) h.W.M)
      (h.average_equivariant p) σ s.field_range_le_of_ratios_generate X, hσ] <;> rfl
  have e1 := NormalizedMeasureAction_1.pairing_action_invariant h p σ Y (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) s.field_range_le_of_ratios_generate X)
  have e2 := NormalizedMeasureAction_1.pairing_action_invariant h p σ Y s.field_range_le_of_ratios_generate
  rw [h_mem_2089] at e1
  rw [hσ] at e2
  show (h.exists_alg_closed_valuation_extension p).b (h.W.aeval_preserves_congruence σ Y) (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) s.field_range_le_of_ratios_generate (h.W.aeval_preserves_congruence σ X)) - (h.exists_alg_closed_valuation_extension p).b (h.W.aeval_preserves_congruence σ Y) s.field_range_le_of_ratios_generate =
    (h.exists_alg_closed_valuation_extension p).b Y (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) s.field_range_le_of_ratios_generate X) - (h.exists_alg_closed_valuation_extension p).b Y s.field_range_le_of_ratios_generate
  rw [e1, e2]

theorem extend_algebraically_independent_coordinates {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type} {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0}
    {ρ o : ℝ} (U : ResidueDerivationData h p ℓ A ρ o) {y u : h.W.M.F} (h_loc_99 : (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o)
    {z w : h.W.M.F} (hz : projective_point_field_condition h.toExt ρ z) (hw : projective_point_field_condition h.toExt ρ w)
    (hap : quadruple_pair_condition h.toExt {u} {z, w}) :
    ∃ (i : ι) (u₁ z₁ w₁ : h.W.M.F) (J : Finset prime_measure_index), uniform_number_field_property_2 J ∧ supported_on_variables J z₁ ∧ supported_on_variables J w₁ ∧
      admissible_field_set u₁ ∧ admissible_field_set z₁ ∧ admissible_field_set w₁ ∧ isi_100 z₁ ≤ ρ ∧ isi_100 w₁ ≤ ρ ∧
      dist u₁ ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) ≤ U.θ ∧ isi_100 ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2) ≤ ρ ∧
      U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) - U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • w)) =
        (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate z₁ ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate (A • (u₁ ⊞₂ w₁))) -
          (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate z₁ ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate (A • w₁)) := by
  obtain ⟨-, hu0, i, g, -, hdu⟩ := h_loc_99
  have h_loc_19033 : u.mul_volume_ball_le_lintegral_of_circle_average = 0 := hu0
  have h_loc_10788 : dist u (g • (ℓ i).2) ≤ o := hdu
  obtain ⟨k, I, J, h_loc_16021, -, h_loc_24641, h_loc_22556⟩ := finsupp_dual_coordinate_relation h.toExt hap g⁻¹ U.I₀
  have hku := h_loc_24641 u (Set.mem_singleton u)
  have h_loc_22265 : supported_on_variables J (k • z) := h_loc_22556 z (by simp)
  have h_le_3285 : supported_on_variables J (k • w) := h_loc_22556 w (by simp)
  obtain ⟨g1, hg1⟩ := (sum_index_at h.toExt).spec (I ∪ J ∪ U.I₀)
  have h_loc_6023 : I ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have h_loc_13420 : J ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have s0 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right
  have h_mem_525 : (sum_index_at h.toExt).φ (k • u) = g1 • (k • u) := hg1 _ (hku.2.mono h_loc_6023)
  have h_loc_21117 : (sum_index_at h.toExt).φ (k • z) = g1 • (k • z) := hg1 _ (h_loc_22265.mono h_loc_13420)
  have hφw : (sum_index_at h.toExt).φ (k • w) = g1 • (k • w) := hg1 _ (h_le_3285.mono h_loc_13420)
  have h_loc_23145 : (sum_index_at h.toExt).φ (U.galois_coordinate_eq i).2 = g1 • (U.galois_coordinate_eq i).2 := hg1 _ ((U.support_condition i).2.mono s0)
  have hφ1 : (sum_index_at h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((sum_index_at h.toExt).φ (k • u) ⊞₂ (sum_index_at h.toExt).φ (k • w)) := by
    rw [hg1 _ (supported_smul_and_projection_eq_zero A (supported_on_union (hku.2.mono h_loc_6023) (h_le_3285.mono h_loc_13420))), h_mem_525, hφw, permutation_smul_scaled_sum]
  have hφ2 : (sum_index_at h.toExt).φ (A • (k • w)) = A • (sum_index_at h.toExt).φ (k • w) := by
    rw [hg1 _ (supported_smul_and_projection_eq_zero A (h_le_3285.mono h_loc_13420)), hφw, permutation_commutes_smul]
  obtain ⟨J₀, hJ₀⟩ := exists_common_list_support U.s.bounded_complexity_polynomial_locus fun x hx => (U.s.nonproportional_of_distinct_unit_residues x hx).imp fun _ hI => hI.2
  obtain ⟨σ, h_loc_7872, h_arg_10035, invariant_pair_approx, h_le_8549, -, h_le_3401⟩ := exists_permutation_fixing_field_range U.s J₀ hJ₀ h_loc_16021.symm
  have hσ := galois_action_pairing U.s σ h_loc_7872
  have hk : ∀ x, U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent x) = U.s.differential_height_of_lattice_pairs.b (k • z) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (k • x)) := by
    intro x
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.equivariant_permutation, ExtendedRiemannHypothesis_1.EquivariantResidueModel.pairing_action_invariant]
  have hB : ∀ x, U.s.differential_height_of_lattice_pairs.b (k • z) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent x) =
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (k • z))
        ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ x)) := by
    intro x
    rw [RationalShadowApproximation.comap_height_valuation_bound_1 U.s (k • z) (m := U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent x) (U.s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.filtration_projection_properties x x).2.1,
      RationalShadowApproximation.extension_point_image] <;> rfl
  refine ⟨i, σ • (sum_index_at h.toExt).φ (k • u), σ • (sum_index_at h.toExt).φ (k • z),
    σ • (sum_index_at h.toExt).φ (k • w), invariant_pair_approx, h_le_8549, h_le_3401 _ h_loc_22265, h_le_3401 _ h_le_3285, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ • (sum_index_at h.toExt).φ (k • u)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [h_mem_525, projection_coloring_smul, projection_coloring_smul, projection_coloring_smul]
    exact h_loc_19033
  · show (σ • (sum_index_at h.toExt).φ (k • z)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [h_loc_21117, projection_coloring_smul, projection_coloring_smul, projection_coloring_smul]
    exact hz.1
  · show (σ • (sum_index_at h.toExt).φ (k • w)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [hφw, projection_coloring_smul, projection_coloring_smul, projection_coloring_smul]
    exact hw.1
  · rw [h_loc_21117, integrality_invariant_under_action, integrality_invariant_under_action, integrality_invariant_under_action]
    exact hz.2
  · rw [hφw, integrality_invariant_under_action, integrality_invariant_under_action, integrality_invariant_under_action]
    exact hw.2
  · rw [← h_arg_10035 _ (U.support_condition i).2, dist_permutation_smul, h_mem_525, h_loc_23145, dist_permutation_smul, hku.1]
    have e : dist (g⁻¹ • u) (U.galois_coordinate_eq i).2 = dist u (g • (U.galois_coordinate_eq i).2) := by
      rw [← dist_permutation_smul g, smul_inv_smul]
    rw [e]
    have t := dist_triangle u (g • (ℓ i).2) (g • (U.galois_coordinate_eq i).2)
    rw [dist_permutation_smul] at t
    have power_growth_estimate_of_le_pow := (U.mab_100 i).2
    rw [dist_comm] at power_growth_estimate_of_le_pow
    linarith
  · rw [h_loc_23145, integrality_invariant_under_action]
    exact (U.norm_le i).2
  · calc U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (u ⊞₂ w))) - U.s.differential_height_of_lattice_pairs.b z (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • w))
        = U.s.differential_height_of_lattice_pairs.b (k • z) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (k • u ⊞₂ k • w))) -
            U.s.differential_height_of_lattice_pairs.b (k • z) (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (A • (k • w))) := by
          rw [hk (A • (u ⊞₂ w)), hk (A • w), permutation_smul_scaled_sum k A u w, permutation_commutes_smul k A w]
      _ = (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (k • z))
            ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (A • (k • u ⊞₂ k • w)))) -
          (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (k • z))
            ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (A • (k • w)))) := by
          rw [hB, hB]
      _ = (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (k • z))
            ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate
              (A • ((sum_index_at h.toExt).φ (k • u) ⊞₂ (sum_index_at h.toExt).φ (k • w)))) -
          (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction U.s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ (k • z))
            ((PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate (A • (sum_index_at h.toExt).φ (k • w))) := by
          rw [hφ1, hφ2]
      _ = _ := by
          rw [← permutation_smul_scaled_sum σ A, ← permutation_commutes_smul σ A, hσ, hσ]

end ExtendedRiemannHypothesis_1.Sub_100.MetricWeights
