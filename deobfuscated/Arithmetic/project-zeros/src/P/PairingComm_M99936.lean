module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationOfEncodingBounds_M69489
public import P.BoundedParameterEstimate_M02706
public import P.ResidueAlgebraMapMul_M37888
public import P.ExistsUniformDifferentialPointBound_M77904
public import P.FinsuppDualCoordinateRelation_M44097
public import P.CoordinateFamilyEstimate_M45391
public import P.AffineModulusUniformEstimate_M01355
public import P.ExistsWittRelationConstant_M39126
public import P.ResidueCoordinateFamilyBound_M63577
public import P.BoundedParameterSetFinsetSumCharacter_M33346
public import P.NumField_Measure_M26684

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure

private theorem pairing_comm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by
  simp only [matrix_family_bilinear_form, dist_comm]
  ring

private theorem disagreement_symm {α : Type*} (A B : characteristic_locus → α) :
    thi_100 (fun ω => A ω ≠ B ω) = thi_100 (fun ω => B ω ≠ A ω) := by
  congr 1
  funext ω
  exact propext ne_comm

private theorem disagreement_triangle {α : Type*} (A B C : characteristic_locus → α) :
    thi_100 (fun ω => A ω ≠ C ω) ≤ thi_100 (fun ω => A ω ≠ B ω) + thi_100 (fun ω => B ω ≠ C ω) := by
  unfold thi_100
  calc IntegralFieldRealization.real {ω | A ω ≠ C ω} ≤ IntegralFieldRealization.real ({ω | A ω ≠ B ω} ∪ {ω | B ω ≠ C ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra h'
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h'
        exact hω (h'.1.trans h'.2)
    _ ≤ _ := measureReal_union_le _ _

private theorem prime_coordinate_disagreement_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' : ι → ℕ} (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)) (i : ι) :
    thi_100 (fun ω => E.matrix_prime_power_coordinates G r X i ω ≠ E.matrix_prime_power_coordinates G r X' i ω) ≤
      ∑ l, thi_100 (fun ω => E.exists_residue_specialization r (X l) ω ≠ E.exists_residue_specialization r (X' l) ω) := by
  unfold thi_100
  calc IntegralFieldRealization.real {ω | E.matrix_prime_power_coordinates G r X i ω ≠ E.matrix_prime_power_coordinates G r X' i ω} ≤
        IntegralFieldRealization.real (⋃ l ∈ (Finset.univ : Finset ι), {ω | E.exists_residue_specialization r (X l) ω ≠ E.exists_residue_specialization r (X' l) ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_prop, true_and]
        by_contra h'
        push_neg at h'
        apply hω
        simp only [BlowupSequenceOpenCover.matrix_prime_power_coordinates]
        exact Finset.sum_congr rfl fun l _ => by rw [h' l]
    _ ≤ _ := measureReal_biUnion_finset_le _ _


theorem exists_mixed_matrix_threshold : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → galois_weight_type L) (s : galois_weight_type L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)) (W' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.EncodingSizeBounds m s (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q' i)) →
      (∀ i, E.EncodingSizeBounds m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (a i)) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q' i)) → (∀ i, E.RelativeDifferentialPointData m r (q'' i)) →
      E.coordinate_extension_condition X → E.coordinate_extension_condition W → E.coordinate_extension_condition W' →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W' i) ω ≠ E.matrix_prime_power_coordinates G r X i ω) ≤ E.sc.τ / 16) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q'' W')) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := NumberFieldMeasure_15.exists_uniform_differential_point_bound (L := L)
  obtain ⟨cF, hF⟩ := NumberFieldMeasure_15.encoding_size_of_differential_data (L := L)
  obtain ⟨h_arg_9060, h_le_5518⟩ := NumberFieldMeasure_15.finsupp_dual_coordinate_relation (L := L) κ
  obtain ⟨pow_mul_unit_identity, isa_101, hA⟩ := NumberFieldMeasure_15.affine_modulus_uniform_estimate (L := L) κ (k + 4)
  obtain ⟨h_arg_123, h_loc_24376⟩ := NumberFieldMeasure_15.exists_witt_relation_constant (L := L) κ (k + 4 + κ + 1)
  obtain ⟨submodule_size_bound, hK⟩ := NumberFieldMeasure_15.residue_coordinate_family_bound (L := L) κ (k + 4)
  obtain ⟨h_arg_8212, hSt⟩ := NumberFieldMeasure_15.coordinate_moduli_estimate (L := L) κ (k + 4)
  obtain ⟨trace_ad_mul_ad_eq_dot_product, eq_zero_of_forall_lie_eq_zero, hT⟩ := NumberFieldMeasure_15.transfer (L := L) κ (k + 4)
  obtain ⟨shifted_commutator_sandwich_eq_zero, c1, hR1⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + 4 + κ + 1)
  obtain ⟨mul_106, c2, h_le_389⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + 5 + κ + 1)
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, curve_point_vanishing_of_fiber_hypotheses, h_loc_21996⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cN, hN⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨pow_mul_unit_identity + trace_ad_mul_ad_eq_dot_product + shifted_commutator_sandwich_eq_zero + mul_106 + ad_mul_vec_eq_inclusion_mul_ad_mul_projection, cS + cF + h_arg_9060 + isa_101 + h_arg_123 + submodule_size_bound + h_arg_8212 + eq_zero_of_forall_lie_eq_zero + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + cN, ?_⟩
  intro E hE ι _ _ m r a c s G q q' q'' _ _ _ X W W' hcard hr h_arg_5322 h_le_3674 hFa hFs hFc h_arg_435 hle h_loc_13567 hRs h_le_7125
    h_loc_16225 h_arg_13565 h_arg_7004 hX hW hW' h_loc_22594 h_arg_3276
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have hτ : 0 < E.sc.τ := E.sc.tau_pos
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : E.residue_family_element a q X = E.residue_family_element (fun _ => s) q X := by
      unfold BlowupSequenceOpenCover.residue_family_element
      congr 1
      funext i
      exact isEmptyElim i
    have e2 : E.residue_family_element c q' W = E.residue_family_element c q'' W' := by
      unfold BlowupSequenceOpenCover.residue_family_element
      congr 1
      funext i
      exact isEmptyElim i
    rw [e1, e2]
    have : (0 : ℝ) < (E.Z ^ k)⁻¹ := by positivity
    linarith
  have h_mem_1776 : E.AffineRelationSystem cS := hE.mono (by omega)
  have hEF : E.AffineRelationSystem cF := hE.mono (by omega)
  have h_loc_5889 : E.AffineRelationSystem h_arg_9060 := hE.mono (by omega)
  have h_loc_3274 : E.AffineRelationSystem isa_101 := hE.mono (by omega)
  have h_loc_10417 : E.AffineRelationSystem h_arg_123 := hE.mono (by omega)
  have h_loc_3842 : E.AffineRelationSystem submodule_size_bound := hE.mono (by omega)
  have h_loc_17393 : E.AffineRelationSystem h_arg_8212 := hE.mono (by omega)
  have h_le_4120 : E.AffineRelationSystem eq_zero_of_forall_lie_eq_zero := hE.mono (by omega)
  have number_field_polynomial_4 : E.AffineRelationSystem c1 := hE.mono (by omega)
  have double_block_equiv_1 : E.AffineRelationSystem c2 := hE.mono (by omega)
  have specialize_rename_eq_aeval : E.AffineRelationSystem curve_point_vanishing_of_fiber_hypotheses := hE.mono (by omega)
  have h_loc_13491 : E.AffineRelationSystem cN := hE.mono (by omega)
  have pow_100 : ∀ {b : galois_weight_type L} (j : ℕ), j ≤ pow_mul_unit_identity + trace_ad_mul_ad_eq_dot_product + shifted_commutator_sandwich_eq_zero + mul_106 + ad_mul_vec_eq_inclusion_mul_ad_mul_projection →
      E.galois_weight_bound_1 m r (E.Z ^ (pow_mul_unit_identity + trace_ad_mul_ad_eq_dot_product + shifted_commutator_sandwich_eq_zero + mul_106 + ad_mul_vec_eq_inclusion_mul_ad_mul_projection))⁻¹ b → E.galois_weight_bound_1 m r (E.Z ^ j)⁻¹ b := fun j hj h =>
    galois_weight_bound_1.mono le_rfl le_rfl (inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio hj)) h
  have ten_101 : ∀ j : ℕ, E.Z ^ (κ + 1) * (E.Z ^ (j + κ + 1))⁻¹ = (E.Z ^ j)⁻¹ := by
    intro j
    rw [show j + κ + 1 = (κ + 1) + j by ring, pow_add E.Z (κ + 1) j, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff.ne'), one_mul]
  have h_loc_17113 : (m : ℝ) ≤ E.Z := (hFa i₀).2.2.1
  obtain ⟨hS2, root_relations, hST, has_deriv_at_linear_mul_difference, hlo_173, -, h32, h_loc_20011, h_le_4976, h_le_6874, h_loc_14692⟩ := hS E h_mem_1776 m r h_loc_17113 hr
  obtain ⟨weighted_pair_height, D, H, h_loc_10002, h_arg_1928, hD, h_arg_5263, h_loc_20087, h_loc_8749, h_loc_10636⟩ :=
    h_le_5518 E h_loc_5889 r q q' X W hcard hr (fun i => (h_loc_16225 i).2.1) hX hW
  have h_loc_10899 : ∀ i, E.EncodingSizeBounds m (a i) (NumberFieldMeasure_15.witt_root_index E 2) := fun i => hF E hEF m r (q i) _ (a i) (hFa i) hS2 h_le_4976
  have h_loc_10083 : ∀ i, E.EncodingSizeBounds m s (NumberFieldMeasure_15.witt_root_index E 3) := fun i => hF E hEF m r (q i) _ s (hFs i) root_relations h_le_6874
  have h_loc_23283 : ∀ i, E.EncodingSizeBounds m (c i) E.top := fun i => hF E hEF m r (q' i) _ (c i) (hFc i) hST le_rfl
  obtain ⟨h_loc_6201, h_mem_119, -, -⟩ := NumberFieldMeasure_15.coordinate_field_extension_bound E G r weighted_pair_height D H h_loc_14692 (fun _ => hlo_173) h_le_3674 h_loc_8749
  have h_loc_21665 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S)]
    exact hN E h_loc_13491 m c q' W hcard hFc (NumberFieldMeasure_21.siegel_uniformization_apply hW)
  have h_le_6745 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S)]
    exact hN E h_loc_13491 m (fun _ => s) q X hcard hFs (NumberFieldMeasure_21.siegel_uniformization_apply hX)
  have hnα : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂
      E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) ≤ 2 * E.Z ^ (κ + 1) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value (S := E.S)]
    refine (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.cone_sum_le_add (h := E.w.toMaskedCoefficientBounds) _ _).trans ?_
    have h1 := hN E h_loc_13491 m a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) hcard h_loc_10899 h_loc_6201
    have h2 := hN E h_loc_13491 m (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D hcard h_loc_10083 (NumberFieldMeasure_21.siegel_uniformization_apply hD)
    linarith
  have h_loc_10506 : ∀ i, thi_100 (fun ω => E.exists_residue_specialization r (X i) ω ≠ E.exists_residue_specialization r (weighted_pair_height i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := fun i => by
    rw [disagreement_symm]
    exact h_arg_1928 i
  have h_le_1571 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ map_zeta_ratio
  have hsum : ∀ i, thi_100 (fun ω => E.matrix_prime_power_coordinates G r X i ω ≠ E.matrix_prime_power_coordinates G r weighted_pair_height i ω) ≤ E.sc.τ / 32 := fun i => by
    refine (prime_coordinate_disagreement_bound E G r X weighted_pair_height i).trans ?_
    calc ∑ l, thi_100 (fun ω => E.exists_residue_specialization r (X l) ω ≠ E.exists_residue_specialization r (weighted_pair_height l) ω) ≤ ∑ _l : ι, E.sc.τ / (32 * E.Z ^ κ) :=
          Finset.sum_le_sum fun l _ => h_loc_10506 l
      _ = (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ E.Z ^ κ * (E.sc.τ / (32 * E.Z ^ κ)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le (by positivity))
      _ = E.sc.τ / 32 := by field_simp
  have h_le_3764 : E.sc.τ / (32 * E.Z ^ κ) ≤ E.sc.τ / 8 :=
    div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have d0 := hR1 E number_field_polynomial_4 m r a q (fun _ => NumberFieldMeasure_15.witt_root_index E 2) X weighted_pair_height hcard hFa h_loc_10899 (fun i => pow_100 shifted_commutator_sandwich_eq_zero (by omega) (h_loc_13567 i))
    h_loc_16225 (fun _ => hS2) hX h_loc_10002 (fun i => (h_loc_10506 i).trans h_le_3764)
  have field_absolute_value : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) weighted_pair_height)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) weighted_pair_height))
    rw [pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)), pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W))] at h
    have hb : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) * dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) weighted_pair_height)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← ten_101 (k + 4)]
      exact mul_le_mul h_loc_21665 d0 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have sublattice_degree_inequalities := hA E h_loc_3274 m r a c s (fun _ => NumberFieldMeasure_15.witt_root_index E 2) q' (fun _ => NumberFieldMeasure_15.witt_root_index E 3) weighted_pair_height W D hcard hr h_loc_10899
    hFc h_loc_10083 (pow_100 pow_mul_unit_identity (by omega) hRs) (fun i => pow_100 pow_mul_unit_identity (by omega) (h_le_7125 i)) (fun _ => root_relations) h_arg_13565 h_loc_10002 hW hD h_arg_5263 h_loc_10636
  have d2 := h_loc_24376 E h_loc_10417 m a s (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) weighted_pair_height D hcard h_loc_10899 h_loc_10083 hle
    (fun _ => h32) h_arg_5263
  have two_mul_I_ne_zero : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) weighted_pair_height ⊞₂
        E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂
        E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) weighted_pair_height ⊞₂ E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂
        E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D))
    rw [pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)), pairing_comm (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W))] at h
    have hb : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) * dist
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) weighted_pair_height ⊞₂ E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂
          E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← ten_101 (k + 4), dist_comm]
      exact mul_le_mul h_loc_21665 d2 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h_loc_676 : ∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.exists_residue_specialization r ((NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H) (fun l => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height l) (D l))) i) ω) ≤ E.sc.τ / 8 := fun i => by
    rw [NumberFieldMeasure_15.coordinate_family_estimate_1 E G r weighted_pair_height D H h_loc_14692 (fun _ => has_deriv_at_linear_mul_difference) (fun _ => hlo_173) i]
    have h := disagreement_triangle (E.exists_residue_specialization r (W i)) (E.matrix_prime_power_coordinates G r X i) (E.matrix_prime_power_coordinates G r weighted_pair_height i)
    linarith [h_loc_22594 i, hsum i]
  have d3 := h_le_389 E double_block_equiv_1 m r c q' (fun _ => E.top) W (NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H) (fun l => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height l) (D l))) hcard hFc h_loc_23283 (fun i => pow_100 mul_106 (by omega) (h_le_7125 i))
    h_arg_13565 (fun _ => hST) hW h_mem_119 h_loc_676
  have modular_matrix_family : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H) (fun l => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height l) (D l))))) + (E.Z ^ (k + 4))⁻¹ := by
    have h := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H) (fun l => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height l) (D l)))))
    have hb : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun i => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) D)) * dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (NumberFieldMeasure_15.lift_coordinate_family E G (NumberFieldMeasure_15.witt_matrix_coordinates E G r D H) (fun l => NumberFieldMeasure_15.combine_coordinate_families (weighted_pair_height l) (D l))))) ≤ (E.Z ^ (k + 4))⁻¹ := by
      have h5 : E.Z ^ (κ + 1) * (E.Z ^ (k + 5 + κ + 1))⁻¹ = (E.Z ^ (k + 5))⁻¹ := ten_101 (k + 5)
      have h_loc_16838 : 2 * (E.Z ^ (k + 5))⁻¹ ≤ (E.Z ^ (k + 4))⁻¹ := by
        rw [pow_succ, mul_inv]
        have : 0 < (E.Z ^ (k + 4))⁻¹ := by positivity
        have : 2 * E.Z⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one h_diff]
          linarith [E.number_field_measure_eq]
        nlinarith
      calc _ ≤ (2 * E.Z ^ (κ + 1)) * (E.Z ^ (k + 5 + κ + 1))⁻¹ :=
            mul_le_mul hnα d3 dist_nonneg (by positivity)
        _ = 2 * (E.Z ^ (k + 5))⁻¹ := by rw [mul_assoc, h5]
        _ ≤ _ := h_loc_16838
    linarith [(abs_le.mp h).2]
  have h_loc_7389 := hK E h_loc_3842 m r a c s G (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) weighted_pair_height D H hcard hr h_arg_5322
    h_le_3674 h_loc_10899 h_loc_10083 h_loc_23283 (fun _ => has_deriv_at_linear_mul_difference) (fun _ => hlo_173) (fun _ => h32) (fun _ => h_loc_20011) h_loc_8749
  have h_loc_1151 := hSt E h_loc_17393 m r a c s G (fun _ => NumberFieldMeasure_15.witt_root_index E 2) (fun _ => NumberFieldMeasure_15.witt_root_index E 3) weighted_pair_height D H hcard hr h_arg_5322
    h_le_3674 h_loc_10899 h_loc_10083 h_loc_23283 (fun _ => has_deriv_at_linear_mul_difference) (fun _ => hlo_173) (fun _ => h32) (fun _ => h_loc_20011) h_loc_8749
  have projective_modification_condition := hT E h_le_4120 m r c s G q q' (fun _ => NumberFieldMeasure_15.witt_root_index E 3) X W D H hcard hr h_arg_5322 h_le_3674 hFs h_loc_10083 hFc h_loc_23283
    (pow_100 trace_ad_mul_ad_eq_dot_product (by omega) hRs) (fun i => pow_100 trace_ad_mul_ad_eq_dot_product (by omega) (h_le_7125 i)) h_loc_16225 h_arg_13565 (fun _ => root_relations) (fun _ => hlo_173) hX hW h_loc_20087 h_loc_22594
  have h_loc_13649 : ∀ i, thi_100 (fun ω => E.exists_residue_specialization r (W i) ω ≠ E.exists_residue_specialization r (W' i) ω) ≤ E.sc.τ / 8 := fun i => by
    have h := disagreement_triangle (E.exists_residue_specialization r (W i)) (E.matrix_prime_power_coordinates G r X i) (E.exists_residue_specialization r (W' i))
    rw [disagreement_symm (E.matrix_prime_power_coordinates G r X i)] at h
    linarith [h_loc_22594 i, h_arg_3276 i]
  have h_loc_23559 := h_loc_21996 E specialize_rename_eq_aeval m r c q' q'' W W' hcard hFc h_arg_435 (fun i => pow_100 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by omega) (h_le_7125 i)) h_arg_13565 h_arg_7004 hW hW'
    h_loc_13649
  have differential_vanishing_condition : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q'' W')) + (E.Z ^ (k + 4))⁻¹ := by
    have h := pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q'' W'))
    have hb : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q X)) * dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q'' W')) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← ten_101 (k + 4)]
      exact mul_le_mul h_le_6745 h_loc_23559 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have h_loc_9582 : 8 * (E.Z ^ (k + 4))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have matrix_comparison_of_local_data : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h_mem_1597 : (8 : ℝ) ≤ E.Z ^ 4 :=
      le_trans (by norm_num) (le_trans E.number_field_measure_eq (by simpa using pow_le_pow_right₀ map_zeta_ratio (show 1 ≤ 4 by norm_num)))
    have h4 : (E.Z ^ 4)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_mem_1597
    rw [pow_add, mul_inv]
    nlinarith
  linarith [field_absolute_value, sublattice_degree_inequalities, two_mul_I_ne_zero, modular_matrix_family, h_loc_7389, h_loc_1151, projective_modification_condition, differential_vanishing_condition]

end NumberFieldMeasure

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
