import P.ResidueLiftingOfMeasureAndPrimeResidue_M64945
import P.WeightedSumOnCountFibre_M95182
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.IntegralZeroSetBounds

theorem valuation_direct_sum {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

theorem depends_on_mono {Γ : Type} {E : characteristic_locus → Γ} {J J' : Finset prime_measure_index} (h : DependsOn E (J : Set prime_measure_index))
    (blo_104 : J ⊆ J') :
    DependsOn E (J' : Set prime_measure_index) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (blo_104 (Finset.mem_coe.1 hi)))

theorem exists_ring_model_of_galois_rat_func {ι : Type} (W : Finset ι) (q : ι → Finset prime_measure_index → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset prime_measure_index, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, blo_104⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right blo_104
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem chord_length_upper_bound {X r D δ : ℝ} (h_loc_24386 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have h_le_4404 : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) h_le_4404 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ h_loc_24386 hB two_ne_zero).1 hsq

theorem bilinear_form_filtration_sum {A : DenseRationalPlaceSystem} (g : configuration_permutation_subgroup) (y : A.M.F) :
    isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ^ 2 = 4 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2 - dist y (g • y) ^ 2 := by
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have hnm : isi_100 (g • y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := coprime_power_twist_height_bound.norm_action_invariant g y
  have h_loc_21451 : (g • y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := NormalizedMeasureAction.projection_coloring_invariant A.toNormalizedMeasureAction g y
  have e1 := MetricCone.norm_add_sq_1 y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation
  have e2 := MetricCone.dist_sq_eq_symm_integral y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation
  have spe_100 : dist y (g • y) ^ 2 = dist y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation ^ 2 := by
    rw [Mri_100.dist_sq_eq_base_add_coord_sq hm y (g • y), h_loc_21451]; ring
  rw [← valuation_direct_sum]
  rw [hnm] at e1 e2
  linarith

theorem finite_set_property_of_metric_bound (hR : prime_residue_class_condition_1) (hX : residue_lifting_condition_2) (hD : prime_place_residue_matrix_condition) (hF : residue_estimate_condition_1) : orbit_sum_and_distance_bounds := by
  classical
  have hT : HeightTransfer_1 := hR.2.2.2.1
  have h_loc_23854 : modular_counting_condition := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m h_le_2504 h_loc_8905 he h_loc_2028
  obtain ⟨filtered_interpolant, h_le_3634, hlo_117⟩ := id h_le_2504
  have h_loc_25090 : ∀ g : configuration_permutation_subgroup, S.wit_100 (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := h_loc_23854 d y S.ThetaAdditionLaw g filtered_interpolant h_le_3634
    exact (show A.type_a_weight_parity_condition (g • y) ∧ weighted_atlas_transform.is_bounded_integral_filtration (g • y) S.ThetaAdditionLaw ∧ d.D (g • y) ≤
        S.auxiliary_matrix_minor from ⟨a, b, c.le.trans hlo_117⟩)
  have trace_bound_of_entry_bounds : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  have h_cont_63 : ∀ (P : Nat.Primes) (k : configuration_permutation_subgroup), A.map_105 P (k • y) = k • A.map_105 P y :=
      fun P k => A.residue_map_permute P k y
  obtain ⟨vector_submodule_of_matrix, hB1, h1⟩ := h_loc_8905
  obtain ⟨N₀, hN₀⟩ := exists_ring_model_of_galois_rat_func S.W (fun P J => P ∉ vector_submodule_of_matrix → ∃ (Γ : Type) (E : characteristic_locus → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set prime_measure_index) ∧ Indep E (PrimeLocalAnalysis.fin_110 I) ∧ (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • w = w) ∧
      dist (A.map_105 P y) w ≤ e)
    (fun P J J' blo_104 hq hP => by
      obtain ⟨Γ, E, w, hE, h_mem_588⟩ := hq hP
      exact ⟨Γ, E, w, depends_on_mono hE blo_104, h_mem_588⟩)
    (fun P hP => by
      by_cases h_loc_24806 : P ∈ vector_submodule_of_matrix
      · exact ⟨∅, fun h => absurd h_loc_24806 h⟩
      · obtain ⟨Γ, E, w, h_loc_10636, hfix, hdist⟩ := h1 P hP h_loc_24806
        obtain ⟨J, blo_104⟩ := h_loc_10636.1
        exact ⟨J, fun _ => ⟨Γ, E, w, blo_104, h_loc_10636, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ vector_submodule_of_matrix → ∃ (Γ : Type) (E : characteristic_locus → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset prime_measure_index) : Set prime_measure_index) ∧ Indep E (PrimeLocalAnalysis.fin_110 I) ∧
      (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • w = w) ∧ dist (A.map_105 P y) w ≤ e := fun P hP h_loc_24806 => by
    obtain ⟨Γ, E, w, hE, h_mem_588⟩ := hN₀ P hP h_loc_24806
    exact ⟨Γ, E, w, depends_on_mono hE Finset.subset_union_right, h_mem_588⟩
  obtain ⟨g, K', hK', h_loc_4299⟩ := PrimeLocalAnalysis.exists_disjoint_translate ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have exists_normalized_moment_derivative : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have has_deriv_at_linear_mul_difference : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have h_subset_40 : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have residue_pair_value_1 : permutation_support_condition I g := by
    unfold permutation_support_condition; exact ⟨(I ∪ N₀) \ I ∪ K', exists_normalized_moment_derivative, (PrimeLocalAnalysis.residue_index_sets_compatible.renaming h_loc_4299).1⟩
  obtain ⟨g', N', hNN', h_le_8549, homogeneous_component_mem_move⟩ := hF y filtered_interpolant (I ∪ N₀)
  obtain ⟨block_matrix_data, finite_module_eq, h3⟩ := hT S y (g' • y) h_le_2504 (h_loc_25090 g')
  obtain ⟨P, h_loc_19122, h_loc_24806⟩ : ∃ P ∈ S.W, P ∉ vector_submodule_of_matrix ∪ block_matrix_data := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ vector_submodule_of_matrix ∪ block_matrix_data from fun P hP => hno P hP)
    have nor_101 := Finset.card_union_le vector_submodule_of_matrix block_matrix_data
    have hc : (S.W.card : ℝ) ≤ vector_submodule_of_matrix.card + block_matrix_data.card := by exact_mod_cast hc1.trans nor_101
    have h0 : (0 : ℝ) ≤ block_matrix_data.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at h_loc_24806
  obtain ⟨Γ, E, w, h_loc_13491, h_loc_10636, hfix, hdist⟩ := hN P h_loc_19122 h_loc_24806.1
  obtain ⟨-, -, h_loc_16653, -⟩ := h3 P h_loc_19122 h_loc_24806.2
  rw [h_cont_63 P g'] at h_loc_16653
  have h_loc_9987 := hX E I ((I ∪ N₀) \ I) K' g exists_normalized_moment_derivative has_deriv_at_linear_mul_difference (depends_on_mono h_loc_13491 h_subset_40) h_loc_4299 h_loc_10636
  have h_loc_13232 : Indep (prime_power_lift_condition_reindex g' E) E := PrimeLocalAnalysis.indep_of_disjoint_supports (homogeneous_component_mem_move E h_loc_13491) h_loc_13491 hNN'.symm
  have heq := hD E w g g' hfix h_loc_9987.1 h_loc_13232
  have hlip : dist (A.map_105 P y) (A.map_105 P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.dist_map_to_residue_field_le P).dist_le_mul y (g • y)
  rw [h_cont_63 P g] at hlip
  have a1 := dist_triangle4 w (A.map_105 P y) (g • A.map_105 P y) (g • w)
  have a2 := dist_triangle4 (A.map_105 P y) w (g' • w) (g' • A.map_105 P y)
  have evr_100 := _root_.dist_smul g (A.map_105 P y) w
  have blm_100 := _root_.dist_smul g' w (A.map_105 P y)
  have def_100 := dist_comm w (A.map_105 P y)
  have hd' : Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation := mul_nonneg (Real.sqrt_nonneg _) (MetricCone.matrix_norm_nonneg _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [h_le_8549, mul_pow, hs]
  have hchain : Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation - (4 * e + S.trdeg_of_independent_coordinate_polynomials) ≤ dist y (g • y) := by linarith
  have hnorm : isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ Real.sqrt 2 * isi_100 y.exists_maximal_ideal_of_valuation + (4 * e + S.trdeg_of_independent_coordinate_polynomials) :=
    chord_length_upper_bound (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) (by linarith) dist_nonneg
        (bilinear_form_filtration_sum g y) hchain
  obtain ⟨differential_field_condition_11, submodule_independence, h2⟩ := hT S y (g • y) h_le_2504 (h_loc_25090 g)
  refine ⟨g, residue_pair_value_1, hnorm, ?_⟩
  unfold mem_valuation_relation_of_basis_power ThresholdIndexedPath.hol_101
  refine ⟨vector_submodule_of_matrix ∪ differential_field_condition_11, ?_, fun Q hQ h_loc_7348 => ?_⟩
  · have hc := Finset.card_union_le vector_submodule_of_matrix differential_field_condition_11
    have hc' : ((vector_submodule_of_matrix ∪ differential_field_condition_11).card : ℝ) ≤ vector_submodule_of_matrix.card + differential_field_condition_11.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at h_loc_7348
    obtain ⟨Γ, E, w, h_loc_13491, h_loc_10636, hfix, hdist⟩ := hN Q hQ h_loc_7348.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ h_loc_7348.2
    rw [h_cont_63 Q g] at h2b
    have h_loc_9987 := hX E I ((I ∪ N₀) \ I) K' g exists_normalized_moment_derivative has_deriv_at_linear_mul_difference (depends_on_mono h_loc_13491 h_subset_40) h_loc_4299 h_loc_10636
    refine ⟨Γ × Γ, PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g E) E, w ⊞₂ g • w, h_loc_9987.2, fun h hh => ?_, ?_⟩
    · have hA : prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g E) = prime_power_lift_condition_reindex g E := congrArg (fun F : characteristic_locus → Γ × Γ => fun ω => (F ω).1) hh
      have hB : prime_power_lift_condition_reindex h E = E := congrArg (fun F : characteristic_locus → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_loc_18451 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := NormalizedMeasureAction.action_map_add (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_loc_18451]
    · have height_bound_scaled_monomial := MetricCone.dist_translate_scaled_sum (A.map_105 Q y) (g • A.map_105 Q y) w (g • w)
      have evr_100 := _root_.dist_smul g (A.map_105 Q y) w
      have exi_200 := dist_triangle (A.map_105 Q (y ⊞₂ g • y)) (A.map_105 Q y ⊞₂ g • A.map_105 Q y) (w ⊞₂ g • w)
      linarith

theorem compatibility_condition_holds_3 : arithmetic_prime_of_residue_conditions := fun _ _ hR hX hD hF => finite_set_property_of_metric_bound hR hX hD hF

end w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition
