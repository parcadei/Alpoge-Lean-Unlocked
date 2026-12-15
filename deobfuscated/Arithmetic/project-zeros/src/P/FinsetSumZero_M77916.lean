module

public import P.SmallRangeSequence_M22798
public import P.ValuationComparisonOfLinearForms_M93310
public import P.UniformizationRowSum_M71736
public import P.ResidueMatrixConePairing_M47491
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MapFinsetSum_M10057
public import P.UniformizationRowSum_M01645
public import P.ModularEstimateOfDomination_M58996
public import P.SqLeSumNormPowSq_M04517
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantMeasureBounds
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone com_125 com_125.Field com_125.Field.Quantitative_1
open ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeResidue ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeModulus_3

section DerivationEmbeddingInvariance

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

theorem insert_insert_disjoint_union {κ : Type} [DecidableEq κ] {k : κ} {B : Finset κ} (h_loc_22556 : k ∉ B) (i : κ) :
    insert i (insert k B) = insert i B ∪ (if i = k then ∅ else {k}) ∧
      Disjoint (insert i B) (if i = k then ∅ else {k}) := by
  by_cases h : i = k
  · subst h
    simp
  · rw [if_neg h]
    refine ⟨?_, Finset.disjoint_singleton_right.2 ?_⟩
    · ext l
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    · simp [h_loc_22556, Ne.symm h]

include S in
theorem local_derivative_bound_of_unit [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i))
    (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → characteristic_locus → ZMod (p ^ n)} (hE : ∀ τ, siegel_uniformization_1 (E τ)) {X : characteristic_locus → κ × T → ZMod (p ^ n)} (hX : siegel_uniformization_1 X)
    (k : κ) (B : Finset κ) (h_loc_22556 : k ∉ B) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 (insert k B)) α.2) X =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 B) α.2) X ⊞₂
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) (valuation_comparison_of_linear_forms k X) := by
  have hs : ∀ (C : κ × T → Finset κ) α, nonnegative_function_family_bound n (optional_place_transition a (C α) α.2) := fun C α => measurable_rescaling_bound a ha _ _
  have h_le_5518 := uniform_coordinate_family_bound S k hX (A := fun α => optional_place_transition a {k} α.2) (fun α => measurable_rescaling_bound a ha _ _) fun _ _ _ _ _ => le_rfl
  have hU : siegel_uniformization_1 (valuation_comparison_of_linear_forms k X) := h_le_5518.1
  set U := com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 B) α.2) X with pairwise_disjoint_1
  set is_dependent_over_set := com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) (valuation_comparison_of_linear_forms k X) with h_arg_3155
  set analytic_polynomial_bound_3 := com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) X with h_arg_1207
  set x := com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 (insert k B)) α.2) X with hxd
  have hx : x = U ⊞₂ analytic_polynomial_bound_3 := by
    rw [hxd, pairwise_disjoint_1, h_arg_1207, ← com_125.Cone.weighted_construction_add S (fun α => measurable_rescaling_bound a ha _ _) (fun α => measurable_rescaling_bound a ha _ _) hX]
    congr 1
    funext α
    simp only [Pi.add_apply]
    rw [(insert_insert_disjoint_union h_loc_22556 α.1).1, optional_transition_disjoint_union a (insert_insert_disjoint_union h_loc_22556 α.1).2]
  have h_loc_2197 : matrix_family_bilinear_form U analytic_polynomial_bound_3 = 0 := by
    rw [pairwise_disjoint_1, h_arg_1207, residue_vectors_orthogonal S a ha h_loc_2977 hE hX]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 (insert_insert_disjoint_union h_loc_22556 α.1).2, Finset.sum_empty]
  have hQ : matrix_family_bilinear_form analytic_polynomial_bound_3 analytic_polynomial_bound_3 = matrix_family_bilinear_form is_dependent_over_set is_dependent_over_set := by
    rw [h_arg_1207, h_arg_3155, residue_vectors_orthogonal S a ha h_loc_2977 hE hX, residue_vectors_orthogonal S a ha h_loc_2977 hE hU]
  have h_le_6233 : matrix_family_bilinear_form U is_dependent_over_set ≤ 0 := by
    have hVs : ∀ i, insert i B ⊆ (if i = k then Finset.univ else Finset.univ.erase k) := by
      intro i
      by_cases h : i = k
      · rw [if_pos h]
        exact Finset.subset_univ _
      · rw [if_neg h]
        intro l hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_insert.1 hl with h' | h'
        · exact h h'.symm
        · exact h_loc_22556 h'
    have h_loc_21031 : com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) X =
        U ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n
          (fun α => optional_place_transition a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X := by
      rw [pairwise_disjoint_1, ← com_125.Cone.weighted_construction_add S (fun α => measurable_rescaling_bound a ha _ _) (fun α => measurable_rescaling_bound a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← optional_transition_disjoint_union a Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hVs α.1)]
    have h_loc_2454 := (uniform_coordinate_family_bound S k hX
      (A := fun α => optional_place_transition a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fun α => measurable_rescaling_bound a ha _ _)
      fun i τ m μ _ => optional_place_transition_mono a (by rw [if_pos rfl]; exact Finset.subset_univ _) τ m μ).2
    have h0 : matrix_family_bilinear_form is_dependent_over_set (com_125.Cone.homogeneous_mem_span_of_degree_gt S n
        (fun α => optional_place_transition a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (valuation_comparison_of_linear_forms k X)) = 0 := by
      rw [h_arg_3155, residue_vectors_orthogonal S a ha h_loc_2977 hE hU]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α.1 = k
      · rw [if_pos h, if_pos h, Finset.empty_inter, Finset.sum_empty]
      · rw [if_neg h, if_neg h, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), Finset.sum_empty]
    have hR : 0 ≤ matrix_family_bilinear_form is_dependent_over_set (com_125.Cone.homogeneous_mem_span_of_degree_gt S n
        (fun α => optional_place_transition a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X) :=
      uniform_pair_nonneg S (fun α => measurable_rescaling_bound a ha _ _) (fun α => measurable_rescaling_bound a ha _ _) hU hX
    have height_bound_scaled_monomial := MetricCone.pairing_box_add_of_opposite is_dependent_over_set U (com_125.Cone.homogeneous_mem_span_of_degree_gt S n
      (fun α => optional_place_transition a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X)
    rw [← h_loc_21031, ← h_loc_2454, h0] at height_bound_scaled_monomial
    rw [matrix_family_pairing_comm]
    linarith
  have h_le_3700 : matrix_family_bilinear_form is_dependent_over_set is_dependent_over_set ≤ matrix_family_bilinear_form x is_dependent_over_set := by
    have hsplit : x = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a {k} α.2) X ⊞₂
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a ((insert α.1 (insert k B)).erase k) α.2) X := by
      rw [hxd, ← com_125.Cone.weighted_construction_add S (fun α => measurable_rescaling_bound a ha _ _) (fun α => measurable_rescaling_bound a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← optional_transition_disjoint_union a (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), ← Finset.insert_eq,
        Finset.insert_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self k B))]
    have h1 : matrix_family_bilinear_form is_dependent_over_set (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a {k} α.2) (valuation_comparison_of_linear_forms k X)) = matrix_family_bilinear_form is_dependent_over_set is_dependent_over_set := by
      rw [h_arg_3155, residue_vectors_orthogonal S a ha h_loc_2977 hE hU, residue_vectors_orthogonal S a ha h_loc_2977 hE hU]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = k <;> simp [h]
    have hR : 0 ≤ matrix_family_bilinear_form is_dependent_over_set (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a ((insert α.1 (insert k B)).erase k) α.2) X) :=
      uniform_pair_nonneg S (fun α => measurable_rescaling_bound a ha _ _) (fun α => measurable_rescaling_bound a ha _ _) hU hX
    have height_bound_scaled_monomial := MetricCone.pairing_box_add_of_opposite is_dependent_over_set (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a {k} α.2) X)
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a ((insert α.1 (insert k B)).erase k) α.2) X)
    rw [← hsplit, ← h_le_5518.2, h1] at height_bound_scaled_monomial
    rw [matrix_family_pairing_comm x is_dependent_over_set]
    linarith
  have hnx : isi_100 x ^ 2 = isi_100 U ^ 2 + matrix_family_bilinear_form is_dependent_over_set is_dependent_over_set := by
    rw [hx, MetricCone.norm_add_sq_1, h_loc_2197, ← pairing_self_eq_norm_sq analytic_polynomial_bound_3, hQ]
    ring
  have hxU : matrix_family_bilinear_form x U = isi_100 U ^ 2 := by
    rw [hx, matrix_family_pairing_comm, Top.pairing_self_add, h_loc_2197, add_zero]
  have hy : isi_100 (U ⊞₂ is_dependent_over_set) ^ 2 = isi_100 U ^ 2 + matrix_family_bilinear_form is_dependent_over_set is_dependent_over_set + 2 * matrix_family_bilinear_form U is_dependent_over_set := by
    rw [MetricCone.norm_add_sq_1, ← pairing_self_eq_norm_sq is_dependent_over_set]
  have hxy := MetricCone.pairing_box_add_of_opposite x U is_dependent_over_set
  apply Top.eq_of_bilinear_lower_bound
  · linarith
  · linarith

include S in
theorem orthogonal_profile_sum [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i))
    (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : siegel_uniformization_1 Z) (E' : Unit × T → characteristic_locus → ZMod (p ^ n)) (hle_121 : siegel_uniformization_1 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (blo_104 : siegel_uniformization_1 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o))) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i => sum_filtration_increments S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (witt_lift_matrix_condition W Z) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [show (Finset.univ : Finset (κ × T)) = ∅ from Finset.univ_eq_empty]
    simp [prime_power_fiber_scaling_finset_sum]
  set X : characteristic_locus → κ × T → ZMod (p ^ n) := fun o i => E' ((), i.2) o + g i (Z o) with h_mem_1673
  have hlo_107 : ∀ τ : T, siegel_uniformization_1 (E' ((), τ)) := fun τ => ((joint_iff_marginals_and_independence (E := E')).1 hle_121).1 ((), τ)
  have h_loc_17884 : bou_100 Z (witt_lift_matrix_condition W Z) := bounded_parameter_set_of_loc int_109.1
  have hdiff : ∀ k (α : κ × T), α.1 ≠ k → ∀ ω, valuation_comparison_of_linear_forms k X ω α = g α (Z ω) - g (k, α.2) (Z ω) := by
    intro k α h ω
    simp only [valuation_comparison_of_linear_forms, if_neg h, h_mem_1673]
    ring
  have h_loc_13288 : ∀ k (α : κ × T), α.1 ≠ k → observable_relation (fun ω => valuation_comparison_of_linear_forms k X ω α) Z := by
    intro k α h ω ω' e
    simp only [hdiff k α h, e]
  have h_loc_20034 : ∀ k, siegel_uniformization_1 (valuation_comparison_of_linear_forms k X) := fun k =>
    (uniform_coordinate_family_bound S k blo_104 (A := fun α => optional_place_transition a {k} α.2) (fun α => measurable_rescaling_bound a ha _ _)
      fun _ _ _ _ _ => le_rfl).1
  have house_zero_2 : ∀ k (α : κ × T), sum_filtration_increments S n (optional_place_transition a ∅ α.2) (fun ω => valuation_comparison_of_linear_forms k X ω α) = 0 := by
    intro k α
    rw [show optional_place_transition a (∅ : Finset κ) α.2 = 0 by simp [optional_place_transition], com_125.Cone.sum_filtration_increments_zero_1 S (uniformization_row_sum (h_loc_20034 k) α)]
  have hind : ∀ B : Finset κ, matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 ∅) α.2) X) +
      ∑ k ∈ B, matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) (valuation_comparison_of_linear_forms k X)) ≤
        matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 B) α.2) X) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert k B hk ih =>
      rw [Finset.sum_insert hk, local_derivative_bound_of_unit S a ha h_loc_2977 hlo_107 blo_104 k B hk]
      have h1 := MetricCone.pairing_box_add_of_opposite (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 B) α.2) X)
        (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) (valuation_comparison_of_linear_forms k X))
      linarith
  have dependent_of_height_axioms : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else com_125.Cone.paired_integrals_eq_diagonal p n (a (k, α.2))) ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) (valuation_comparison_of_linear_forms k X)) := by
    intro k
    have hb := Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le (witt_lift_matrix_condition W Z) (Finset.univ : Finset (κ × T))
      fun α => sum_filtration_increments S n (optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) fun ω => valuation_comparison_of_linear_forms k X ω α
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k
    · rw [if_pos h, if_pos h, house_zero_2, bilinear_form_zero_right]
    · rw [if_neg h, if_neg h, show optional_place_transition a {k} α.2 = a (k, α.2) by simp [optional_place_transition]]
      exact (valuation_increment_pairing S int_109 (ha _) (uniformization_row_sum (h_loc_20034 k) α) (h_loc_13288 k α h)).symm
  have htop : matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 Finset.univ) α.2) X) =
      ∑ α : κ × T, (if α.1 = k₀ then 0 else com_125.Cone.paired_integrals_eq_diagonal p n (optional_place_transition a Finset.univ α.2)) := by
    have e1 : (fun α : κ × T => optional_place_transition a (insert α.1 Finset.univ) α.2) = fun α => optional_place_transition a Finset.univ α.2 := by
      funext α
      rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have e2 := (uniform_coordinate_family_bound S k₀ blo_104 (A := fun α => optional_place_transition a Finset.univ α.2) (fun α => measurable_rescaling_bound a ha _ _)
      fun _ _ _ _ _ => le_rfl).2
    have spe_100 : (fun α : κ × T => optional_place_transition a Finset.univ α.2) =
        (fun α => optional_place_transition a (if α.1 = k₀ then Finset.univ else ∅) α.2) +
          fun α => optional_place_transition a (if α.1 = k₀ then ∅ else Finset.univ) α.2 := by
      funext α
      simp only [Pi.add_apply]
      by_cases h : α.1 = k₀ <;> simp [h, optional_place_transition]
    rw [e1, ← e2, spe_100, com_125.Cone.weighted_construction_add S (fun α => measurable_rescaling_bound a ha _ _) (fun α => measurable_rescaling_bound a ha _ _) (h_loc_20034 k₀)]
    set hypersurface_coefficients : characteristic_locus → Unit × T → ZMod (p ^ n) := fun ω q => E' q ω + g (k₀, q.2) (Z ω) with h_arg_6053
    have h_loc_23508 : siegel_uniformization_1 hypersurface_coefficients ∧ Indep hypersurface_coefficients Z :=
      Indep.finite_polynomial_system_estimate hle_121 hi fun d => Equiv.addRight fun q : Unit × T => g (k₀, q.2) d
    have hfx : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        bou_100 hypersurface_coefficients (sum_filtration_increments S n (optional_place_transition a (if α.1 = k₀ then Finset.univ else ∅) α.2) fun ω => valuation_comparison_of_linear_forms k₀ X ω α) := by
      rintro ⟨i, τ⟩ -
      by_cases h : i = k₀
      · subst h
        rw [if_pos rfl]
        refine bou_100.mono ((com_125.Cone.equivariant_sum_filtration_increments S (measurable_rescaling_bound a ha _ _)).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_row_sum (h_loc_20034 i) (i, τ))) ?_
        intro ω ω' e
        have e' := congrFun e ((), τ)
        simp only [h_arg_6053] at e'
        simp only [valuation_comparison_of_linear_forms, if_pos rfl, h_mem_1673]
        exact e'
      · rw [if_neg h]
        have hz := house_zero_2 k₀ (i, τ)
        rw [hz]
        exact fun g _ => pri_109 g
    have hfy : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        bou_100 Z (sum_filtration_increments S n (optional_place_transition a (if α.1 = k₀ then ∅ else Finset.univ) α.2) fun ω => valuation_comparison_of_linear_forms k₀ X ω α) := by
      intro α _
      by_cases h : α.1 = k₀
      · rw [if_pos h, house_zero_2]
        exact fun g _ => pri_109 g
      · rw [if_neg h]
        exact bou_100.mono ((com_125.Cone.equivariant_sum_filtration_increments S (measurable_rescaling_bound a ha _ _)).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_row_sum (h_loc_20034 k₀) α)) (h_loc_13288 k₀ α h)
    have hx := com_125.Cone.bilinear_form_list_fold h_loc_23508.1 _ _ hfx
    have hy := com_125.Cone.bilinear_form_list_fold int_109 _ _ hfy
    have hN := (com_125.Cone.equivariant_of_nonnegative_bounds S (fun α => measurable_rescaling_bound a ha (if α.1 = k₀ then Finset.univ else ∅) α.2)).preserved_under_nonneg_shift _
      (h_loc_20034 k₀)
    simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt, prime_power_fiber_scaling_finset_sum] at hN ⊢
    rw [matrix_family_pairing_comm, PrimeAverages.pairing_add_of_indep h_loc_23508.2 hN hx.1 hy.1 h_loc_17884, matrix_family_pairing_comm]
    refine hy.2.trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k₀
    · rw [if_pos h, if_pos h, house_zero_2, bilinear_form_zero_right]
    · rw [if_neg h, if_neg h]
      exact valuation_increment_pairing S int_109 (measurable_rescaling_bound a ha _ _) (uniformization_row_sum (h_loc_20034 k₀) α) (h_loc_13288 k₀ α h)
  set M : T → ℝ := fun τ => ∑ l, com_125.Cone.paired_integrals_eq_diagonal p n (a (l, τ)) with h_loc_14898
  have h_mem_1482 : matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 Finset.univ) α.2) X) =
      (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ := by
    have hm : ∀ τ, com_125.Cone.paired_integrals_eq_diagonal p n (optional_place_transition a Finset.univ τ) = M τ := fun τ => optional_transition_diagonal_sum S a ha (hlo_107 τ) Finset.univ τ
    rw [htop]
    simp only [hm]
    exact eq_sub_of_add_eq (sum_except_fiber_add k₀ M)
  have hsum : (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ ≤
      ∑ k, matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (if α.1 = k then ∅ else {k}) α.2) (valuation_comparison_of_linear_forms k X)) := by
    have hk : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else com_125.Cone.paired_integrals_eq_diagonal p n (a (k, α.2))) =
        (Fintype.card κ : ℝ) * ∑ τ, com_125.Cone.paired_integrals_eq_diagonal p n (a (k, τ)) - ∑ τ, com_125.Cone.paired_integrals_eq_diagonal p n (a (k, τ)) :=
      fun k => eq_sub_of_add_eq (sum_except_fiber_add k fun τ => com_125.Cone.paired_integrals_eq_diagonal p n (a (k, τ)))
    have hc : ∑ k, ∑ τ, com_125.Cone.paired_integrals_eq_diagonal p n (a (k, τ)) = ∑ τ, M τ := Finset.sum_comm
    calc (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ =
        ∑ k, ((Fintype.card κ : ℝ) * ∑ τ, com_125.Cone.paired_integrals_eq_diagonal p n (a (k, τ)) - ∑ τ, com_125.Cone.paired_integrals_eq_diagonal p n (a (k, τ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      _ = ∑ k, ∑ α : κ × T, (if α.1 = k then 0 else com_125.Cone.paired_integrals_eq_diagonal p n (a (k, α.2))) :=
          Finset.sum_congr rfl fun k _ => (hk k).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => dependent_of_height_axioms k
  have h0 := hind Finset.univ
  have hu0 : com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α => optional_place_transition a (insert α.1 ∅) α.2) X =
      prime_power_fiber_scaling_finset_sum Finset.univ fun i => sum_filtration_increments S n (a i) fun o => X o i := by
    simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt]
    congr 1
    funext α
    simp [optional_place_transition]
  rw [hu0] at h0
  rw [matrix_family_pairing_comm]
  linarith

end DerivationEmbeddingInvariance

theorem finset_sum_zero {K : Type} [Field K] {W : NormalizedMeasureAction K} {σ : Type} (s : Finset σ) :
    prime_power_fiber_scaling_finset_sum s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, MetricCone.box_zero_eq_top]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_weight_family_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, nonnegative_function_family_bound n (a i)) (harnack_imaginary_part : ∀ i j μ, a i j μ ≤ 1) (hei_103 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_loc_2977 : ∀ k l τ, k ≠ l → com_125.Cone.sum_100 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : siegel_uniformization_1 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hle_121 : siegel_uniformization_1 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (blo_104 : siegel_uniformization_1 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤ 0 := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · rw [w.residue_error_eq_restriction hP int_109.1]
    erw [← (w.exists_derivation_over_algebraic_extension.core P).map_valuation_matrix_of_loc int_109.1]
    simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
    rw [← com_125.map_finset_sum_2, ((w.exists_derivation_over_algebraic_extension.core P).preserves_pairing_and_invariant _ _).1]
    exact orthogonal_profile_sum (w.exists_derivation_over_algebraic_extension.sys P h7) a ha h_loc_2977 int_109 E' hle_121 hi g blo_104
  · simp only [com_125.FlatUltrafilterModel.con_100, dif_neg h7, finset_sum_zero]
    exact le_of_eq (bilinear_form_zero_left _)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantMeasureBounds
