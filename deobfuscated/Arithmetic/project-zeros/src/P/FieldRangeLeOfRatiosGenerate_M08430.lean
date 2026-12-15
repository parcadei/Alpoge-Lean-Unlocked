module

public import P.DistLeOfRareResidueError_M97387
public import P.DifferenceEqThreshold_M82560
public import P.SelfPairingsEquivariant_M95018
public import P.ExistsRealSeparatingElement_M76954
public import P.ExtensionFiniteCondition_M04222
public import P.ExistsMapOfAevalEqZeroIff_M02714
public import P.IndexedPairingLowerBound_M26583
public import P.ProjectionConfigurationEq_M83062
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.LargeParameterBoundAdd_M25209

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

namespace GaloisAction_9

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓}

theorem prime_matrix_mem_ideal : (ProjectiveKobayashiChain.o : B.T.toCommensurableSublatticeFamily.X) ∈ tower_subset B := by
  have h_loc_14323 : B.T.o.pow Unit ∈ B.T.L Unit := B.T.mem_valuation_subring_of_is_integral_2 Unit
  have h_loc_4813 : B.T.o ∈ B.T.C Unit := by
    have := B.T.matrix_card_le Unit h_loc_14323
    rwa [Closed_1.pow_unit_1] at this
  refine ⟨B.exists_alg_closed_valuation_extension.map_origin_eq_zero, h_loc_14323, 0, ?_⟩
  show B.T.exists_uniform_valuation_bound_of_is_algebraic 0 B.T.o ≤ B.T.o.pow Unit ∧ B.T.o.pow Unit ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic (-0) B.T.o
  rw [neg_zero, Closed_1.zero_stage_eq_self h_loc_4813, Closed_1.pow_unit_1]
  exact ⟨le_rfl, le_rfl⟩

theorem self_pairing_difference_mem_ideal {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) {z : M.F} (hz : filtration_condition_1 z) :
    difference_eq_sum_self_pairings B n z ∈ tower_subset B := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨by rw [self_pairing_chart_identity hn.2]; exact hn.1, translated_point_trivial_reduction hn.2 ha⟩

theorem fold_pairing_mem_ideal {bounded_complexity_polynomial_locus : List M.F} (hb : ∀ z ∈ bounded_complexity_polynomial_locus, filtration_condition_1 z) {n : B.T.toCommensurableSublatticeFamily.X}
    (hn : n ∈ tower_subset B) : bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings B) n ∈ tower_subset B := by
  induction bounded_complexity_polynomial_locus generalizing n with
  | nil => exact hn
  | cons z bounded_complexity_polynomial_locus ih =>
    rw [List.foldl_cons]
    exact ih (fun w hw => hb w (List.mem_cons_of_mem z hw))
      (self_pairing_difference_mem_ideal hn (hb z List.mem_cons_self))

theorem polynomial_locus_norm_sum_bound {bounded_complexity_polynomial_locus : List M.F} (hc : ∀ z ∈ bounded_complexity_polynomial_locus, admissible_field_set z) (hb : ∀ z ∈ bounded_complexity_polynomial_locus, filtration_condition_1 z)
    {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) :
    dist (bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings B) n) ProjectiveKobayashiChain.o ≤ dist n ProjectiveKobayashiChain.o + (bounded_complexity_polynomial_locus.map isi_100).sum := by
  induction bounded_complexity_polynomial_locus generalizing n with
  | nil => simp
  | cons z bounded_complexity_polynomial_locus ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (self_pairing_difference_mem_ideal hn (hb z List.mem_cons_self))
    have h2 := dist_triangle (difference_eq_sum_self_pairings B n z) n ProjectiveKobayashiChain.o
    have h3 := dist_translate_eq_local_test hn (hc z List.mem_cons_self)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

theorem ideal_pairing_bound {bounded_complexity_polynomial_locus : List M.F} (hc : ∀ z ∈ bounded_complexity_polynomial_locus, admissible_field_set z) (hb : ∀ z ∈ bounded_complexity_polynomial_locus, filtration_condition_1 z)
    {y : M.F} (hy : admissible_field_set y) (c : ℝ) (hip : ∀ z ∈ bounded_complexity_polynomial_locus, -(c * isi_100 z) ≤ matrix_family_bilinear_form y z)
    {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) :
    B.exists_alg_closed_valuation_extension.b y n - c * (bounded_complexity_polynomial_locus.map isi_100).sum ≤ B.exists_alg_closed_valuation_extension.b y (bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings B) n) := by
  induction bounded_complexity_polynomial_locus generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, sub_zero]; exact le_rfl
  | cons z bounded_complexity_polynomial_locus ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (fun w hw => hip w (List.mem_cons_of_mem z hw))
      (self_pairing_difference_mem_ideal hn (hb z List.mem_cons_self))
    have h2 := bilinear_form_le_self_pairing hn hy (hc z List.mem_cons_self)
    have h3 := hip z List.mem_cons_self
    have e : B.exists_alg_closed_valuation_extension.b y (List.foldl (difference_eq_sum_self_pairings B) n (z :: bounded_complexity_polynomial_locus)) =
        B.exists_alg_closed_valuation_extension.b y (List.foldl (difference_eq_sum_self_pairings B) (difference_eq_sum_self_pairings B n z) bounded_complexity_polynomial_locus) := rfl
    rw [e, List.map_cons, List.sum_cons]
    linarith

theorem sum_local_tests_bound {bounded_complexity_polynomial_locus : List M.F} (hc : ∀ z ∈ bounded_complexity_polynomial_locus, admissible_field_set z) (hb : ∀ z ∈ bounded_complexity_polynomial_locus, filtration_condition_1 z)
    {y : M.F} (hy : admissible_field_set y) (c : ℝ) (hip : ∀ z ∈ bounded_complexity_polynomial_locus, -(c * isi_100 z) ≤ matrix_family_bilinear_form y z) :
    -(c * (bounded_complexity_polynomial_locus.map isi_100).sum) ≤ B.exists_alg_closed_valuation_extension.b y (bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings B) ProjectiveKobayashiChain.o) :=
  calc -(c * (bounded_complexity_polynomial_locus.map isi_100).sum) = B.exists_alg_closed_valuation_extension.b y ProjectiveKobayashiChain.o - c * (bounded_complexity_polynomial_locus.map isi_100).sum := by
        rw [B.exists_alg_closed_valuation_extension.base_value_eq_zero]; ring
    _ ≤ _ := ideal_pairing_bound hc hb hy c hip prime_matrix_mem_ideal

end Block

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def exists_rational_matrix_polynomials (h : MaskedCoefficientBounds L) : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) h.W.M := ⟨h.W.act, h.W.ratio_multiplier_eq⟩

theorem adjoint_action_fixed {h : MaskedCoefficientBounds L} (g : configuration_permutation_subgroup prime_measure_index) {z : h.W.M.F} (hz : ∃ I : Finset prime_measure_index, uniform_number_field_property_2 I ∧ supported_on_variables I z) :
    (exists_rational_matrix_polynomials h).adjoint_sub_eq_smul_imaginary_unit (exists_map_of_aeval_eq_zero_iff g) z = z := by
  obtain ⟨I, hI, h_loc_9472⟩ := hz
  obtain ⟨J, blo_104⟩ := g.2
  have h_loc_25116 : Renaming (exists_map_of_aeval_eq_zero_iff g).1 (J.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) := embedding_permutation_image_initial blo_104
  have hd : Disjoint I (J.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hI _ hn m rfl
  exact h_loc_9472 (exists_map_of_aeval_eq_zero_iff g) _ h_loc_25116 hd

theorem ordered_iso_fixed_point {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} (g : configuration_permutation_subgroup prime_measure_index) {bounded_complexity_polynomial_locus : List h.W.M.F}
    (hz : ∀ z ∈ bounded_complexity_polynomial_locus, (exists_rational_matrix_polynomials h).adjoint_sub_eq_smul_imaginary_unit g z = z) {n : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X} (hn : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g n = n) :
    (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g (bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p)) n) = bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p)) n := by
  induction bounded_complexity_polynomial_locus generalizing n with
  | nil => exact hn
  | cons z bounded_complexity_polynomial_locus ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_
    rw [self_pairings_equivariant (h.eval_sum_elim_eq_algebra_map_mul p) (h.exists_universal_polynomial_system p) (exists_rational_matrix_polynomials h) (h.average_equivariant p), hn, hz z List.mem_cons_self]

theorem coordinate_map_preserves_projection (h : Ext L) (y : h.W.M.F) : ((sum_index_at h).φ y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := by
  show (field_transform_1 (extension_finite_condition h) y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average
  simp only [field_transform_1, Mri_100.mul_volume_ball_le_lintegral_of_circle_average, Fin_101.map_preserves_theta_level]

theorem pairing_eq_zero_of_support (h : Ext L) {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) {z : h.W.M.F}
    (hz : ∃ J : Finset prime_measure_index, uniform_number_field_property_2 J ∧ supported_on_variables J z) : matrix_family_bilinear_form ((sum_index_at h).φ (h.W.F x)) z = 0 := by
  haveI := h.is_dense_of_hypotheses
  obtain ⟨J, blo_104, hzJ⟩ := hz
  obtain ⟨I, hI⟩ := hx
  have h_loc_9472 : supported_on_variables I (h.W.F x) := supported_of_left_continuous (W := h.W) hI
  obtain ⟨g, hg⟩ := exists_action_on_supported_elements (extension_finite_condition h) I
  have heq : (sum_index_at h).φ (h.W.F x) = g • h.W.F x := hg _ h_loc_9472
  have hN : mem_polar_cone_1 ((sum_index_at h).φ (h.W.F x)) := by
    intro q hq
    rw [heq, ← hq g, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, h.W.pairing_permutation_invariant]
    exact mem_polar_cone_of_eventual_residue_model (W := h.W) ⟨I, hI⟩ q hq
  have hd : Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact blo_104 _ hn' m rfl
  exact bilinear_eq_zero_of_disjoint_support (W := h.W) hd hN (supported_on_initial_variables (extension_finite_condition h) h_loc_9472) hzJ

end Host

end GaloisAction_9

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure RationalShadowApproximation (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) where
  bounded_complexity_polynomial_locus : List h.W.M.F
  integral_mul_sum_sub_pow_eq_zero : ∀ z ∈ bounded_complexity_polynomial_locus, admissible_field_set z
  bdd : ∀ z ∈ bounded_complexity_polynomial_locus, filtration_condition_1 z
  nonproportional_of_distinct_unit_residues : ∀ z ∈ bounded_complexity_polynomial_locus, ∃ I : Finset prime_measure_index, uniform_number_field_property_2 I ∧ supported_on_variables I z

namespace RationalShadowApproximation

variable {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} (s : RationalShadowApproximation h p)

def field_range_le_of_ratios_generate : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X := s.bounded_complexity_polynomial_locus.foldl (difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p)) ProjectiveKobayashiChain.o

def sum_nat_abs_coeff_le : ℝ := (s.bounded_complexity_polynomial_locus.map isi_100).sum

theorem exp_succ_sub_exp_nonneg : 0 ≤ s.sum_nat_abs_coeff_le :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact dist_nonneg

theorem combined_coordinates_mem_range : s.field_range_le_of_ratios_generate ∈ tower_subset (h.eval_sum_elim_eq_algebra_map_mul p) :=
  GaloisAction_9.fold_pairing_mem_ideal s.bdd GaloisAction_9.prime_matrix_mem_ideal

theorem exists_base_coordinates_of_galois_stable_line (g : configuration_permutation_subgroup prime_measure_index) : (h.exists_universal_polynomial_system p).app (exists_map_of_aeval_eq_zero_iff g) s.field_range_le_of_ratios_generate.pt.1 = s.field_range_le_of_ratios_generate.pt.1 :=
  congrArg (fun n : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X => n.pt.1)
    (GaloisAction_9.ordered_iso_fixed_point (exists_map_of_aeval_eq_zero_iff g) (fun z hz => GaloisAction_9.adjoint_action_fixed g (s.nonproportional_of_distinct_unit_residues z hz)) ((h.exists_universal_polynomial_system p).action_fixes_origin (exists_map_of_aeval_eq_zero_iff g)))

theorem dist_le_sum_abs_sub : dist s.field_range_le_of_ratios_generate ProjectiveKobayashiChain.o ≤ s.sum_nat_abs_coeff_le := by
  have := GaloisAction_9.polynomial_locus_norm_sum_bound s.integral_mul_sum_sub_pow_eq_zero s.bdd (GaloisAction_9.prime_matrix_mem_ideal (B := h.eval_sum_elim_eq_algebra_map_mul p))
  rw [dist_self, zero_add] at this
  exact this

theorem valuation_pairing_comparison {y : h.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    -(isi_100 (exi_148 y) * s.sum_nat_abs_coeff_le) ≤ (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y) s.field_range_le_of_ratios_generate := by
  have hc : admissible_field_set ((sum_index_at h.toExt).φ y) := (GaloisAction_9.coordinate_map_preserves_projection h.toExt y).trans hy
  exact GaloisAction_9.sum_local_tests_bound s.integral_mul_sum_sub_pow_eq_zero s.bdd hc (isi_100 (exi_148 y)) fun z hz => by
    obtain ⟨J, blo_104, hzJ⟩ := s.nonproportional_of_distinct_unit_residues z hz
    exact SubmoduleTransport.indexed_pairing_lower_bound_1 h.toExt hy (s.integral_mul_sum_sub_pow_eq_zero z hz) blo_104 hzJ

theorem compatible_residue_pairing {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel)
    (h_loc_8599 : Mri_100.compatible_ring_filtrations (h.W.F x) (h.W.F x')) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) (hn : (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0) :
    (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ (h.W.F x)) n + (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ (h.W.F x')) n ≤ 0 := by
  haveI := h.is_dense_of_hypotheses
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  obtain ⟨g, hg⟩ := exists_action_on_supported_elements (extension_finite_condition h.toExt) (I ∪ I')
  have e1 : (sum_index_at h.toExt).φ (h.W.F x) = h.W.aeval_preserves_congruence g (h.W.F x) :=
    hg _ ((supported_of_left_continuous (W := h.W) hI).mono Finset.subset_union_left)
  have e2 : (sum_index_at h.toExt).φ (h.W.F x') = h.W.aeval_preserves_congruence g (h.W.F x') :=
    hg _ ((supported_of_left_continuous (W := h.W) hI').mono Finset.subset_union_right)
  obtain ⟨n', rfl⟩ : ∃ n' : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X, n' = n := ⟨n, rfl⟩
  have hvol : (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g⁻¹ n') = 0 := by
    rw [← hn]
    exact (h.exists_universal_polynomial_system p).compact_chart_density_gluing g⁻¹ n'.pt.2
  have k := GaloisSubgroup_1.compatible_chart_kernel_bound h p ⟨I, hI⟩ ⟨I', hI'⟩ h_loc_8599 _ hvol
  have e : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g⁻¹ n') = n' := by
    rw [← (h.exists_universal_polynomial_system p).action_mul_apply_2, mul_inv_cancel, (h.exists_universal_polynomial_system p).ordered_action_one]
  have shifted_commutator_sandwich_eq_zero := h.pairing_action_invariant p g (h.W.F x) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g⁻¹ n')
  have mul_106 := h.pairing_action_invariant p g (h.W.F x') ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g⁻¹ n')
  rw [e] at shifted_commutator_sandwich_eq_zero mul_106
  rw [e1, e2, shifted_commutator_sandwich_eq_zero, mul_106]
  exact k

theorem compatible_pairing_sum_nonneg {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel)
    (h_loc_8599 : Mri_100.compatible_ring_filtrations (h.W.F x) (h.W.F x')) :
    0 ≤ (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ (h.W.F x)) s.field_range_le_of_ratios_generate +
      (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ (h.W.F x')) s.field_range_le_of_ratios_generate := by
  have key : ∀ {u : configuration_space prime_measure_index}, u.EventualResidueModel → 0 ≤ (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ (h.W.F u)) s.field_range_le_of_ratios_generate := by
    intro u hu
    have hc : admissible_field_set ((sum_index_at h.toExt).φ (h.W.F u)) :=
      (GaloisAction_9.coordinate_map_preserves_projection h.toExt _).trans (h.W.eventual_residue_invariants hu).1
    have := GaloisAction_9.sum_local_tests_bound (B := h.eval_sum_elim_eq_algebra_map_mul p) s.integral_mul_sum_sub_pow_eq_zero s.bdd hc 0
      (fun z hz => by rw [GaloisAction_9.pairing_eq_zero_of_support h.toExt hu (s.nonproportional_of_distinct_unit_residues z hz)]; simp)
    rw [zero_mul, neg_zero] at this
    exact this
  exact add_nonneg (key hx) (key hx')

end RationalShadowApproximation

end ExtendedRiemannHypothesis_1.Sub_100
