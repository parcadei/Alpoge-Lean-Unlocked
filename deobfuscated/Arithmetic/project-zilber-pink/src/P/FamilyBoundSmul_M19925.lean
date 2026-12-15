module
public import P.UniformizationOfPairTransform_M93284
public import P.DenMulMatrixEqOne_M29024
public import P.MeasurableBoundedOfFamilyBound_M36513
public import P.InterpolantZero_M29110
public import P.FinsetSumCharacterCongr_M50030
public import P.BoundedRatioOfSubspaceCondition_M65132

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasureEstimates_2
open com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone.PrimeMeasures_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

omit [W.IsDense] in
theorem recursive_weight_fixed {U : Set ℝ} (hUI : U ⊆ ima_100 p) : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · by_cases hμ' : μ ∈ ima_100 p
    · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_of_mem hμ', Set.indicator_of_notMem hμ]
    · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ]

theorem prime_projection_bounded {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    nonnegative_function_family_bound n (pri_103 n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [pri_103]
    split_ifs
    exacts [hm, measurable_const]
  · simp only [pri_103]
    split_ifs
    exacts [hB μ, zero_le]
  · simp only [pri_103]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp [pri_103, show ¬i < n by omega]

omit [W.IsDense] in
theorem common_trace_observable {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') :
    observable_relation L (exi_114 E₁ E₂) ∧ observable_relation L' (exi_114 E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [exi_114, Prod.mk.injEq] at h <;> simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem profile_value_smul_recursive {U : Set ℝ} (c : ℝ≥0) : prime_profile_value p (c • recursive_weight_bound U) = c * prime_profile_value p (recursive_weight_bound U) := by
  unfold prime_profile_value
  rw [← integral_const_mul]
  congr 1

theorem scaled_residue_pairing_nonneg {Δ' : Type} {Z' : characteristic_locus → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ matrix_family_bilinear_form (c • witt_lift_matrix_condition W Z') (projective_residue_weight S n b e E₁ E₂ w) := by
  have hl := (uniformization_projective_transform (p := p) hE w).1
  have hu : admissible_parameter (witt_lift_matrix_condition W Z') := (bounded_parameter_set_of_loc hZ').parameter_condition_of_local hZ'
  have h1 := pairing_box_add_of_opposite (c • witt_lift_matrix_condition W Z') (sum_filtration_increments S n b (projective_linear_combination E₁ E₂ w)) (sum_filtration_increments S n e (projective_cases E₁ E₂ w))
  have h2 := pairing_increments_nonneg S hb hl.exists_level_three_translate hu
  have h3 := pairing_increments_nonneg S he hl.snd hu
  rw [matrix_family_pairing_comm] at h2 h3
  rw [bilinear_form_smul_left, bilinear_form_smul_left] at h1
  have hc : (0 : ℝ) ≤ c := c.2
  have : 0 ≤ (c : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W Z') (sum_filtration_increments S n b (projective_linear_combination E₁ E₂ w)) +
      c * matrix_family_bilinear_form (witt_lift_matrix_condition W Z') (sum_filtration_increments S n e (projective_cases E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem frobenius_scaling_condition {M : Fin_101 (padic_matrix_set_transform p)} (u : M.F) : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u).transcendental_parameter_condition := by
  unfold TranscendentalParameter.transcendental_parameter_condition
  simp [TranscendentalParameter.specialization_relation_vanishes]

theorem residue_projection_comp_self (E : characteristic_locus → ZMod (p ^ n)) : dist_le_of_rare_residue_error p n ∘ E = E := by
  funext ω
  simp [dist_le_of_rare_residue_error]

theorem bounded_sum_filtration_increments {a : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)} (ha : nonnegative_function_family_bound n a) (hE : siegel_uniformization_1 E) :
    bou_100 E (sum_filtration_increments S n a E) := by
  have h := (filtration_sum_descends S ha le_rfl hE).1
  rwa [residue_projection_comp_self] at h

theorem bounded_projective_residue_weight_1 {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) : bou_100 (exi_114 E₁ E₂) (projective_residue_weight S n a c E₁ E₂ v) := by
  have hl := (uniformization_projective_transform (p := p) hE v).1
  have h1 : observable_relation (projective_linear_combination E₁ E₂ v) (exi_114 E₁ E₂) := by
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projective_linear_combination, h.2]
    | coe s => simp [projective_linear_combination, h.1, h.2]
  have h2 : observable_relation (projective_cases (p := p) E₁ E₂ v) (exi_114 E₁ E₂) := by
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projective_cases, h.1]
    | coe s => simp [projective_cases, h.2]
  exact (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((bounded_sum_filtration_increments S ha hl.exists_level_three_translate).mono h1) _ ((bounded_sum_filtration_increments S hc hl.snd).mono h2)

theorem disjoint_prime_block_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ}
    (hm : m < n) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {I J : Finset prime_measure_index} (hI : DependsOn (exi_114 E₁ E₂) (I : Set prime_measure_index))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    Mri_100.weighted_witt_matrix_condition (FilteredNilpotentGenerators.top W (FilteredNilpotentGenerators.extract_weighted_indices J)) (FilteredNilpotentGenerators.exi_106 W (FilteredNilpotentGenerators.extract_weighted_indices J))
      (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) := by
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  apply FilteredNilpotentGenerators.local_affine_relation
  rw [PrimeIndexedMeasures.uniform_polynomial_criterion_iff]
  exact ((bounded_projective_residue_weight_1 S hb he hE w).supported_on_of_depends_on hI).exists_common_exceptional_integer hIJ.symm

def paired_residue_condition_1 (S : DerivationEmbeddingInvariance D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : characteristic_locus → Fin M → ZMod (p ^ n)) : scalar_extension_condition_1 p W.M :=
  (N.card : ℝ≥0)⁻¹ • projective_scalar_extension N fun w =>
    projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w ⊞₂ c • witt_lift_matrix_condition W Z

theorem projective_prime_family_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (c : ℝ≥0) {I J : Finset prime_measure_index} {M : ℕ}
    {Z : characteristic_locus → Fin M → ZMod (p ^ n)} (h_arg_7135 : siegel_uniformization_1 Z) (h_loc_19782 : (FilteredNilpotentGenerators.extract_weighted_indices J).Is Z) (hI : DependsOn (exi_114 E₁ E₂) (I : Set prime_measure_index))
    (hIJ : Disjoint I J) :
    paired_residue_condition_1 S n N U m E₁ E₂ c Z = theta_scalar_extension S n N U m E₁ E₂ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • witt_lift_matrix_condition W Z) := by
  classical
  have matrix_comparison_of_local_data : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold paired_residue_condition_1 theta_scalar_extension projective_scalar_extension
  rw [← h_loc_19782.top (W := W)]
  rw [specialization_smul_sum p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) _ (FilteredNilpotentGenerators.adj_100 (FilteredNilpotentGenerators.extract_weighted_indices J))
    (fun v _ => disjoint_prime_block_estimate S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [smul_metric_cone_box, Finset.sum_const, Finset.card_map, ← TranscendentalParameter.filtration_transform_smul, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ matrix_comparison_of_local_data, one_mul]



theorem family_bound_smul_1 {f : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (hf : nonnegative_function_family_bound n f) : nonnegative_function_family_bound n (θ • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  refine ⟨fun i => (hm i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

theorem nonnegative_family_bound_add_2 {f g : ℕ → ℝ → ℝ≥0} (hf : nonnegative_function_family_bound n f) (hg : nonnegative_function_family_bound n g) : nonnegative_function_family_bound n (f + g) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hg
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  simp [hz i hi, hz' i hi]

omit [W.IsDense] in
theorem bounded_parameter_set_smul_valuation (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (int_109 : siegel_uniformization_1 Z) :
    bou_100 Z (c • witt_lift_matrix_condition W Z) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ (valuation_assignment_equivariant.exists_base_coordinates_of_galois_stable_line int_109)

theorem uniform_trace_extension (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ}
    (hm : m < n) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (c : ℝ≥0) {M : ℕ} {Z : characteristic_locus → Fin M → ZMod (p ^ n)}
    (hT : siegel_uniformization_1 (exi_114 (exi_114 E₁ E₂) Z)) (s' : OnePoint (padic_matrix_set_transform p)) :
    bou_100 (exi_114 (exi_114 E₁ E₂) Z) ((paired_residue_condition_1 S n N U m E₁ E₂ c Z).exi_113 s') := by
  classical
  have h_loc_8499 : siegel_uniformization_1 Z := (uniform_pair_iff.1 hT).2.1
  have hb := prime_projection_bound (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := prime_projection_bound (n := n) hW hU hUI (j := m) (by omega)
  have h_le_1936 : observable_relation (exi_114 E₁ E₂) (exi_114 (exi_114 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
  have h_le_5885 : observable_relation Z (exi_114 (exi_114 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
  have hl : ∀ w, bou_100 (exi_114 (exi_114 E₁ E₂) Z)
      (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w ⊞₂ c • witt_lift_matrix_condition W Z) := by
    intro w
    have h_loc_20566 := uniformization_projective_transform (p := p) hE w
    have h1 : observable_relation (projective_linear_combination E₁ E₂ w) (exi_114 (exi_114 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.fst (h_loc_20566.2.1 ω ω' (h_le_1936 ω ω' h))
    have h2 : observable_relation (projective_cases (p := p) E₁ E₂ w) (exi_114 (exi_114 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.snd (h_loc_20566.2.1 ω ω' (h_le_1936 ω ω' h))
    have f1 := ((equivariant_sum_filtration_increments S hb).eqv.exists_base_coordinates_of_galois_stable_line h_loc_20566.1.exists_level_three_translate).mono h1
    have f2 := ((equivariant_sum_filtration_increments S he).eqv.exists_base_coordinates_of_galois_stable_line h_loc_20566.1.snd).mono h2
    have map_ring_bifiltration_exp_mul_exp : bou_100 (exi_114 (exi_114 E₁ E₂) Z) (c • witt_lift_matrix_condition W Z) :=
      ((bounded_parameter_set_smul_valuation c h_loc_8499)).mono h_le_5885
    unfold projective_residue_weight scaled_pair_sum
    exact (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f1 _ f2) _ map_ring_bifiltration_exp_mul_exp
  unfold paired_residue_condition_1 projective_scalar_extension
  rw [TranscendentalParameter.polynomial_criterion_smul, finite_fiber_map_eq_modification]
  exact (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (Ari_102.Pri_101.PrimeResidueMeasure_1.finite_modification_preserves_boundedness (fun v _ => hl _) s')

theorem theta_projective_comparison (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ}
    (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {t θ : ℝ≥0}
    (h_loc_9489 : (θ : ℝ) * hi = t) {Δ : Type} {T : characteristic_locus → Δ} (hT : Loc T) (h_ne_zero_522 : observable_relation L T) (h_arg_12334 : observable_relation L' T)
    (η : scalar_extension_condition_1 p W.M) (hη : ∀ s', bou_100 T (η.exi_113 s')) :
    TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
        (θ • projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L ⊞₂
        θ • sum_filtration_increments S n (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with h_arg_3884
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have congruent_one_pow : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub congruent_one_pow, h_arg_3884, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) matrix_comparison_of_local_data
    push_cast
    linarith
  have h_monic_25 := interval_weight_sequence_bound_1 hW hU hUI hm ε
  have h_loc_19534 := scale_weight_family_bound hW hU hUI hm congruent_one_pow
  have hint : ∀ i, ∀ μ ∈ ima_100 p, scale_weight_1 U m ε i μ ≤ interval_weight_sequence U m ε i μ ∧
      interval_weight_sequence U m ε (i + 1) μ ≤ scale_weight_1 U m ε i μ := by
    intro i μ _
    simp only [interval_weight_sequence, scale_weight_1]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
  have h_le_2234 := projective_direction_relation.uniformization_of_pair_transform hE hF
  have hL : siegel_uniformization_1 L := siegel_uniformization_1.exists_level_three_translate h_le_2234
  have hL' : siegel_uniformization_1 L' := siegel_uniformization_1.snd h_le_2234
  have h_loc_10063 : Indep L L' := siegel_uniformization_1.alg_100 h_le_2234
  have h_loc_10182 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have h_loc_11788 := prime_projection_bounded (n := n) h_loc_10182 h1b
  have h_mem_2112 := family_bound_smul_1 θ h_monic_25
  have h_loc_3297 := family_bound_smul_1 θ h_loc_19534
  have h_loc_9423 := family_bound_smul_1 t h_loc_11788
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← h_loc_9489]
    have h_le_3652 := (h_arg_13891 hμ).2
    rcases le_total μ 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [h_loc_9489]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left h_le_3652 θ.2
  have hle : ∀ i, ∀ μ ∈ ima_100 p, (θ • interval_weight_sequence U m ε) i μ ≤ (t • pri_103 n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, interval_weight_sequence, pri_103]
    by_cases hμ : μ ∈ U
    · have hg : recursive_weight_bound U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : recursive_weight_bound U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : EquivariantFiltrationAssignment fun E => sum_filtration_increments S n (θ • interval_weight_sequence U m ε) E ⊞₂ sum_filtration_increments S n (t • pri_103 n (U.indicator 1)) E := by
    refine EquivariantFiltrationAssignment.mk (Eqv.box (equivariant_sum_filtration_increments S h_mem_2112).eqv (equivariant_sum_filtration_increments S h_loc_9423).eqv) fun E hE => ?_
    rw [← add_head_shift S h_mem_2112 h_loc_9423 hE]
    exact (equivariant_sum_filtration_increments S (nonnegative_family_bound_add_2 h_mem_2112 h_loc_9423)).preserved_under_nonneg_shift E hE
  rw [uniformized_line_comparison S h_monic_25 h_loc_19534 hint hE hF, smul_metric_cone_box, ← sum_filtration_increments_smul S h_monic_25 θ hL, ← sum_filtration_increments_smul S h_loc_19534 θ hL',
    ← sum_filtration_increments_smul S h_loc_11788 t hL]
  exact indep_observable_transfer η _ hT hη hL h_loc_10063 h_ne_zero_522 h_arg_12334 (equivariant_sum_filtration_increments S h_mem_2112) (equivariant_sum_filtration_increments S h_loc_9423) hxR (sum_filtration_increments_mono S h_mem_2112 h_loc_9423 hle)
    (sum_filtration_increments_mono S h_loc_9423 h_loc_9423 fun _ _ _ => le_rfl) ((equivariant_sum_filtration_increments S h_loc_3297).preserved_under_nonneg_shift L' hL') ((equivariant_sum_filtration_increments S h_loc_3297).eqv.exists_base_coordinates_of_galois_stable_line hL')

theorem theta_comparison_off_finset (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} (wed_100 : v ∉ N)
    {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset prime_measure_index} {M : ℕ}
    {Z : characteristic_locus → Fin M → ZMod (p ^ n)} (h_loc_8499 : siegel_uniformization_1 Z) (h_loc_19782 : (FilteredNilpotentGenerators.extract_weighted_indices J).Is Z)
    (hI : DependsOn (exi_114 E₁ E₂) (I : Set prime_measure_index)) (hIJ : Disjoint I J) :
    TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L) (paired_residue_condition_1 S n N U m E₁ E₂ c Z) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L) (theta_scalar_extension S n N U m E₁ E₂) := by
  classical
  have matrix_comparison_of_local_data : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := FilteredNilpotentGenerators.extract_weighted_indices J with h_arg_4920
  set x := t • sum_filtration_increments S n (pri_103 n (U.indicator 1)) L with h_arg_1444
  set ξ := theta_scalar_extension S n N U m E₁ E₂ with h_arg_10529
  have hF' : paired_residue_condition_1 S n N U m E₁ E₂ c Z = ξ ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • FilteredNilpotentGenerators.top W B) := by
    rw [projective_prime_family_estimate S hW hU hUI hm hk hE c h_loc_8499 h_loc_19782 hI hIJ, h_loc_19782.top (W := W)]
  have h_mem_1416 : ξ = paired_residue_condition_1 S n N U m E₁ E₂ c Z ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • FilteredNilpotentGenerators.exi_106 W B) := by
    have pri_108 := FilteredNilpotentGenerators.adj_100 (W := W) B
    have h_le_267 := fun w => disjoint_prime_block_estimate S hW hU hUI hm hE hI hIJ (J := J) w
    have outside_exceptional_primes : ∀ w, projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w =
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w ⊞₂ c • FilteredNilpotentGenerators.top W B) ⊞₂
          c • FilteredNilpotentGenerators.exi_106 W B := fun w =>
      ((pri_108.smul c).double_translate_eq_self (pri_108.weighted_matrix_condition_smul_1 (h_le_267 w) c)).symm
    have h_loc_17107 : ∀ w, Mri_100.weighted_witt_matrix_condition (FilteredNilpotentGenerators.exi_106 W B) (FilteredNilpotentGenerators.top W B)
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w ⊞₂ c • FilteredNilpotentGenerators.top W B) := fun w =>
      (pri_108.weighted_matrix_condition_add_2 (h_le_267 w) (pri_108.weighted_matrix_condition_smul_2 pri_108.weighted_matrix_condition_self c)).symm
    rw [h_arg_10529]
    unfold paired_residue_condition_1 theta_scalar_extension projective_scalar_extension
    rw [← h_loc_19782.top (W := W)]
    conv_lhs => rw [show (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂
        (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) = fun v =>
        (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂
          c • FilteredNilpotentGenerators.top W B) ⊞₂ (fun _ => c) v • FilteredNilpotentGenerators.exi_106 W B from funext fun v => outside_exceptional_primes _]
    rw [specialization_smul_sum p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) _ pri_108.symm (fun v _ => h_loc_17107 _) (fun _ => c)]
    rw [smul_metric_cone_box, Finset.sum_const, Finset.card_map, ← TranscendentalParameter.filtration_transform_smul, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ matrix_comparison_of_local_data, one_mul]
  have hfin : ξ.transcendental_parameter_condition := theta_scalar_extension_condition S hW hU hUI hm hk hE
  have h_exists_55 : (paired_residue_condition_1 S n N U m E₁ E₂ c Z).transcendental_parameter_condition := by
    rw [hF']
    exact hfin.box (frobenius_scaling_condition _)
  have hD := weighted_atlas_transform.TranscendentalParameter.growth_superadditive_of_sum {exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v} (fun _ => x) h_exists_55 (frobenius_scaling_condition (c • FilteredNilpotentGenerators.exi_106 W B))
  rw [← h_mem_1416] at hD
  have hD0 := weighted_atlas_transform.TranscendentalParameter.growth_superadditive_of_sum (∅ : Finset (OnePoint (padic_matrix_set_transform p))) (fun _ => x) hfin (frobenius_scaling_condition (c • FilteredNilpotentGenerators.top W B))
  rw [← hF'] at hD0
  rw [TranscendentalParameter.pairing_eq_sum_local_pairings] at hD hD0
  unfold TranscendentalParameter.PolynomialGrowthFiltration at hD hD0
  simp at hD hD0
  have h_loc_6367 : DependsOn L (I : Set prime_measure_index) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [exi_114, Prod.mk.injEq] at h2
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, h2.1, h2.2]
  have hL : siegel_uniformization_1 L := siegel_uniformization_1.exists_level_three_translate (projective_direction_relation.uniformization_of_pair_transform hE hF)
  have h_loc_10182 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := prime_projection_bounded (n := n) h_loc_10182 h1b
  have hoff : finite_prime_integrable_all_steps W J (sum_filtration_increments S n (pri_103 n (U.indicator 1)) L) :=
    ((bounded_sum_filtration_increments S hx hL).supported_on_of_depends_on h_loc_6367).exists_common_exceptional_integer hIJ.symm
  have hon : supported_on_variables J (FilteredNilpotentGenerators.exi_106 W B) := PrimeIndexedMeasures.eval_condition_iff_supported.1 (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) B).2
  have h0 : matrix_family_bilinear_form (FilteredNilpotentGenerators.exi_106 W B) (sum_filtration_increments S n (pri_103 n (U.indicator 1)) L) = 0 :=
    bilinear_form_eq_zero_of_support (FilteredNilpotentGenerators.preserved_under_nonneg_shift (W := W) B).2 hon hoff
  have hip : matrix_family_bilinear_form x (c • FilteredNilpotentGenerators.exi_106 W B) = 0 := by
    rw [h_arg_1444, matrix_family_bilinear_form_smul_right, bilinear_form_smul_left, matrix_family_pairing_comm, h0]
    simp
  linarith

end com_125.PrimeMeasureEstimates_2
