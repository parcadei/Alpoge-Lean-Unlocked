module

public import P.CardOnePointTriple_M16222
public import P.HomogeneousZeroOfLinearTests_M27065

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
namespace PrimeMeasureOperators
section projective_valuation_matrix_condition
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem bilinear_form_adjoint_defect (d : Fin_101.MeasurePreservingSubmoduleMap M N) (x y : M.F) :
    dist (d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y)) (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ d.adjoint_sub_eq_smul_imaginary_unit y) ^ 2 ≤ 2 * (matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) - matrix_family_bilinear_form x y) := by
  simp only [dist_sq_eq_symm_integral, Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2, norm_add_sq_1]
  linarith [pairing_box_add_of_opposite (d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y)) (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y), d.bilinear_le_adjoint_transform (x ⊞₂ y) x, d.bilinear_le_adjoint_transform (x ⊞₂ y) y,
    pairing_box_add_of_opposite x x y, pairing_box_add_of_opposite y x y, pairing_self_eq_norm_sq x, pairing_self_eq_norm_sq y, matrix_family_pairing_comm x (x ⊞₂ y), matrix_family_pairing_comm y (x ⊞₂ y),
    matrix_family_pairing_comm x y]
variable (c : CoreHypotheses M) {x x' : M.F} (hx : Mri_100.weighted_witt_matrix_condition c.z c.z' x) (hx' : Mri_100.weighted_witt_matrix_condition c.z c.z' x')
  (y : M.F)
include hx
theorem bilinear_form_le_adjoint : matrix_family_bilinear_form y x ≤ matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) x := by
  simpa only [core_action_fixed c hx] using c.siegel_value_le_of_polynomial_map.bilinear_le_adjoint_transform y x
include hx'
theorem bilinear_difference_le_local_defect : local_derivation_defect x x' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) ≤ local_derivation_defect x x' y := by
  unfold local_derivation_defect; linarith [bilinear_form_le_adjoint c hx y, bilinear_form_le_adjoint c hx' y]
omit hx in
theorem pairing_le_add_local_defect (adj_100 : Mri_100.compatible_ring_filtrations x x') : matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) x ≤ matrix_family_bilinear_form y x + local_derivation_defect x x' y := by
  unfold local_derivation_defect; linarith [bilinear_form_le_adjoint c hx' y, bilinear_add_nonpos_of_sum_zero adj_100 (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y)]
end projective_valuation_matrix_condition
structure InvariantPairHypotheses (X : EquivariantVectorCovectorFamily a) (c : CoreHypotheses M) : Prop where
  inv : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z = c.z ∧ a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z' = c.z'
  the_104 : ∀ i ≤ 1, Mri_100.weighted_witt_matrix_condition c.z c.z' (X.f i) ∧ Mri_100.weighted_witt_matrix_condition c.z c.z' (X.h i)
namespace InvariantPairHypotheses
variable {X : EquivariantVectorCovectorFamily a} {c : CoreHypotheses M} (h : InvariantPairHypotheses X c) {η : ℝ} (Φ : EquivariantFiltrationFamily X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem action_commutes_with_core (g : residue_linear_subgroup p) (y : M.F) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) = c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) y) :=
  core_hypotheses_of_bounded_ratio c (a.hom _) (a.eta_100 _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem weighted_matrix_condition_pair (i : ℕ) (hi : i ≤ 2) :
    Mri_100.weighted_witt_matrix_condition c.z c.z' (X.f i) ∧ Mri_100.weighted_witt_matrix_condition c.z c.z' (X.h i) := by
  interval_cases i
  · exact h.the_104 0 (by norm_num)
  · exact h.the_104 1 le_rfl
  have hz := h.inv (residue_elementary_transform p 0 1)
  rw [reindex_elementary_transform, subsequence_embedding_eq_succ, subsequence_embedding_eq_succ] at hz
  have k := h.the_104 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← elementary_transform_swap, ← elementary_transform_swap_1, ← hz.1, ← hz.2]
  exact ⟨(map_weighted_matrix_condition _ _).2 k.1, (map_weighted_matrix_condition _ _).2 k.2⟩
theorem local_derivation_defect_le (i : ℕ) (hi : i ≤ 2) : local_derivation_defect (X.f i) (X.h i) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ≤ η :=
  (bilinear_difference_le_local_defect c (h.weighted_matrix_condition_pair i hi).1 (h.weighted_matrix_condition_pair i hi).2 Φ.H₀).trans (Φ.local_derivation_defect_le i hi)
theorem abs_projective_pairing_sq_le :
    |matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (X.f 0) + matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (X.f 1) - (p + 1) * isi_100 (X.f 0) ^ 2| ≤
      3 * η := by
  have com_109 := h.the_104 0 (by norm_num)
  have shifted_commutator_sandwich_eq_zero := h.the_104 1 le_rfl
  have def_101 : Mri_100.compatible_ring_filtrations (X.f 1) (X.h 1) := by
    rw [← Equiv.swap_apply_left 0 1, ← elementary_transform_swap, ← elementary_transform_swap_1]
    exact (compatible_pair_map_iff _ _).2 X.adj_100
  have := abs_le.1 Φ.pairing_sum_error; rw [abs_le]
  constructor <;> linarith [bilinear_form_le_adjoint c com_109.1 Φ.H₀, bilinear_form_le_adjoint c shifted_commutator_sandwich_eq_zero.1 Φ.H₀,
    pairing_le_add_local_defect c com_109.2 Φ.H₀ X.adj_100, pairing_le_add_local_defect c shifted_commutator_sandwich_eq_zero.2 Φ.H₀ def_101, Φ.local_derivation_defect_le 0 (by norm_num),
    Φ.local_derivation_defect_le 1 (by norm_num), (abs_nonneg _).trans Φ.pairing_sum_error]
omit h in
theorem projective_pairing_le_add_error (s) :
    local_derivation_defect (X.f 0) (X.h 0) (Φ.H (projective_line_vector_1 s)) ≤ η ∧ isi_100 (Φ.H (projective_line_vector_1 s)) ≤ isi_100 X.equivariant_pairing_2 + η := by
  obtain ⟨g, hg⟩ := exists_map_basis_to_projective_vector s
  rw [← hg, ← Φ.dual_equivariant g _ (exponent_ne_zero_1 0)]
  have e : ∀ u w, matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) u) (a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) w) = matrix_family_bilinear_form u w :=
    fun u w => map_preserves_bilinear_form_1 _ _ u w
  have n : isi_100 (a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) Φ.H₀) = isi_100 Φ.H₀ := map_preserves_integral_test _ _ _
  refine ⟨?_, n ▸ by linarith [(abs_le.1 Φ.norm).2]⟩
  conv_lhs => rw [← action_fixes_initial_vector X g, ← action_fixes_initial_covector X g]
  simpa only [local_derivation_defect, e] using Φ.local_derivation_defect_le 0 (by norm_num)
theorem dist_core_translate_le {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have com_109 := h.the_104 0 (by norm_num)
  have key := bilinear_form_adjoint_defect c.siegel_value_le_of_polynomial_map (Φ.H (projective_line_vector_1 s)) (t • X.h 0)
  rw [Fin_101.MeasurePreservingSubmoduleMap.action_smul, core_action_fixed c com_109.2, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right] at key
  have up := pairing_le_add_local_defect c com_109.1 (Φ.H (projective_line_vector_1 s)) ((binary_sum_comm _ _).trans X.adj_100)
  have hd := (projective_pairing_le_add_error Φ s).1
  unfold local_derivation_defect at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (bilinear_form_le_adjoint c com_109.2 (Φ.H (projective_line_vector_1 s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem energy_gap_le_perturbed_norm_sq (hM : M.paired_integrals_eq_diagonal = 1) : (p ^ 2 + p + 1) * (X.exists_aeval_compatible_specialization - p * isi_100 (X.f 0) ^ 2) ≤
    projective_family_weight_2 (fun s => c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (isi_100 X.equivariant_pairing_2 + η + isi_100 (X.f 0)))) := by
  have hP := Φ.energy_gap_le_perturbed_norm_sq
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have box_mono : ∀ u v : M.F, isi_100 (u ⊞₂ v) ≤ isi_100 u + isi_100 v := fun u v => by
    simpa only [isi_100, box_zero_eq_top] using dist_translate_scaled_sum u v 0 0
  have nb : ∀ s, isi_100 (Φ.H (projective_line_vector_1 s)) + isi_100 (t • X.h 0) ≤ isi_100 X.equivariant_pairing_2 + η + isi_100 (X.f 0) :=
    fun s => by
    rw [gauss_valuation_smul, (norm_pairing_dist_of_sum_eq_zero X.adj_100).1]
    nlinarith [(projective_pairing_le_add_error Φ s).2, matrix_norm_nonneg (X.f 0), (show (t : ℝ) ≤ 1 from ht)]
  set F := fun s => Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0
  set G := fun s => c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s)) ⊞₂ t • X.h 0
  have hA := (projective_weight_le_transformed hM c.siegel_value_le_of_polynomial_map F).trans ((projective_weight_le_add_sum_dist _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ => dist_core_translate_le h Φ ht s).trans
      (sum_projective_line_const _).le)))
  have hAC := (projective_weight_le_sum F).trans ((Finset.sum_le_sum fun s _ => (box_mono _ _).trans (nb s)).trans
    (sum_projective_line_const _).le)
  have hBC := (projective_weight_le_sum G).trans ((Finset.sum_le_sum fun s _ => (box_mono _ _).trans
    (by rw [Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2]; exact nb s)).trans (sum_projective_line_const _).le)
  have h_ne_zero_861 : 0 ≤ projective_family_weight_2 F := matrix_norm_nonneg _
  have hB0 : 0 ≤ projective_family_weight_2 G := matrix_norm_nonneg _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg h_ne_zero_861 hB0), mul_le_mul_of_nonneg_left hAC hδ,
    mul_le_mul_of_nonneg_left hBC hδ]
end InvariantPairHypotheses
theorem core_transport_of_hom (c : CoreHypotheses M) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) {n n' : N.F}
    (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ x, Mri_100.weighted_witt_matrix_condition n n' (Fin_101.map_mem_cone_of_maps_generators φ hφ x)) (y : M.F) :
    matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ hφ y) n ≤ matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ hφ (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y)) n := by
  obtain ⟨c', hz, hz'⟩ := finite_rank_ratio_estimate c φ hφ
  rw [core_hypotheses_of_bounded_ratio c φ hφ c' hz hz' y]
  exact bilinear_form_le_adjoint c' (exists_common_matrix_levels c'.adj_100 hn (by rw [hz]; exact hk c.z)
    (by rw [hz']; exact hk c.z')).1 _
theorem algebraic_function_field_comparison {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε := by
  have : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using hE.tendsto 0
  exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hε))
end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
