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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
namespace PrimeMeasureOperators

section projective_valuation_matrix_condition
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem bilinear_form_adjoint_defect (d : Fin_101.MeasurePreservingSubmoduleMap M N) (x y : M.F) :
    dist (d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y)) (d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ d.adjoint_sub_eq_smul_imaginary_unit y) ^ 2 ≤ 2 * (matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) - matrix_family_bilinear_form x y) := by
  have self (u v : M.F) : matrix_family_bilinear_form (u ⊞₂ v) u = isi_100 u ^ 2 + matrix_family_bilinear_form u v := by
    rw [matrix_family_bilinear_form, dist_comm, dist_add_right_1, norm_add_sq_1]; ring
  have h₁ := bilinear_form_le_map d (x ⊞₂ y) x
  have h₂ := bilinear_form_le_map d (x ⊞₂ y) y
  have h₃ := pairing_box_add_of_opposite (d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y)) (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y)
  rw [self] at h₁
  rw [binary_sum_comm x, self, binary_sum_comm y, matrix_family_pairing_comm y] at h₂
  rw [dist_sq_eq_symm_integral, norm_add_sq_1, norm_map_1, norm_map_1, norm_map_1, norm_add_sq_1]
  linarith
variable (c : CoreHypotheses M) {x x' : M.F} (hx : Mri_100.weighted_witt_matrix_condition c.z c.z' x) (hx' : Mri_100.weighted_witt_matrix_condition c.z c.z' x') (y : M.F)
include hx
theorem bilinear_form_le_adjoint : matrix_family_bilinear_form y x ≤ matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) x := by
  simpa only [core_action_fixed c hx] using bilinear_form_le_map c.siegel_value_le_of_polynomial_map y x
include hx'
theorem bilinear_difference_le_local_defect : local_derivation_defect x x' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) ≤ local_derivation_defect x x' y := by
  rw [local_derivation_defect, local_derivation_defect]; linarith [bilinear_form_le_adjoint c hx y, bilinear_form_le_adjoint c hx' y]
omit hx in
theorem pairing_le_add_local_defect (adj_100 : Mri_100.compatible_ring_filtrations x x') : matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) x ≤ matrix_family_bilinear_form y x + local_derivation_defect x x' y := by
  rw [local_derivation_defect]; linarith [bilinear_form_le_adjoint c hx' y, adj_100.bilinear_le_adjoint_transform (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y)]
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
  core_hypotheses_of_bounded_ratio c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem weighted_matrix_condition_pair (i : ℕ) (hi : i ≤ 2) : Mri_100.weighted_witt_matrix_condition c.z c.z' (X.f i) ∧ Mri_100.weighted_witt_matrix_condition c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.the_104 i (by omega)
  have swap : exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 1) = residue_elementary_transform p 1 2 := reindex_elementary_transform subsequence_embedding 0 1
  obtain ⟨hz, hz'⟩ := h.inv (residue_elementary_transform p 0 1)
  have hf := elementary_transform_swap X 1 2 1
  have hh := elementary_transform_swap_1 X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(map_weighted_matrix_condition _ _).2 (h.the_104 1 le_rfl).1, (map_weighted_matrix_condition _ _).2 (h.the_104 1 le_rfl).2⟩
theorem local_derivation_defect_le (i : ℕ) (hi : i ≤ 2) : local_derivation_defect (X.f i) (X.h i) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ≤ η :=
  (bilinear_difference_le_local_defect c (h.weighted_matrix_condition_pair i hi).1 (h.weighted_matrix_condition_pair i hi).2 _).trans (Φ.local_derivation_defect_le i hi)
theorem abs_projective_pairing_sq_le : |matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (X.f 0) + matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (X.f 1) - (p + 1) * isi_100 (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.the_104 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.the_104 1 le_rfl
  have adj_100 : Mri_100.compatible_ring_filtrations (X.f 1) (X.h 1) := X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.pairing_sum_error
  rw [abs_le]
  constructor <;> linarith [bilinear_form_le_adjoint c f₀ Φ.H₀, bilinear_form_le_adjoint c f₁ Φ.H₀, pairing_le_add_local_defect c h₀ Φ.H₀ X.adj_100,
    pairing_le_add_local_defect c h₁ Φ.H₀ adj_100, Φ.local_derivation_defect_le 0 (by omega), Φ.local_derivation_defect_le 1 (by omega)]
omit h in
theorem projective_pairing_le_add_error (s) : local_derivation_defect (X.f 0) (X.h 0) (Φ.H (projective_line_vector_1 s)) ≤ η ∧ isi_100 (Φ.H (projective_line_vector_1 s)) ≤ isi_100 X.equivariant_pairing_2 + η := by
  obtain ⟨g, hg⟩ := exists_map_basis_to_projective_vector s
  rw [← hg, ← Φ.dual_equivariant g _ (exponent_ne_zero_1 0)]
  refine ⟨?_, by rw [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← action_fixes_initial_vector X g, ← action_fixes_initial_covector X g]
  simpa only [local_derivation_defect, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1] using Φ.local_derivation_defect_le 0 (by omega)
theorem dist_core_translate_le {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.the_104 0 zero_le_one
  have box := bilinear_form_adjoint_defect c.siegel_value_le_of_polynomial_map (Φ.H (projective_line_vector_1 s)) (t • X.h 0)
  have finite_step_measure := pairing_le_add_local_defect c f₀ (Φ.H (projective_line_vector_1 s)) ((binary_sum_comm _ _).trans X.adj_100)
  have h_loc_20948 := (projective_pairing_le_add_error Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [adjoint_map_nnreal_smul, core_action_fixed c h₀, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right] at box
  rw [local_derivation_defect] at finite_step_measure h_loc_20948
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem energy_gap_le_perturbed_norm_sq (hM : M.paired_integrals_eq_diagonal = 1) : (p ^ 2 + p + 1) * (X.exists_aeval_compatible_specialization - p * isi_100 (X.f 0) ^ 2) ≤
    projective_family_weight_2 (fun s => c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (isi_100 X.equivariant_pairing_2 + η + isi_100 (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.energy_gap_le_perturbed_norm_sq
  set T := projective_family_weight_2 fun s => Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0
  set T' := projective_family_weight_2 fun s => c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s)) ⊞₂ t • X.h 0
  have mab_100 : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (projective_weight_le_transformed hM c.siegel_value_le_of_polynomial_map _).trans ((projective_weight_le_add_sum_dist _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.dist_core_translate_le Φ ht s).trans_eq (sum_projective_line_const _)
  have label (s) : isi_100 (Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0) ≤ isi_100 X.equivariant_pairing_2 + η + isi_100 (X.f 0) := by
    have := dist_translate_scaled_sum (Φ.H (projective_line_vector_1 s)) (t • X.h 0) 0 0
    rw [box_zero_eq_top, ← isi_100, ← isi_100, ← isi_100, gauss_valuation_smul, X.chart_height_eq (coordinate_functional_condition 0)] at this
    linarith [(projective_pairing_le_add_error Φ s).2, mul_le_of_le_one_left (matrix_norm_nonneg (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (isi_100 X.equivariant_pairing_2 + η + isi_100 (X.f 0)) :=
    (projective_weight_le_sum _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (sum_projective_line_const _))
  have hT : 0 ≤ T := matrix_norm_nonneg _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left mab_100 hT, sq_nonneg (T - T')]
end InvariantPairHypotheses

theorem core_transport_of_hom (c : CoreHypotheses M) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) {n n' : N.F} (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ x, Mri_100.weighted_witt_matrix_condition n n' (Fin_101.map_mem_cone_of_maps_generators φ hφ x)) (y : M.F) :
    matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ hφ y) n ≤ matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ hφ (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y)) n := by
  obtain ⟨c', hz, hz'⟩ := finite_rank_ratio_estimate c φ hφ
  rw [core_hypotheses_of_bounded_ratio c φ hφ c' hz hz']
  exact bilinear_form_le_adjoint c' (exists_common_matrix_levels c'.adj_100 hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem algebraic_function_field_comparison {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
