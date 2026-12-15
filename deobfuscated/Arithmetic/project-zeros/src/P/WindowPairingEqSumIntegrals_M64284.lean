module

public import P.NormSumLeHomogeneousCard_M34642
public import P.MapSubSumZsmul_M48901

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
open MetricCone
variable {K : Type} [Field K] {M N : Fin_101.{0} K} {c : Fin_101.MeasurePreservingSubmoduleMap M N} {V' : N.F}

section Shift
variable {V : M.F} (h : Fin_101.CompatibleMeasureSubspaces c V V')
include h
theorem bilinear_form_adjoint_eq_neg (x : M.F) : matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x) V' = -matrix_family_bilinear_form x V := by
  linarith [(h.adj_100.filtration_split_iff _).1 (h.the_104 x), h.independent_sum_matrix_estimate x]
theorem window_pairing_eq_sum_integrals (x y : M.F) : matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ V') = matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit y) - matrix_family_bilinear_form x V := by
  rw [h.adj_100.symm.pairing_box_add_of_opposite (h.the_104 y).symm (h.the_104 x).symm, bilinear_form_adjoint_eq_neg h x]; ring
theorem prime_local_tests_eq : isi_100 V' = isi_100 V := by
  rw [(norm_pairing_dist_of_sum_eq_zero h.adj_100).1, norm_map_1]
theorem distinct_residue_profiles_orthogonal (x y : M.F) : matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') (c.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ V') =
    matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit y) - matrix_family_bilinear_form x V - matrix_family_bilinear_form y V + isi_100 V ^ 2 := by
  have o := h.adj_100.symm
  have admissible_of_bounded_matrix_tests := (h.the_104 x).symm
  have eventually_residue_span_bound := (h.the_104 y).symm
  rw [o.pairing_box_add_of_opposite eventually_residue_span_bound (o.weighted_matrix_condition_add_2 admissible_of_bounded_matrix_tests o.weighted_matrix_condition_self), matrix_family_pairing_comm _ (c.adjoint_sub_eq_smul_imaginary_unit y), o.pairing_box_add_of_opposite admissible_of_bounded_matrix_tests eventually_residue_span_bound,
    matrix_family_pairing_comm (c.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') V', o.pairing_box_add_of_opposite admissible_of_bounded_matrix_tests o.weighted_matrix_condition_self, pairing_self_eq_norm_sq, prime_local_tests_eq h,
    matrix_family_pairing_comm V' (c.adjoint_sub_eq_smul_imaginary_unit x), bilinear_form_adjoint_eq_neg h, bilinear_form_adjoint_eq_neg h, matrix_family_pairing_comm (c.adjoint_sub_eq_smul_imaginary_unit y)]; ring
theorem translated_action_identity {n n' x : M.F} (ho : Mri_100.compatible_ring_filtrations n n') (hV : Mri_100.weighted_witt_matrix_condition n n' V)
    (hx : Mri_100.weighted_witt_matrix_condition n n' x) :
    Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit n) (c.adjoint_sub_eq_smul_imaginary_unit n') ∧ Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit n) (c.adjoint_sub_eq_smul_imaginary_unit n') (c.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') := by
  obtain ⟨o, -, eventually_weighted_matrix_condition⟩ := weighted_matrix_of_compatible_pair h ho hV
  exact ⟨o, o.weighted_matrix_condition_add_2 (transport_weighted_condition_and_pairings c o hx).1 eventually_weighted_matrix_condition⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {Q : GradedOperatorExpansion a} (hQ : Q.uniform_number_field_property_2) {E B B' C : GermExpressionBound p}
  [FiniteDimensional (ZMod p) E] (h : Fin_101.CompatibleMeasureSubspaces c (norm_sum_le_homogeneous_card Q E) V') {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}
include hQ h
theorem norm_sq_eq_rank_difference_mul (le : B ≤ E) :
    isi_100 (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B) ⊞₂ V') ^ 2 = sq_le_sum_norm_pow_sq Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  rw [norm_add_sq_1, norm_map_1, prime_local_tests_eq h, quadratic_rank_identity hQ, quadratic_rank_identity hQ, bilinear_form_adjoint_eq_neg h, homogeneous_card_eq_rank_mul hQ le]
  ring
theorem adjoint_translation_comparison_1 (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    sq_le_sum_norm_pow_sq Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B) ⊞₂ V') (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B') ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have : FiniteDimensional (ZMod p) B' := finiteDimensional_of_le le'
  rw [distinct_residue_profiles_orthogonal h, quadratic_rank_identity hQ, homogeneous_card_eq_rank_mul hQ le, homogeneous_card_eq_rank_mul hQ le']
  linarith [(bilinear_form_norm_sums hQ hC hC').trans (bilinear_form_le_map c (norm_sum_le_homogeneous_card Q B) (norm_sum_le_homogeneous_card Q B'))]
theorem adjoint_sum_comparison (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B) ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have hl : exists_branched_fibers_and_pullback u ≤ B := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := homogeneous_card_eq_rank_mul hQ hl
  have h2 := homogeneous_card_eq_rank_mul hQ (hl.trans le)
  rw [norm_sum_pullback_eq hQ u0] at h1 h2; rw [window_pairing_eq_sum_integrals h]
  linarith [bilinear_form_le_map c (Q.F u) (norm_sum_le_homogeneous_card Q B)]
theorem compatible_pair_of_kernel_split (hu : u ∈ E) (hφ : φ u ≠ 0) :
    Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ LinearMap.ker φ := fun m => hφ m.2
  have u0 : u ≠ 0 := fun e => hφ (e ▸ map_zero φ)
  have hsum := filtration_sup_decomposition hQ hd
  rw [span_sup_inf_ker_eq hu hφ] at hsum
  have hdim := finrank_inf_ker_add_one (B := E) hu hφ
  have h0 := (independent_homogeneous_sum Q _).ske_100 hQ hd
  have hu1 := homogeneous_card_eq_rank_mul hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [norm_sum_pullback_eq hQ u0, finrank_span_singleton u0] at hu1
  have h_loc_7943 : matrix_family_bilinear_form (norm_sum_le_homogeneous_card Q E) (Q.F u ⊞₂ norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) =
      matrix_family_bilinear_form (norm_sum_le_homogeneous_card Q E) (Q.F u) + matrix_family_bilinear_form (norm_sum_le_homogeneous_card Q E) (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) := by
    rw [← hsum, pairing_self_eq_norm_sq, quadratic_rank_identity hQ, matrix_family_pairing_comm _ (Q.F u), hu1, matrix_family_pairing_comm (norm_sum_le_homogeneous_card Q E),
      homogeneous_card_eq_rank_mul hQ inf_le_left, hdim]; ring
  have hip : matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ))) = 0 := by
    simp only [MetricCone.matrix_family_bilinear_form, norm_map_1, h.germ_rigidity_of_local_constancy h_loc_7943]
    simpa [MetricCone.matrix_family_bilinear_form] using h0
  refine sum_eq_zero_of_pairing_le_neg_sq ?_ ?_
  · rw [← pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero, norm_sq_eq_rank_difference_mul hQ h inf_le_left,
      norm_map_1, residue_model_values_eq Q u0, hdim]; ring
  · rw [window_pairing_eq_sum_integrals h, hip, norm_map_1, residue_model_values_eq Q u0, hu1]; simp
theorem kernel_pairing_eq_zero (hu : u ∈ E) (wed_100 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) = 0 ∧
      matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (bilinear_form_nonneg Q u0 fun e : v = 0 => h₁ (e ▸ map_zero ψ)).trans
    (bilinear_form_le_map c (Q.F u) (Q.F v))
  have hb := adjoint_sum_comparison hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (compatible_pair_of_kernel_split hQ h wed_100 h₁).bilinear_le_adjoint_transform (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u))
  constructor <;> linarith
theorem adjoint_vanishing_pair (hu : u ∈ E) (wed_100 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) ⊞₂ V')
             (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂
          (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ LinearMap.ker ψ := ⟨hu, h₀⟩
  have h_diff_13 := finrank_inf_ker_add_one (B := E) hu hφ
  have h_loc_16586 := finrank_inf_ker_add_one (B := E) wed_100 h₁
  have bounded_relation_complexity_of_projection := finrank_inf_ker_add_one hu' hφ
  obtain ⟨h_arg_2114, h_loc_24435⟩ : E ⊓ LinearMap.ker φ ≤ E ∧ E ⊓ LinearMap.ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have h_le_120 : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := inf_le_left.trans h_loc_24435
  have h_loc_20448 := le_inf h_le_120 (inf_le_right : _ ≤ LinearMap.ker φ)
  have lo := adjoint_translation_comparison_1 hQ h h_arg_2114 h_loc_24435 h_loc_20448 inf_le_left
  have a1 := adjoint_translation_comparison_1 hQ h h_le_120 h_arg_2114 le_rfl h_loc_20448
  have a2 := adjoint_translation_comparison_1 hQ h h_le_120 h_loc_24435 le_rfl inf_le_left
  have n1 := norm_sq_eq_rank_difference_mul hQ h h_le_120
  have power_growth_estimate_of_le_pow := norm_sq_eq_rank_difference_mul hQ h h_arg_2114
  have polynomial_bound_by_sixth_power := norm_sq_eq_rank_difference_mul hQ h h_loc_24435
  have hs := (compatible_pair_of_kernel_split hQ h hu hφ).bilinear_le_adjoint_transform (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  have h0 := (kernel_pairing_eq_zero hQ h hu wed_100 (fun e => hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq bounded_relation_complexity_of_projection.symm, eq_sub_of_add_eq h_diff_13.symm,
    eq_sub_of_add_eq h_loc_16586.symm] at lo a1 a2 n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  rw [matrix_family_pairing_comm] at h0; rw [h0, zero_add, matrix_family_pairing_comm] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (add_of_eventual_residue_model (le_of_pow_le_pow_left₀ two_ne_zero (matrix_norm_nonneg _) ?_) ?_).symm⟩
  · rw [n1, norm_add_sq_1]; linarith
  · rw [norm_add_sq_1]; linarith

end Ari_102.PrimeLocalAnalysis.Top
