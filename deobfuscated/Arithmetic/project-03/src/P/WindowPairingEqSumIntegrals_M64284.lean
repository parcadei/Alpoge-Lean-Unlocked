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
  rw [h.adj_100.symm.pairing_box_add_of_opposite (h.the_104 y).symm (h.the_104 x).symm, bilinear_form_adjoint_eq_neg h, sub_eq_add_neg]
theorem prime_local_tests_eq : isi_100 V' = isi_100 V := (norm_pairing_dist_of_sum_eq_zero h.adj_100).1.trans (norm_map_1 c V)
theorem distinct_residue_profiles_orthogonal (x y : M.F) :
    matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') (c.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ V') = matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit y) - matrix_family_bilinear_form x V - matrix_family_bilinear_form y V + isi_100 V ^ 2 := by
  have low := h.adj_100.symm.weighted_matrix_condition_add_2 (h.the_104 x).symm h.adj_100.symm.weighted_matrix_condition_self
  rw [h.adj_100.symm.pairing_box_add_of_opposite (h.the_104 y).symm low, matrix_family_pairing_comm, window_pairing_eq_sum_integrals h, matrix_family_pairing_comm _ V', binary_sum_comm, pairing_self_add, prime_local_tests_eq h,
    matrix_family_pairing_comm V', bilinear_form_adjoint_eq_neg h, matrix_family_pairing_comm]
  ring
theorem translated_action_identity {n n' x : M.F} (ho : Mri_100.compatible_ring_filtrations n n') (hV : Mri_100.weighted_witt_matrix_condition n n' V) (hx : Mri_100.weighted_witt_matrix_condition n n' x) :
    Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit n) (c.adjoint_sub_eq_smul_imaginary_unit n') ∧ Mri_100.weighted_witt_matrix_condition (c.adjoint_sub_eq_smul_imaginary_unit n) (c.adjoint_sub_eq_smul_imaginary_unit n') (c.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ V') := by
  obtain ⟨adj_100, -, local_derivation_defect_le⟩ := weighted_matrix_of_compatible_pair h ho hV
  exact ⟨adj_100, adj_100.weighted_matrix_condition_add_2 (transport_weighted_condition_and_pairings c adj_100 hx).1 local_derivation_defect_le⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {Q : GradedOperatorExpansion a} (hQ : Q.uniform_number_field_property_2) {E B B' C : GermExpressionBound p}
  [FiniteDimensional (ZMod p) E] (h : Fin_101.CompatibleMeasureSubspaces c (norm_sum_le_homogeneous_card Q E) V') {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}
include hQ h

theorem norm_sq_eq_rank_difference_mul (le : B ≤ E) :
    isi_100 (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B) ⊞₂ V') ^ 2 = sq_le_sum_norm_pow_sq Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← pairing_self_eq_norm_sq, distinct_residue_profiles_orthogonal h, pairing_self_eq_norm_sq, norm_map_1, quadratic_rank_identity hQ, quadratic_rank_identity hQ, homogeneous_card_eq_rank_mul hQ le]
  ring
theorem adjoint_translation_comparison_1 (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    sq_le_sum_norm_pow_sq Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B) ⊞₂ V') (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [distinct_residue_profiles_orthogonal h, quadratic_rank_identity hQ, homogeneous_card_eq_rank_mul hQ le, homogeneous_card_eq_rank_mul hQ le']
  linarith [bilinear_form_norm_sums hQ hC hC', bilinear_form_le_map c (norm_sum_le_homogeneous_card Q B) (norm_sum_le_homogeneous_card Q B')]
theorem adjoint_sum_comparison (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : exists_branched_fibers_and_pullback u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [window_pairing_eq_sum_integrals h, ← norm_sum_pullback_eq hQ u0, homogeneous_card_eq_rank_mul hQ (sub.trans le), ← homogeneous_card_eq_rank_mul hQ sub]
  exact sub_nonneg.2 (bilinear_form_le_map c _ _)
theorem compatible_pair_of_kernel_split (hu : u ∈ E) (hφ : φ u ≠ 0) :
    Mri_100.compatible_ring_filtrations (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ) = norm_sum_le_homogeneous_card Q E := by rw [← filtration_sup_decomposition hQ out, span_sup_inf_ker_eq hu hφ]
  have cyclotomic_exponents_compatible : c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q E) = c.adjoint_sub_eq_smul_imaginary_unit (Q.F u) ⊞₂ c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := coe_ne_zero_of_not_mem_prime_2 out
    have sub : exists_branched_fibers_and_pullback u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine Mri_100.ultraproduct_transfer_add _ _ _ (h.germ_rigidity_of_local_constancy ?_)
    rw [sum, ← norm_sum_pullback_eq hQ u0, pairing_self_eq_norm_sq, matrix_family_pairing_comm _ (norm_sum_le_homogeneous_card Q (exists_branched_fibers_and_pullback u)), matrix_family_pairing_comm (norm_sum_le_homogeneous_card Q E), quadratic_rank_identity hQ,
      homogeneous_card_eq_rank_mul hQ sub, homogeneous_card_eq_rank_mul hQ inf_le_left, finrank_span_singleton u0, finrank_inf_ker_add_one hu hφ]
    push_cast
    ring
  rw [Mri_100.compatible_ring_filtrations, ← h.adj_100.symm.independent_sum_assoc (h.the_104 _).symm (h.the_104 _).symm, ← cyclotomic_exponents_compatible]
  exact h.adj_100
theorem kernel_pairing_eq_zero (hu : u ∈ E) (wed_100 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) = 0 ∧
      matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u)) (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (compatible_pair_of_kernel_split hQ h wed_100 h₁).bilinear_le_adjoint_transform (c.adjoint_sub_eq_smul_imaginary_unit (Q.F u))
  have h₃ := adjoint_sum_comparison hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (bilinear_form_nonneg Q u0 fun e => h₁ (by rw [e, map_zero])).trans (bilinear_form_le_map c _ (Q.F v))
  constructor <;> linarith
theorem adjoint_vanishing_pair (hu : u ∈ E) (wed_100 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := finrank_inf_ker_add_one hu hφ
  have d₂ := finrank_inf_ker_add_one wed_100 h₁
  have d₃ := finrank_inf_ker_add_one (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := adjoint_translation_comparison_1 hQ h inf_le_left inf_le_left l₁ l₂
  have le := (compatible_pair_of_kernel_split hQ h hu hφ).bilinear_le_adjoint_transform (c.adjoint_sub_eq_smul_imaginary_unit (norm_sum_le_homogeneous_card Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [matrix_family_pairing_comm, (kernel_pairing_eq_zero hQ h hu wed_100 (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, matrix_family_pairing_comm] at le
  have n₁ := norm_sq_eq_rank_difference_mul hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := norm_sq_eq_rank_difference_mul hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := norm_sq_eq_rank_difference_mul hQ h l₃
  have p₁ := adjoint_translation_comparison_1 hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := adjoint_translation_comparison_1 hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (add_of_eventual_residue_model (le_of_sq_le_sq ?_ (matrix_norm_nonneg _)) ?_).symm⟩ <;> rw [norm_add_sq_1 (_ ⊞₂ V'), zero] <;> linarith

end Ari_102.PrimeLocalAnalysis.Top
