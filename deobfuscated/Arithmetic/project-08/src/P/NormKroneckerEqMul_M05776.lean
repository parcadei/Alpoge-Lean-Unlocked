module

public import P.NormKroneckerEqMul_M44995
public import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
open MetricCone Had_100 EquivariantVectorCovectorFamily PrimeMeasureBounds_5

theorem eq_of_sq_le_of_pairing_le {E : Type*} [MetricSpace E] [MetricCone E] {x y : E} (h : isi_100 x ^ 2 ≤ isi_100 y ^ 2)
    (h' : isi_100 y ^ 2 ≤ matrix_family_bilinear_form x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq_symm_integral x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
section branch_index_type
variable {X Y A A' C D T : EquivariantVectorCovectorFamily a}
theorem local_height_of_transformation_law (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i (X.f j) :=
  h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem local_height_of_theta_transformation (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i (X.h j) :=
  h.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem bilinear_form_eq_zero_of_ne_2 (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.h i) (Y.f j) = 0 := by
  rw [matrix_family_pairing_comm, h.symm.theta_pairing_eq_ite (coordinate_functional_condition i) (exponent_ne_zero_1 j)]
  simp [hij]
theorem bilinear_form_eq_zero_of_ne (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.f i) (Y.f j) = 0 := by
  have h₁ := (compatible_pair_at Y j).bilinear_form_eq_neg (local_height_of_transformation_law h j i)
  rw [matrix_family_pairing_comm, bilinear_form_eq_zero_of_ne_2 h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem scalar_frame_sum_eq (hC : ScalarRetractionFamily A D C) (hT : ScalarRetractionFamily A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := compatible_pair_at D i
  have pow_mul_unit_identity := local_height_of_transformation_law hC.1 i i
  have h_loc_6211 := local_height_of_theta_transformation hT.1 i i
  rw [f, EquivariantVectorCovectorFamily.h, hC.F (exponent_ne_zero_1 i), hT.H (coordinate_functional_condition i),
    ← o.symm.independent_sum_assoc (o.weighted_matrix_condition_add_2 pow_mul_unit_identity o.weighted_matrix_condition_self).symm h_loc_6211.symm, binary_sum_comm _ (A'.h i), ← o.independent_sum_assoc h_loc_6211 pow_mul_unit_identity,
    o.double_translate_eq_self (o.weighted_matrix_condition_add_2 h_loc_6211 pow_mul_unit_identity), binary_sum_comm]
theorem coordinate_action_family (h : ScalarRetractionFamily X Y C) (i : AdmissibleActionHom a b) : ScalarRetractionFamily (X.coordinate_le_of_le i) (Y.coordinate_le_of_le i) (C.coordinate_le_of_le i) :=
  ⟨(transformation_law_reindex_iff i).2 h.1, (congrArg i.adjoint_sub_eq_smul_imaginary_unit h.2.1).trans (map_binary_sum _ _ _ _),
    (congrArg i.adjoint_sub_eq_smul_imaginary_unit h.2.2).trans (map_binary_sum _ _ _ _)⟩
theorem coordinate_vector_pair_eq (X : EquivariantVectorCovectorFamily a) (i : AdmissibleActionHom a b) : (X.coordinate_le_of_le i).V = i.adjoint_sub_eq_smul_imaginary_unit X.V ∧ (X.coordinate_le_of_le i).V' = i.adjoint_sub_eq_smul_imaginary_unit X.V' :=
  ⟨(map_binary_sum _ _ _ _).symm, (map_binary_sum _ _ _ _).symm⟩
theorem preserves_distinguished_pair {d : EquivariantSubobjectMap a b} {X' : EquivariantVectorCovectorFamily b} (h : d.PrescribedLocalFactors X X') : d.adjoint_sub_eq_smul_imaginary_unit X.V = X'.V ∧ d.adjoint_sub_eq_smul_imaginary_unit X.V' = X'.V' := by
  have hf := fun i => h.F (exponent_ne_zero_1 i)
  have hh := fun i => h.H (coordinate_functional_condition i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap (by rw [X.residue_eq]; exact (hf 0 ▸ hf 1 ▸ X'.residue_eq).le)
  · rw [V', V', EquivariantVectorCovectorFamily.h, EquivariantVectorCovectorFamily.h, EquivariantVectorCovectorFamily.h, EquivariantVectorCovectorFamily.h, hh, hh]
    exact map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap (by rw [X.residue_identity]; exact (hh 0 ▸ hh 1 ▸ X'.residue_identity).le)
end branch_index_type

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
def tensor_subspace_condition (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring i u ∧ matrix_family_bilinear_form u ((B.frame_vanishing_and_independence δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem tensor_subspace_condition.pairing_zero_of_orthogonal (h : tensor_subspace_condition B i u) (δ) : matrix_family_bilinear_form u ((B.frame_vanishing_and_independence δ).h i) = 0 := by
  rw [(compatible_pair_at _ i).bilinear_form_eq_neg (h δ).1, (h δ).2, neg_zero]
theorem tensor_subspace_condition.box (h : tensor_subspace_condition B i u) (h' : tensor_subspace_condition B i v) : tensor_subspace_condition B i (u ⊞₂ v) := fun δ =>
  ⟨(compatible_pair_at _ i).weighted_matrix_condition_add_2 (h δ).1 (h' δ).1, by
    rw [matrix_family_pairing_comm, (compatible_pair_at _ i).pairing_add_of_complementary (h δ).1 (h' δ).1, matrix_family_pairing_comm _ u, matrix_family_pairing_comm _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem tensor_subspace_condition.smul (h : tensor_subspace_condition B i u) (t : ℝ≥0) : tensor_subspace_condition B i (t • u) := fun δ =>
  ⟨(compatible_pair_at _ i).weighted_matrix_condition_smul_2 (h δ).1 t, by rw [bilinear_form_smul_left, (h δ).2, mul_zero]⟩
theorem frame_orthogonal_of_ne (B : FundamentalIntervalMeasure X) (γ) (h : j ≠ i) : tensor_subspace_condition B i ((B.frame_vanishing_and_independence γ).f j) := fun δ =>
  ⟨local_height_of_transformation_law (B.local_sections_of_radial_contraction γ δ) i j, bilinear_form_eq_zero_of_ne (B.local_sections_of_radial_contraction γ δ) h⟩
theorem tensor_condition_of_ne (B : FundamentalIntervalMeasure X) (γ) (h : j ≠ i) : tensor_subspace_condition B i ((B.frame_vanishing_and_independence γ).h j) := fun δ =>
  ⟨local_height_of_theta_transformation (B.local_sections_of_radial_contraction γ δ) i j, bilinear_form_eq_zero_of_ne_2 (B.local_sections_of_radial_contraction γ δ) h⟩
theorem norm_orthogonal_of_ne (B : FundamentalIntervalMeasure X) (γ γ') (h : j ≠ i) : tensor_subspace_condition B i (B.norm_kronecker_eq_mul γ γ' j) :=
  (frame_orthogonal_of_ne B γ h).box (tensor_condition_of_ne B γ' h)
theorem tensor_subspace_condition.norm_kronecker_eq_mul (h : tensor_subspace_condition B i u) (γ γ') :
    Mri_100.weighted_witt_matrix_condition (B.norm_kronecker_eq_mul γ γ' i) (B.norm_kronecker_eq_mul γ' γ i) u ∧ matrix_family_bilinear_form u (B.norm_kronecker_eq_mul γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ matrix_family_bilinear_form u (B.norm_kronecker_eq_mul δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.pairing_zero_of_orthogonal δ', add_zero, FundamentalIntervalMeasure.norm_kronecker_eq_mul] using pairing_box_add_of_opposite u ((B.frame_vanishing_and_independence δ).f i) ((B.frame_vanishing_and_independence δ').h i)
  have le := (B.kronecker_pair_compatible γ γ' i).bilinear_le_adjoint_transform u
  exact ⟨(B.kronecker_pair_compatible γ γ' i).weighted_condition_of_is_compl (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem fundamental_interval_action (B : FundamentalIntervalMeasure X) (γ : galois_weight_type (p := p)) (i : ℕ) :
    (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.frame_vanishing_and_independence γ).h i = B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (coordinate_functional_condition i)
  rw [EquivariantVectorCovectorFamily.h, ← covector_eval_smul, ← hs]
  refine scalar_frame_sum_eq (D := B.frame_vanishing_and_independence (γ.bounded_sum_nat_ceil.galois_weight_pairing γ.root_enumeration_certificate_at_scale_1)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.root_enumeration_certificate_at_scale_1.1 μ ≤ γ.bounded_sum_nat_ceil.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem exists_compatible_level_action (B : FundamentalIntervalMeasure X) (γ γ') : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (B.norm_kronecker_eq_mul γ γ' 1) = B.norm_kronecker_eq_mul γ γ' 0 := by
  rw [FundamentalIntervalMeasure.norm_kronecker_eq_mul, involution_span_identity, equivariant_on_nonzero _ _ _ (exponent_ne_zero_1 1), dual_equivariant _ _ _ (coordinate_functional_condition 1), residue_transform_basis_swap,
    show _ ∘ₗ _ = _ from chart_swap_coordinate 0 1 1, Equiv.swap_apply_right, FundamentalIntervalMeasure.norm_kronecker_eq_mul]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
