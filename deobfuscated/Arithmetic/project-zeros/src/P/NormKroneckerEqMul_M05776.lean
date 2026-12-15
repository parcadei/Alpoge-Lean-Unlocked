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
    (h' : isi_100 y ^ 2 ≤ matrix_family_bilinear_form x y) : x = y := by
  rw [matrix_family_bilinear_form] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
  {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
section branch_index_type
variable {X Y A A' C D T : EquivariantVectorCovectorFamily a}
private theorem equivariant_pair_compatible (X : EquivariantVectorCovectorFamily a) (i : ℕ) : Mri_100.compatible_ring_filtrations (X.f i) (X.h i) :=
  X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)
theorem local_height_of_transformation_law (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i (X.f j) :=
  h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem local_height_of_theta_transformation (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i (X.h j) :=
  h.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem bilinear_form_eq_zero_of_ne_2 (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.h i) (Y.f j) = 0 := by
  rw [matrix_family_pairing_comm, h.symm.theta_pairing_eq_ite (coordinate_functional_condition i) (exponent_ne_zero_1 j)]; simp [hij]
theorem bilinear_form_eq_zero_of_ne (h : theta_transformation_law X Y) {i j : ℕ} (hij : i ≠ j) : matrix_family_bilinear_form (X.f i) (Y.f j) = 0 := by
  simpa [h.theta_pairing_eq_ite (coordinate_functional_condition j) (exponent_ne_zero_1 i), hij.symm] using
    ((equivariant_pair_compatible Y j).filtration_split_iff _).1 (local_height_of_transformation_law h j i)
theorem scalar_frame_sum_eq (hC : ScalarRetractionFamily A D C) (hT : ScalarRetractionFamily A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := equivariant_pair_compatible D i
  rw [show C.f i = _ from hC.F (exponent_ne_zero_1 i), show T.h i = _ from hT.H (coordinate_functional_condition i)]
  have hx := local_height_of_transformation_law hC.1 i i
  have hy := local_height_of_theta_transformation hT.1 i i
  rw [← o.symm.independent_sum_assoc (o.weighted_matrix_condition_add_2 hx o.weighted_matrix_condition_self).symm hy.symm, binary_sum_comm (A.f i ⊞₂ D.f i),
    ← o.independent_sum_assoc hy hx, o.double_translate_eq_self (o.weighted_matrix_condition_add_2 hy hx), binary_sum_comm]
theorem coordinate_action_family (h : ScalarRetractionFamily X Y C) (i : AdmissibleActionHom a b) : ScalarRetractionFamily (X.coordinate_le_of_le i) (Y.coordinate_le_of_le i) (C.coordinate_le_of_le i) :=
  ⟨(transformation_law_reindex_iff i).2 h.1, (congrArg i.adjoint_sub_eq_smul_imaginary_unit h.2.1).trans (map_binary_sum i.hom (i.eta_100 Unit) _ _),
    (congrArg i.adjoint_sub_eq_smul_imaginary_unit h.2.2).trans (map_binary_sum i.hom (i.eta_100 Unit) _ _)⟩
theorem coordinate_vector_pair_eq (X : EquivariantVectorCovectorFamily a) (i : AdmissibleActionHom a b) :
    (X.coordinate_le_of_le i).V = i.adjoint_sub_eq_smul_imaginary_unit X.V ∧ (X.coordinate_le_of_le i).V' = i.adjoint_sub_eq_smul_imaginary_unit X.V' :=
  ⟨(map_binary_sum i.hom (i.eta_100 Unit) _ _).symm, (map_binary_sum i.hom (i.eta_100 Unit) _ _).symm⟩
theorem preserves_distinguished_pair {d : EquivariantSubobjectMap a b} {X' : EquivariantVectorCovectorFamily b} (h : d.PrescribedLocalFactors X X') :
    d.adjoint_sub_eq_smul_imaginary_unit X.V = X'.V ∧ d.adjoint_sub_eq_smul_imaginary_unit X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.adjoint_sub_eq_smul_imaginary_unit (X.f 1) := h.F (exponent_ne_zero_1 1)
  have h₁ : X'.h 1 = d.adjoint_sub_eq_smul_imaginary_unit (X.h 1) := h.H (coordinate_functional_condition 1)
  exact ⟨(map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap ((congrArg₂ matrix_family_bilinear_form h.1 f₁).symm.trans
    (X'.residue_eq.trans X.residue_eq.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (map_sum_of_pairing_le d.toMeasurePreservingSubmoduleMap ((congrArg₂ matrix_family_bilinear_form h.2 h₁).symm.trans
    (X'.residue_identity.trans X.residue_identity.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end branch_index_type

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantVectorCovectorFamily a}
  (B : FundamentalIntervalMeasure X)
def tensor_subspace_condition (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring i u ∧ matrix_family_bilinear_form u ((B.frame_vanishing_and_independence δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem tensor_subspace_condition.pairing_zero_of_orthogonal (h : tensor_subspace_condition B i u) (δ) : matrix_family_bilinear_form u ((B.frame_vanishing_and_independence δ).h i) = 0 := by
  rw [(equivariant_pair_compatible (B.frame_vanishing_and_independence δ) i).bilinear_form_eq_neg (h δ).1, (h δ).2, neg_zero]
theorem tensor_subspace_condition.box (h : tensor_subspace_condition B i u) (h' : tensor_subspace_condition B i v) : tensor_subspace_condition B i (u ⊞₂ v) := fun δ => by
  have o := equivariant_pair_compatible (B.frame_vanishing_and_independence δ) i
  refine ⟨o.weighted_matrix_condition_add_2 (h δ).1 (h' δ).1, ?_⟩
  rw [matrix_family_pairing_comm, o.pairing_add_of_complementary (h δ).1 (h' δ).1, matrix_family_pairing_comm, (h δ).2, matrix_family_pairing_comm, (h' δ).2, add_zero]
theorem tensor_subspace_condition.smul (h : tensor_subspace_condition B i u) (t : ℝ≥0) : tensor_subspace_condition B i (t • u) := fun δ =>
  ⟨(equivariant_pair_compatible (B.frame_vanishing_and_independence δ) i).weighted_matrix_condition_smul_2 (h δ).1 t, by rw [bilinear_form_smul_left, (h δ).2, mul_zero]⟩
theorem frame_orthogonal_of_ne (B : FundamentalIntervalMeasure X) (γ) (h : j ≠ i) : tensor_subspace_condition B i ((B.frame_vanishing_and_independence γ).f j) := fun δ =>
  ⟨local_height_of_transformation_law (B.local_sections_of_radial_contraction γ δ) i j, bilinear_form_eq_zero_of_ne (B.local_sections_of_radial_contraction γ δ) h⟩
theorem tensor_condition_of_ne (B : FundamentalIntervalMeasure X) (γ) (h : j ≠ i) : tensor_subspace_condition B i ((B.frame_vanishing_and_independence γ).h j) := fun δ =>
  ⟨local_height_of_theta_transformation (B.local_sections_of_radial_contraction γ δ) i j, bilinear_form_eq_zero_of_ne_2 (B.local_sections_of_radial_contraction γ δ) h⟩
theorem norm_orthogonal_of_ne (B : FundamentalIntervalMeasure X) (γ γ') (h : j ≠ i) : tensor_subspace_condition B i (B.norm_kronecker_eq_mul γ γ' j) :=
  (frame_orthogonal_of_ne B γ h).box (tensor_condition_of_ne B γ' h)
theorem tensor_subspace_condition.norm_kronecker_eq_mul (h : tensor_subspace_condition B i u) (γ γ') :
    Mri_100.weighted_witt_matrix_condition (B.norm_kronecker_eq_mul γ γ' i) (B.norm_kronecker_eq_mul γ' γ i) u ∧ matrix_family_bilinear_form u (B.norm_kronecker_eq_mul γ γ' i) = 0 := by
  have o' := (equivariant_pair_compatible (B.frame_vanishing_and_independence γ') i).symm
  have k₁ := (local_height_of_transformation_law (B.local_sections_of_radial_contraction γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.norm_kronecker_eq_mul, binary_sum_comm ((B.frame_vanishing_and_independence γ').f i)]
    exact o'.weighted_matrix_condition_add (equivariant_pair_compatible _ i) k₁ (local_height_of_theta_transformation (B.local_sections_of_radial_contraction γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [FundamentalIntervalMeasure.norm_kronecker_eq_mul, o'.pairing_box_add_of_opposite k₁ (h γ').1.symm, (h γ).2, h.pairing_zero_of_orthogonal, add_zero]
theorem fundamental_interval_action (B : FundamentalIntervalMeasure X) (γ : galois_weight_type (p := p)) (i : ℕ) :
    (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.frame_vanishing_and_independence γ).h i = B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel i := by
  have hC := B.add γ.root_enumeration_certificate_at_scale_1 (γ.bounded_sum_nat_ceil.galois_weight_pairing γ.root_enumeration_certificate_at_scale_1) γ.bounded_sum_nat_ceil fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.galois_weight_kernel (γ.bounded_sum_nat_ceil.galois_weight_pairing γ.root_enumeration_certificate_at_scale_1) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← covector_eval_smul, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (coordinate_functional_condition i), scalar_frame_sum_eq hC hT i]
  rfl
theorem exists_compatible_level_action (B : FundamentalIntervalMeasure X) (γ γ') :
    a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (B.norm_kronecker_eq_mul γ γ' 1) = B.norm_kronecker_eq_mul γ γ' 0 := by
  have hf : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) ((B.frame_vanishing_and_independence γ).f 1) = (B.frame_vanishing_and_independence γ).f 0 := by
    rw [(B.frame_vanishing_and_independence γ).equivariant_on_nonzero _ _ (exponent_ne_zero_1 1), residue_transform_basis_swap, Equiv.swap_apply_right]
  have hh : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) ((B.frame_vanishing_and_independence γ').h 1) = (B.frame_vanishing_and_independence γ').h 0 :=
    ((B.frame_vanishing_and_independence γ').dual_equivariant _ _ (coordinate_functional_condition 1)).trans
      (congrArg _ ((chart_swap_coordinate 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [FundamentalIntervalMeasure.norm_kronecker_eq_mul, FundamentalIntervalMeasure.norm_kronecker_eq_mul, involution_span_identity, hf, hh]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
