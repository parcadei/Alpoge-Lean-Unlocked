module

public import P.TransferInvariantValuationPredicate_M24813
import P.ExistsFieldExtensionOfIntegral_M21307
import P.EventuallyFiltrationSuccEq_M62723
import P.LocalSqErrorCutoffEstimate_M96896
import P.DifferentialCoverTransform_M35010

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R] {M N : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open MetricCone
namespace MeasurePreservingSubmoduleMap
variable (d : MeasurePreservingSubmoduleMap M N)
@[simp] theorem step_eq_1 (x : M.F) (a : ℝ) : (d.adjoint_sub_eq_smul_imaginary_unit x).step a = d.transfer_invariant_valuation_predicate Unit (x.step a) := rfl
include d in
theorem paired_integrals_eq_diagonal : N.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal := by rw [Fin_101.paired_integrals_eq_diagonal, ← d.top_valuation_decomposition, d.rank_transport_eq, Fin_101.paired_integrals_eq_diagonal]
theorem valuation_transfer_bot : d.transfer_invariant_valuation_predicate ι ⊥ = ⊥ := Mri_100.map_bot_eq_bot _ (d.rank_transport_eq ι)
theorem transfer_valuation_map [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.transfer_invariant_valuation_predicate κ (A.map t) = (d.transfer_invariant_valuation_predicate ι A).map t := MeasuredSubspaces_1.transfer_valuation_map d h' A
theorem transfer_weighted_product {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.transfer_invariant_valuation_predicate (ι × J) (int_102.Sub.wei_100 A) = int_102.Sub.wei_100 fun j => d.transfer_invariant_valuation_predicate ι (A j) := MeasuredSubspaces_1.transfer_weighted_product d A
theorem action_map_lipschitz : LipschitzWith 1 d.adjoint_sub_eq_smul_imaginary_unit := Mri_100.lipschitz_with_one_pullback _ (d.rank_transport_eq Unit) (d.top_valuation_decomposition Unit)
theorem bilinear_le_adjoint_transform (x y : M.F) : matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) := (Mri_100.pairing_le_and_norm_eq _ _ _ x y).1
theorem integral_test_invariant_2 (x : M.F) : isi_100 (d.adjoint_sub_eq_smul_imaginary_unit x) = isi_100 x := (Mri_100.pairing_le_and_norm_eq _ _ _ x x).2
theorem adjoint_preserves_theta_level (x : M.F) : (d.adjoint_sub_eq_smul_imaginary_unit x).exists_computable_theta_level = x.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ x
theorem projection_coloring_unit_invariant (x : M.F) : (d.adjoint_sub_eq_smul_imaginary_unit x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ x
theorem action_smul (t : ℝ≥0) (x : M.F) : d.adjoint_sub_eq_smul_imaginary_unit (t • x) = t • d.adjoint_sub_eq_smul_imaginary_unit x := Mri_100.filtration_map_smul_1 _ _ _ t x
theorem adjoint_difference_zero : d.adjoint_sub_eq_smul_imaginary_unit 0 = 0 := Mri_100.order_transfer_zero _ _ _
theorem shadow_map_add_pair {x y : M.F} (h : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form x y) : d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ d.adjoint_sub_eq_smul_imaginary_unit y :=
  Mri_100.transfer_cone_add _ _ _ x y h
theorem compatible_pair_of_sections {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (e : dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') = dist x x') :
    Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') := h.ultraproduct_order_hom_transfer _ _ _ e
end MeasurePreservingSubmoduleMap

namespace DescendingFiltration
variable (C : M.DescendingFiltration)
theorem witt_level_representation_bound (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem filtration_inf_compatibility (S T : M.Sub ι) : eta_100 (C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι T) =
    ∑ j, eta_100 (interval_subspace_map (C.witt_level_representation_bound j) ι S ⊓ interval_subspace_map (C.witt_level_representation_bound j) ι T) := MeasuredSubspaces_1.filtration_inf_compatibility C S T
theorem interval_product_eq_filtration : ∃ φ : (Fin_101.wei_100 fun j => M.interval_rank_measure _ _ (C.witt_level_representation_bound j)).toint_102.Hom C.transfer_invariant_valuation_predicate.toint_102, is_measure_preserving φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (int_102.product_subobject_1 fun j => interval_subspace_map (C.witt_level_representation_bound j) ι S) = C.filtration_subspace_map ι S :=
  MeasuredSubspaces_1.interval_product_eq_filtration C
theorem base_preserving_action_on_lattice {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : AdmissibleSubobjectAction G C.transfer_invariant_valuation_predicate, C.siegel_value_le_of_polynomial_map.is_equivariant_submodule_map a b ∧
      ∀ g ι [Fintype ι] S, CompleteStrictRank.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteStrictRank.lift S) :=
  MeasuredSubspaces_1.base_preserving_action_on_lattice C a h
theorem filtration_maps_compatible {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hc : ∀ j, Mri_100.filtration_pair_compatible_1 n n' (C.c j)) :
    Mri_100.compatible_ring_filtrations (C.filtration_map_preserves_condition n) (C.filtration_map_preserves_condition n') := MeasuredSubspaces_1.filtration_maps_compatible C h hc
end DescendingFiltration

section h_arg_1136
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem interval_map_step (x : M.F) (c : ℝ) : (interval_rank_projection h x).step c = interval_subspace_map h Unit (x.step c) := rfl
theorem interval_subspace_surjective : Function.Surjective (interval_subspace_map h ι) := fun T => ⟨_, FiniteMatrices_1.interval_subspace_map_lift T⟩
theorem interval_subspace_map_le_iff_1 {S T : M.Sub ι} :
    interval_subspace_map h ι S ≤ interval_subspace_map h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← FiniteMatrices_1.valuation_algebra_map_le_one_of_mem, FiniteMatrices_1.lift_quotient_eq_inf_sup, FiniteMatrices_1.lift_quotient_eq_inf_sup, sup_le_iff, and_iff_left le_sup_right]
theorem interval_subspace_map_inf_1 {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    interval_subspace_map h ι (S ⊓ T) = interval_subspace_map h ι S ⊓ interval_subspace_map h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (int_102.Sub.span_insert_one_pow_mono h)
  refine FiniteMatrices_1.submodule_extension_injective ?_
  rw [FiniteMatrices_1.map_inf_of_injective, FiniteMatrices_1.lift_quotient_eq_inf_sup, FiniteMatrices_1.lift_quotient_eq_inf_sup, FiniteMatrices_1.lift_quotient_eq_inf_sup, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem interval_subspace_map_sup {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    interval_subspace_map h ι (S ⊔ T) = interval_subspace_map h ι S ⊔ interval_subspace_map h ι T := by
  refine FiniteMatrices_1.submodule_extension_injective ?_
  rw [FiniteMatrices_1.transfer_sup_1, FiniteMatrices_1.lift_quotient_eq_inf_sup, FiniteMatrices_1.lift_quotient_eq_inf_sup, FiniteMatrices_1.lift_quotient_eq_inf_sup, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem interval_subspace_map_matrix_le (t : Matrix κ ι R) (S : M.Sub ι) : (interval_subspace_map h ι S).map t ≤ interval_subspace_map h κ (S.map t) := by
  rw [← FiniteMatrices_1.valuation_algebra_map_le_one_of_mem, FiniteMatrices_1.map_submodule_eq_sup_of_surjective, FiniteMatrices_1.lift_quotient_eq_inf_sup, FiniteMatrices_1.lift_quotient_eq_inf_sup]
  exact sup_le (FiniteMatrices_1.map_inf_sup_le t S a b) le_sup_right
theorem interval_map_commutes (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    interval_subspace_map h κ (S.map t) = (interval_subspace_map h ι S).map t := by
  refine le_antisymm ?_ (interval_subspace_map_matrix_le h t S)
  rw [← FiniteMatrices_1.valuation_algebra_map_le_one_of_mem, FiniteMatrices_1.map_submodule_eq_sup_of_surjective, FiniteMatrices_1.lift_quotient_eq_inf_sup, FiniteMatrices_1.lift_quotient_eq_inf_sup, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (int_102.Sub.map_monomial_1 t le_sup_left)) _
theorem interval_map_pair_identity (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    Mri_100.theta_add_two_smul (interval_rank_projection h x) (interval_rank_projection h y) = Mri_100.theta_add_two_smul (Mri_100.exists_residue_specialization b a x) (Mri_100.exists_residue_specialization b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [FiniteMatrices_1.induced_map_eq_ultraproduct_map, FiniteMatrices_1.induced_map_eq_ultraproduct_map]
  exact Mri_100.pairing_transfer_transfer _ _ _ (FiniteMatrices_1.interval_subobject_order_iso h).map_inf _ _
theorem interval_map_lipschitz : LipschitzWith 1 (interval_rank_projection h) :=
  .mk_one fun x y => (Mri_100.dist_transfer_le_sqrt_mul (interval_subspace_map h Unit) 1 _ _ _ x y).trans_eq (by simp)
end h_arg_1136
end Fin_101

end Ari_102
