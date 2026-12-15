module

public import P.SiegelValueLeOfPolynomialMap_M17972
import P.DistAddRight_M67763
import P.AdjointRelationOfTraceSqEq_M81617

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R]
open MetricCone
theorem ultraproduct_valuation_transfer (M : Fin_101.{u} R) (V : M.F) {G : Type} [Group G] (a : AdmissibleSubobjectAction G M)
    (hV : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g V = V) : ∃ (C : ℕ → M.DescendingFiltration) (𝒰 : Ultrafilter ℕ) (N : Fin_101.{u} R)
      (U : UltraproductQuotient 𝒰 (fun i => (C i).transfer_invariant_valuation_predicate) N) (V' : N.F) (b : AdmissibleSubobjectAction G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      CompatibleMeasureSubspaces (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map) V V' ∧ (U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).is_equivariant_submodule_map a b ∧
      (∀ g, b.adjoint_sub_eq_smul_imaginary_unit g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Mri_100.filtration_pair_compatible_1 (submodule_filtration ι ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).adjoint_sub_eq_smul_imaginary_unit V)) (submodule_filtration ι V')
        ((U.siegel_value_le_of_polynomial_map fun i => (C i).siegel_value_le_of_polynomial_map).transfer_invariant_valuation_predicate ι S) := product_quotient_valuation_transfer M V a hV
theorem UltraproductQuotient.adjoint_pair_comparison {M N : Fin_101.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → Fin_101.{u} R}
    (U : UltraproductQuotient 𝒰 P N) (d : ∀ i, MeasurePreservingSubmoduleMap M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), Mri_100.compatible_ring_filtrations ((d i).adjoint_sub_eq_smul_imaginary_unit n) ((d i).adjoint_sub_eq_smul_imaginary_unit n')) :
    Mri_100.compatible_ring_filtrations ((U.siegel_value_le_of_polynomial_map d).adjoint_sub_eq_smul_imaginary_unit n) ((U.siegel_value_le_of_polynomial_map d).adjoint_sub_eq_smul_imaginary_unit n') := by
  rw [Mri_100.compatible_ring_filtrations, U.induced_map_apply, U.induced_map_apply, ← ((U.submodule_ultraproduct_quotient Unit).ultralimit_pair_add (UltraproductQuotient.ultrafilter_family_apply d n) (UltraproductQuotient.ultrafilter_family_apply d n')).2,
    (U.submodule_ultraproduct_quotient Unit).filter_value_congr (y := fun _ => Mri_100.const 0) h, ((U.submodule_ultraproduct_quotient Unit).filtration_map_preserves_constants 0).2, Mri_100.zero_eq_mk_zero]
theorem exists_equivariant_subspace_map (M : Fin_101.{u} R) (V : M.F) {G : Type} [Group G] (a : AdmissibleSubobjectAction G M)
    (hV : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit g V = V) : ∃ (N : Fin_101.{u} R) (d : MeasurePreservingSubmoduleMap M N) (V' : N.F) (b : AdmissibleSubobjectAction G N),
      CompatibleMeasureSubspaces d V V' ∧ d.is_equivariant_submodule_map a b ∧ (∀ g, b.adjoint_sub_eq_smul_imaginary_unit g V' = V') ∧
      (∀ n n' : M.F, Mri_100.compatible_ring_filtrations n n' → Mri_100.weighted_witt_matrix_condition n n' V → Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit n) (d.adjoint_sub_eq_smul_imaginary_unit n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Mri_100.filtration_pair_compatible_1 (submodule_filtration ι (d.adjoint_sub_eq_smul_imaginary_unit V)) (submodule_filtration ι V') (d.transfer_invariant_valuation_predicate ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := ultraproduct_valuation_transfer M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.adjoint_pair_comparison _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).filtration_maps_compatible h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.compatible_pair_lattice_closure.2.1, h.compatible_pair_lattice_closure.1, hk t]
def AdmissibleSubobjectAction.triv (G : Type) [Group G] (M : Fin_101.{u} R) : AdmissibleSubobjectAction G M :=
  ⟨⟨fun _ => int_102.Hom.analytic_at_matrix_of _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem exists_compatible_measure_subspaces (M : Fin_101.{u} R) (V : M.F) :
    ∃ (N : Fin_101.{u} R) (d : MeasurePreservingSubmoduleMap M N) (V' : N.F), CompatibleMeasureSubspaces d V V' :=
  let ⟨N, d, V', _, h, _⟩ := exists_equivariant_subspace_map M V (AdmissibleSubobjectAction.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace CompatibleMeasureSubspaces
variable {M N : Fin_101.{u} R} {d : MeasurePreservingSubmoduleMap M N} {V : M.F} {V' : N.F} (h : CompatibleMeasureSubspaces d V V')
include h
theorem adjoint_combination (x : M.F) (t : ℝ≥0) : d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ t • V) = d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ t • d.adjoint_sub_eq_smul_imaginary_unit V := by
  rw [d.shadow_map_add_pair, d.action_smul]
  rw [d.action_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h.independent_sum_matrix_estimate]
theorem dist_eq_inf_common_translates (x y : M.F) : dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_dist_translate_at_top V x y)
theorem germ_rigidity_of_local_constancy {x y : M.F} (e : matrix_family_bilinear_form V (x ⊞₂ y) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V y) : dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_add_right_2 (by simp only [bilinear_form_smul_left, e, mul_add])
  simp only [h.dist_eq_inf_common_translates, flat, ciInf_const]
end CompatibleMeasureSubspaces
theorem DescendingFiltration.germ_rigidity_of_local_constancy {M : Fin_101.{u} R} (C : M.DescendingFiltration) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : matrix_family_bilinear_form V (x ⊞₂ y) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V y) :
    matrix_family_bilinear_form (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) = matrix_family_bilinear_form x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_add_right_2 (by simp only [bilinear_form_smul_left, e, mul_add])
  have ge := C.translated_dist_le hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) (C.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) = dist x y :=
    le_antisymm (by simpa using C.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul x y) ge
  rw [← C.induced_map_apply, ← C.induced_map_apply, matrix_family_bilinear_form, matrix_family_bilinear_form, eq, C.siegel_value_le_of_polynomial_map.integral_test_invariant_2, C.siegel_value_le_of_polynomial_map.integral_test_invariant_2]
theorem dist_common_ray_translation {M : Fin_101.{u} R} {V x y : M.F} (e : matrix_family_bilinear_form V (x ⊞₂ y) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  dist_add_right_2 (by simp only [bilinear_form_smul_left, e, mul_add])
end Fin_101

end Ari_102
