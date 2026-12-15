module

public import P.ExistsMultipleOfEigenvalueMem_M64110
public import P.PairedIntegralsEqDiagonal_M53795
public import P.UniformBoundOfProjectiveGenerators_M33755
import P.UltraproductMapMeasurePreserving_M11313

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101.UltraproductQuotient
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → Fin_101.{u} R} {N N' : Fin_101.{u} R}
  (U : UltraproductQuotient 𝒰 M N)
open MetricCone
abbrev uniform_bound_of_projective_generators (x : ∀ i, (M i).F) : N.F := (U.submodule_ultraproduct_quotient Unit).uniform_bound_of_projective_generators x
theorem exists_group_hom_of_mul_on_points (U' : UltraproductQuotient 𝒰 M' N') (φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102)
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) : ∃ Φ : N.toint_102.Hom N'.toint_102, is_measure_preserving Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := int_102.Hom.exists_product_hom φ
  have h_loc_5560 : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (int_102.product_subobject_1 S) = U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.ten_variable_degree_induction (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := int_102.product_submodule_bijective.2 A
    obtain ⟨T, rfl⟩ := int_102.product_submodule_bijective.2 B
    rw [h_loc_5560, h_loc_5560, FiniteTypeLimits.map_family_evaluation_eq U U' h e]
  have weight_bound_of_pointwise_le : ∀ ι [Fintype ι] S, Φ.app ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (h_loc_5560 ι S)
  refine ⟨Φ, fun ι _ A => ?_, weight_bound_of_pointwise_le⟩
  obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A
  rw [weight_bound_of_pointwise_le, U'.submodule_transfer_invariant_eq, U.submodule_transfer_invariant_eq]
  exact ultrafilter_limit_congr (h.mono fun i hi => hi ι (S i))
theorem base_preserving_action_on_lattice {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, AdmissibleSubobjectAction (G i) (M i)) : ∃ b : AdmissibleSubobjectAction (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ the_104 hΦ using fun g : ∀ i, G i =>
    U.exists_group_hom_of_mul_on_points U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).action_measure_preserving (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, the_104⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A
  · simp only [hΦ, Pi.one_apply, int_102.AdmissibleSubobjectAction.one]
  · simp only [hΦ, Pi.mul_apply, int_102.AdmissibleSubobjectAction.mul]
theorem group_action_commutes_with_family_map {G : Type} [Group G] (a : ∀ i, AdmissibleSubobjectAction G (M i)) : ∃ b : AdmissibleSubobjectAction G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.base_preserving_action_on_lattice a
  ⟨b.exi_108 (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem exists_ultraproduct_submodule_map (U' : UltraproductQuotient 𝒰 M' N') (d : ∀ i, MeasurePreservingSubmoduleMap (M i) (M' i)) : ∃ D : MeasurePreservingSubmoduleMap N N',
    ∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι (S i) :=
    fun ι _ => ((U.submodule_ultraproduct_quotient ι).exists_hom_of_period_map (U'.submodule_ultraproduct_quotient ι) (fun i => (d i).transfer_invariant_valuation_predicate ι) 1 (.of_forall fun i =>
      ⟨((d i).transfer_invariant_valuation_predicate ι).mono, fun a b _ => by simp only [val_eq_ratio_multiplier, MeasurePreservingSubmoduleMap.rank_transport_eq, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A
    simp only [hF, submodule_transfer_invariant_eq, MeasurePreservingSubmoduleMap.rank_transport_eq]
  · rw [← U.class_top, hF, ← U'.class_top]
    exact congrArg _ (funext fun i => (d i).top_valuation_decomposition ι)
  · obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A
    rw [← submodule_family_map, hF, hF, ← submodule_family_map]
    exact U'.witt_list_bound_mono fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A
    rw [← matrix_map_commutes_with_family, hF, hF, ← matrix_map_commutes_with_family]
    exact U'.witt_list_bound_mono fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.surjective_quotient_comp_left A
    obtain ⟨T, rfl⟩ := U.surjective_quotient_comp_left B
    simp only [← ultralimit_sum_submodules, hF, MeasurePreservingSubmoduleMap.transfer_sum_index]
theorem valuation_rank_eq_measure {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    eta_100 (U.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι A) = eta_100 A := by simp only [U.submodule_transfer_invariant_eq, MeasurePreservingSubmoduleMap.rank_transport_eq, ultrafilter_limit_const]
def siegel_value_le_of_polynomial_map {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) : MeasurePreservingSubmoduleMap M₀ N where
  transfer_invariant_valuation_predicate ι _ := ⟨fun A => U.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι A, fun _ _ h => U.witt_list_bound_mono fun i => ((d i).transfer_invariant_valuation_predicate ι).mono h⟩
  rank_transport_eq := U.valuation_rank_eq_measure d
  top_valuation_decomposition ι _ := (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (d i).top_valuation_decomposition ι)).trans U.class_top
  map_le t A := (U.submodule_family_map t _).ge.trans (U.witt_list_bound_mono fun i => (d i).map_le t A)
  le_comap t B := (U.witt_list_bound_mono fun i => (d i).le_comap t B).trans (U.matrix_map_commutes_with_family t _).le
  transfer_sum_index A B := (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (d i).transfer_sum_index A B)).trans (U.ultralimit_sum_submodules _ _)
theorem transfer_product_apply {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.siegel_value_le_of_polynomial_map d).transfer_invariant_valuation_predicate ι A = U.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι A := rfl
theorem ultrafilter_family_apply {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (x : M₀.F) : Mri_100.ultrafilter_family_condition 𝒰 fun i => (d i).adjoint_sub_eq_smul_imaginary_unit x :=
  .ultrafilter_condition_of_eventually_eq (.of_forall fun i => (d i).adjoint_preserves_theta_level x)
theorem induced_map_apply {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (x : M₀.F) :
    (U.siegel_value_le_of_polynomial_map d).adjoint_sub_eq_smul_imaginary_unit x = U.uniform_bound_of_projective_generators fun i => (d i).adjoint_sub_eq_smul_imaginary_unit x :=
  (U.submodule_ultraproduct_quotient Unit).filtration_ultraproduct_transfer (fun i => (d i).transfer_invariant_valuation_predicate Unit) _ _ _ _ _ (fun _ => rfl) x
theorem induced_action_equivariance {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) {G : Type} [Group G] {a₀ : AdmissibleSubobjectAction G M₀}
    {a : ∀ i, AdmissibleSubobjectAction G (M i)} (h : ∀ i, (d i).is_equivariant_submodule_map a₀ (a i)) {b : AdmissibleSubobjectAction G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((a i).hom g).app ι (S i)) :
    (U.siegel_value_le_of_polynomial_map d).is_equivariant_submodule_map a₀ b := fun g ι _ A => by
  rw [transfer_product_apply, transfer_product_apply, hb]; exact congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => h i g ι A)
def induced_family_hom {M₀ : Fin_101.{u} R} (φ : ∀ i, M₀.toint_102.Hom (M i).toint_102) : M₀.toint_102.Hom N.toint_102 := U.hom.comp (int_102.Hom.product_hom φ)
theorem family_map_app {M₀ : Fin_101.{u} R} (φ : ∀ i, M₀.toint_102.Hom (M i).toint_102) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.induced_family_hom φ).app ι A = U.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι A := rfl
theorem measure_preserving_of_eventually {M₀ : Fin_101.{u} R} {φ : ∀ i, M₀.toint_102.Hom (M i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) : is_measure_preserving (U.induced_family_hom φ) := fun ι _ A => by
  rw [family_map_app, submodule_transfer_invariant_eq, ultrafilter_limit_congr (g := fun _ => eta_100 A) (h.mono fun _ e => e ι A), ultrafilter_limit_const]
theorem ultraproduct_map_compatibility (U' : UltraproductQuotient 𝒰 M' N') (d : ∀ i, MeasurePreservingSubmoduleMap (M i) (M' i)) {D : MeasurePreservingSubmoduleMap N N'}
    (hD : ∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι (S i)) {x : ∀ i, (M i).F}
    (hx : Mri_100.ultrafilter_family_condition 𝒰 x) : D.adjoint_sub_eq_smul_imaginary_unit (U.uniform_bound_of_projective_generators x) = U'.uniform_bound_of_projective_generators fun i => (d i).adjoint_sub_eq_smul_imaginary_unit (x i) :=
  (U.submodule_ultraproduct_quotient Unit).ultraproduct_valuation_compatibility (U'.submodule_ultraproduct_quotient Unit) (fun i => (d i).transfer_invariant_valuation_predicate Unit) _ _ _ _ _ (hD Unit) hx
theorem ultraproduct_action_eq_componentwise_map {G : Type} [Group G] {b : AdmissibleSubobjectAction G N} {g : G} {φ : ∀ i, (M i).toint_102.Hom (M i).toint_102}
    (h : ∀ i, is_measure_preserving (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : Mri_100.ultrafilter_family_condition 𝒰 x) : b.adjoint_sub_eq_smul_imaginary_unit g (U.uniform_bound_of_projective_generators x) = U.uniform_bound_of_projective_generators fun i => map_mem_cone_of_maps_generators (φ i) (h i Unit) (x i) :=
  (U.submodule_ultraproduct_quotient Unit).ultraproduct_valuation_compatibility (U.submodule_ultraproduct_quotient Unit) _ (fun i => h i Unit) (fun i => (φ i).app_top) _ (b.eta_100 g Unit)
    (b.hom g).app_top hb hx
end Fin_101.UltraproductQuotient

end Ari_102
