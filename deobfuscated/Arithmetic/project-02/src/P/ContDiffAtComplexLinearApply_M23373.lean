module

public import P.ExistsBoundAfterMatrixMap_M75375
import P.GeodesicFunctionalEstimate_M58993

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R]
def SubspaceDivisorData (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, int_102.GeneratedSublattice 𝒰 ι B ∧ Con_101.is_term_conditional_prod A B < ε}
theorem submodule_family_axioms_subspace_divisor_data (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleFamilyAxioms R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.SubspaceDivisorData 𝒰 ι} :=
  (submodule_closure_lift (int_102.generated_sublattice_closed_1 𝒰)).restricted_submodule_family_axioms
def subobject_family_congruence (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : int_102.{u} R :=
  int_102.reindex_bounded_family M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.SubspaceDivisorData 𝒰 ι}) (submodule_family_axioms_subspace_divisor_data M 𝒰)
theorem subobject_distance_axioms (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubobjectDistanceAxioms (subobject_family_congruence M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  lift_relation_eq_zero_of_le (submodule_closure_lift (int_102.generated_sublattice_closed_1 𝒰))
theorem subspace_relation_well_defined (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : StrictCompleteRelativeMeasure
    (RelativeSubmoduleMeasure.reindex_bounded_family (subobject_family_congruence M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (subobject_distance_axioms M 𝒰)) :=
  family_closure_of_matrix_intertwining (submodule_closure_lift (int_102.generated_sublattice_closed_1 𝒰)) fun _ _ => (Con_101.intertwining_lift_idempotent _).le
def gen (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : Fin_101.{u} R := Fin_101.reindex_bounded_family
  (RelativeSubmoduleMeasure.reindex_bounded_family (subobject_family_congruence M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (subobject_distance_axioms M 𝒰))
  (subspace_relation_well_defined M 𝒰)
def generated_measure_inclusion (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toint_102.Hom M.toint_102 where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  map_polynomial_action _ _ := rfl
  matrix_identity_2 _ _ := rfl
section Gen
variable {M : Fin_101.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem measure_preserving_ultrafilter_map : is_measure_preserving (M.generated_measure_inclusion 𝒰) := fun _ _ _ => rfl
theorem mem_divisor_data_of_generated {A : M.Sub ι} (h : int_102.GeneratedSublattice 𝒰 ι A) : A ∈ M.SubspaceDivisorData 𝒰 ι := Con_101.subset_intertwining_closure _ h
theorem range_generated_measure_inclusion : Set.range ((M.generated_measure_inclusion 𝒰).app ι) = M.SubspaceDivisorData 𝒰 ι :=
  (submodule_closure_lift (int_102.generated_sublattice_closed_1 𝒰)).range_lift_eq
private theorem generated_preimage_surjective : ∀ U ∈ 𝒰, ∃ V ∈ (M.generated_measure_inclusion 𝒰).app Unit ⁻¹' 𝒰, (M.generated_measure_inclusion 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := range_generated_measure_inclusion.ge (mem_divisor_data_of_generated (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem generated_divisor_data_eq_univ : (M.gen 𝒰).SubspaceDivisorData ((M.generated_measure_inclusion 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := range_generated_measure_inclusion.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.generated_measure_inclusion 𝒰).projective_chain_estimate generated_preimage_surjective hB
    exact ⟨B', hB', by rwa [measure_preserving_ultrafilter_map.is_term_conditional_prod] at d⟩
theorem SubspaceDivisorData.ofl_100 : Con_101.is_algebraic_of_mem_adjoin_1 (M.SubspaceDivisorData 𝒰 ι) ⊆ M.SubspaceDivisorData 𝒰 ι := (Con_101.intertwining_lift_idempotent _).le
theorem SubspaceDivisorData.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.SubspaceDivisorData 𝒱 Unit) : M.SubspaceDivisorData 𝒰 ι ⊆ M.SubspaceDivisorData 𝒱 ι := fun _ hA =>
  SubspaceDivisorData.ofl_100 fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (submodule_closure_lift (int_102.generated_sublattice_closed_1 𝒱)).separated_basis_estimate h hB, d⟩
theorem SubspaceDivisorData.cont_diff_at_complex_linear_apply {N : Fin_101.{u} R} {φ : M.toint_102.Hom N.toint_102} (hφ : is_measure_preserving φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.SubspaceDivisorData 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.SubspaceDivisorData 𝒰 ι) : φ.app ι A ∈ N.SubspaceDivisorData 𝒱 ι :=
  SubspaceDivisorData.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.exists_eventual_affine_exponent (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.is_term_conditional_prod A B).trans_lt d⟩
theorem SubspaceDivisorData.app_eq_of_eq_on_unit {N : Fin_101.{u} R} {φ ψ : M.toint_102.Hom N.toint_102} (hφ : is_measure_preserving φ) (hψ : is_measure_preserving ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.SubspaceDivisorData 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine Con_101.eq_of_rel_add_rel_eq_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have exi_200 := Con_101.symm_rel_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.is_term_conditional_prod, φ.maps_agree_on_generated_sublattice h hB, hψ.is_term_conditional_prod, Con_101.controlled_product_with_indicator_comm B] at exi_200
  linarith
theorem range_eq_stepwise_divisor_data :
    Set.range (map_mem_cone_of_maps_generators (M.generated_measure_inclusion 𝒰) (measure_preserving_ultrafilter_map Unit)) = {y | ∀ a, y.step a ∈ M.SubspaceDivisorData 𝒰 Unit} := by
  rw [← range_generated_measure_inclusion]
  exact Mri_100.range_filtration_transfer _ (measure_preserving_ultrafilter_map Unit) (M.generated_measure_inclusion 𝒰).app_top (M.generated_measure_inclusion 𝒰).app_inf
theorem AdmissibleSubobjectAction.exists_witt_coefficients_of_support_bound {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.SubspaceDivisorData 𝒰 Unit) :
    ∃ b : AdmissibleSubobjectAction G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.generated_measure_inclusion 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.generated_measure_inclusion 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toint_102.Hom (M.gen 𝒰).toint_102 := fun g =>
    (submodule_closure_lift (int_102.generated_sublattice_closed_1 𝒰)).lift ((a.hom g).comp (M.generated_measure_inclusion 𝒰)) fun _ _ A =>
      SubspaceDivisorData.cont_diff_at_complex_linear_apply (a.action_measure_preserving g) (h g) (range_generated_measure_inclusion.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.generated_measure_inclusion 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.generated_measure_inclusion 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => measure_preserving_ultrafilter_map.fin_cast_injective ?_, fun g g' ι _ A => measure_preserving_ultrafilter_map.fin_cast_injective ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← measure_preserving_ultrafilter_map, hb, a.eta_100, measure_preserving_ultrafilter_map]
end Gen
theorem exists_group_hom_of_mul_on_points {T : Type} (M N : Fin_101.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) =
      eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toint_102.Hom N.toint_102, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), eta_100 (M := N) (φ.app ι A) = eta_100 A :=
  exists_lattice_intertwining_lift hU hV h hgen
theorem measure_preserving_ext_on_family {M N : Fin_101.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData 𝒰 ι = Set.univ)
    {φ ψ : M.toint_102.Hom N.toint_102} (hφ : is_measure_preserving φ) (hψ : is_measure_preserving ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := int_102.Hom.ext fun ι _ _ => SubspaceDivisorData.app_eq_of_eq_on_unit hφ hψ h (by rw [hgen]; trivial)
theorem base_preserving_action_on_lattice {T G : Type} [Group G] [MulAction G T] (M : Fin_101.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) ((a i).elim ⊤ U)) =
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : AdmissibleSubobjectAction G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (SubspaceDivisorData.mono (Set.range_subset_iff.2 fun j =>
      mem_divisor_data_of_generated (.gen ⟨some j, rfl⟩))))
  choose φ hφ the_104 using fun g : G => exists_group_hom_of_mul_on_points M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = int_102.Hom.analytic_at_matrix_of _ := measure_preserving_ext_on_family hgen (the_104 1) (is_measure_preserving.analytic_at_matrix_of M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, int_102.Hom.identity_hom_apply])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    measure_preserving_ext_on_family hgen (the_104 _) (is_measure_preserving.comp (the_104 g') (the_104 g))
      (Set.forall_mem_range.2 fun j => by rw [int_102.Hom.hom_comp_app, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, int_102.Hom.identity_hom_apply], fun _ _ _ _ _ => by rw [mul, int_102.Hom.hom_comp_app]⟩, the_104⟩, app⟩
end Fin_101

end Ari_102
