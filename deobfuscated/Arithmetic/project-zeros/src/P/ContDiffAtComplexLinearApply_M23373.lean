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

private theorem submodule_family_closed (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) :
    int_102.SubmoduleFamilyClosure (M := M.toint_102) fun ι _ => M.SubspaceDivisorData 𝒰 ι :=
  submodule_closure_lift (int_102.generated_sublattice_closed_1 𝒰)

theorem submodule_family_axioms_subspace_divisor_data (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleFamilyAxioms R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.SubspaceDivisorData 𝒰 ι} :=
  (submodule_family_closed M 𝒰).restricted_submodule_family_axioms
def subobject_family_congruence (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : int_102.{u} R :=
  int_102.reindex_bounded_family M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.SubspaceDivisorData 𝒰 ι})
    (submodule_family_axioms_subspace_divisor_data M 𝒰)
theorem subobject_distance_axioms (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubobjectDistanceAxioms (subobject_family_congruence M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  lift_relation_eq_zero_of_le (submodule_family_closed M 𝒰)
theorem subspace_relation_well_defined (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : StrictCompleteRelativeMeasure
    (RelativeSubmoduleMeasure.reindex_bounded_family (subobject_family_congruence M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
      (subobject_distance_axioms M 𝒰)) :=
  family_closure_of_matrix_intertwining (submodule_family_closed M 𝒰) fun _ _ => (Con_101.intertwining_lift_idempotent _).subset
def gen (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) : Fin_101.{u} R := Fin_101.reindex_bounded_family
  (RelativeSubmoduleMeasure.reindex_bounded_family (subobject_family_congruence M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
    (subobject_distance_axioms M 𝒰))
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
theorem measure_preserving_ultrafilter_map : is_measure_preserving (M.generated_measure_inclusion 𝒰) := measure_preserving_of_rel_eq fun _ _ _ _ => rfl
theorem mem_divisor_data_of_generated {A : M.Sub ι} (h : int_102.GeneratedSublattice 𝒰 ι A) : A ∈ M.SubspaceDivisorData 𝒰 ι :=
  Con_101.subset_intertwining_closure _ h
theorem range_generated_measure_inclusion : Set.range ((M.generated_measure_inclusion 𝒰).app ι) = M.SubspaceDivisorData 𝒰 ι := (submodule_family_closed M 𝒰).range_lift_eq
private theorem generated_preimage_surjective :
    ∀ U ∈ 𝒰, ∃ V ∈ (M.generated_measure_inclusion 𝒰).app Unit ⁻¹' 𝒰, (M.generated_measure_inclusion 𝒰).app Unit V = U := fun _ hU =>
  let ⟨V, hV⟩ := range_generated_measure_inclusion.symm.subset (mem_divisor_data_of_generated (.gen hU))
  ⟨V, show _ ∈ 𝒰 from hV ▸ hU, hV⟩
theorem generated_divisor_data_eq_univ : (M.gen 𝒰).SubspaceDivisorData ((M.generated_measure_inclusion 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ := by
  refine Set.eq_univ_of_forall fun A ε hε => ?_
  obtain ⟨B, hB, hd⟩ := range_generated_measure_inclusion.subset ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := (M.generated_measure_inclusion 𝒰).projective_chain_estimate generated_preimage_surjective hB
  exact ⟨B', hB', by rwa [← measure_preserving_ultrafilter_map.is_term_conditional_prod]⟩
theorem SubspaceDivisorData.ofl_100 : Con_101.is_algebraic_of_mem_adjoin_1 (M.SubspaceDivisorData 𝒰 ι) ⊆ M.SubspaceDivisorData 𝒰 ι := (Con_101.intertwining_lift_idempotent _).subset

theorem SubspaceDivisorData.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.SubspaceDivisorData 𝒱 Unit) : M.SubspaceDivisorData 𝒰 ι ⊆ M.SubspaceDivisorData 𝒱 ι :=
  fun _ hA => SubspaceDivisorData.ofl_100 fun ε hε =>
    let ⟨B, hB, hd⟩ := hA ε hε; ⟨B, (submodule_family_closed M 𝒱).separated_basis_estimate h hB, hd⟩
theorem SubspaceDivisorData.cont_diff_at_complex_linear_apply {N : Fin_101.{u} R} {φ : M.toint_102.Hom N.toint_102} (hφ : is_measure_preserving φ)
    {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.SubspaceDivisorData 𝒱 Unit) {A : M.Sub ι}
    (hA : A ∈ M.SubspaceDivisorData 𝒰 ι) : φ.app ι A ∈ N.SubspaceDivisorData 𝒱 ι := by
  refine SubspaceDivisorData.ofl_100 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hA ε hε
  exact ⟨_, (submodule_family_closed N 𝒱).separated_basis_estimate (Set.image_subset_iff.2 h)
    (φ.exists_eventual_affine_exponent (𝒱 := φ.app Unit '' 𝒰) (fun U hU => .gen ⟨U, hU, rfl⟩) hB), by rwa [hφ.is_term_conditional_prod]⟩
theorem SubspaceDivisorData.app_eq_of_eq_on_unit {N : Fin_101.{u} R} {φ ψ : M.toint_102.Hom N.toint_102} (hφ : is_measure_preserving φ) (hψ : is_measure_preserving ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.SubspaceDivisorData 𝒰 ι) :
    φ.app ι A = ψ.app ι A := by
  refine Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have := Con_101.symm_rel_triangle (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.is_term_conditional_prod, φ.maps_agree_on_generated_sublattice h hB, hψ.is_term_conditional_prod, Con_101.controlled_product_with_indicator_comm B A] at this
  linarith
theorem range_eq_stepwise_divisor_data :
    Set.range (map_mem_cone_of_maps_generators (M.generated_measure_inclusion 𝒰) (measure_preserving_ultrafilter_map Unit)) = {y | ∀ a, y.step a ∈ M.SubspaceDivisorData 𝒰 Unit} := by
  have hk : is_measure_preserving (M.generated_measure_inclusion 𝒰) := measure_preserving_ultrafilter_map
  ext y
  refine ⟨by rintro ⟨x, rfl⟩ a; exact range_generated_measure_inclusion.subset ⟨_, rfl⟩, fun hy => ?_⟩
  let s : ℝ → (M.gen 𝒰).Sub Unit := fun a =>
    ⟨(y.step a).1, (int_102.SubmoduleFamilyClosure.valuation_base_change_of_order_one (C := fun ι _ => M.SubspaceDivisorData 𝒰 ι) (y.step a)).2 (hy a)⟩
  have wed_100 : ∀ a, val (s a) = val (y.step a) := fun a => by
    rw [val_eq_ratio_multiplier, val_eq_ratio_multiplier, ← hk Unit (s a)]; rfl
  refine ⟨Mri_100.reindex_bounded_family s
    { anti := fun a b hab => hk.valuation_le_iff_inv_mul_mem_comap.1 (y.anti hab)
      left := fun a => hk.fin_cast_injective (by simp only [hk.map_indexed_infimum]; exact y.left a)
      top := hk.fin_cast_injective (by rw [hk.app_finite_sup, int_102.Hom.app_top]; exact y.top)
      bot := hk.fin_cast_injective (by rw [hk.map_indexed_infimum, int_102.Hom.app_bot]; exact y.bot)
      integrable_of_antitone := by simpa only [wed_100] using y.integrable_of_antitone
      integral_difference_integrable := by simpa only [wed_100, weight_integral_eq_double_sum, hk.paired_integrals_eq_diagonal] using y.integral_difference_integrable }, rfl⟩
theorem AdmissibleSubobjectAction.exists_witt_coefficients_of_support_bound {G : Type} [Group G] (a : AdmissibleSubobjectAction G M)
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.SubspaceDivisorData 𝒰 Unit) :
    ∃ b : AdmissibleSubobjectAction G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.generated_measure_inclusion 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.generated_measure_inclusion 𝒰).app ι A) := by
  have hk : is_measure_preserving (M.generated_measure_inclusion 𝒰) := measure_preserving_ultrafilter_map
  let φ : G → (M.gen 𝒰).toint_102.Hom (M.gen 𝒰).toint_102 := fun g =>
    (submodule_family_closed M 𝒰).lift ((a.hom g).comp (M.generated_measure_inclusion 𝒰)) fun ι _ A =>
      SubspaceDivisorData.cont_diff_at_complex_linear_apply (a.action_measure_preserving g) (h g) (range_generated_measure_inclusion.subset ⟨A, rfl⟩)
  have hφ : ∀ g ι [Fintype ι] A,
      (M.generated_measure_inclusion 𝒰).app ι ((φ g).app ι A) = (a.hom g).app ι ((M.generated_measure_inclusion 𝒰).app ι A) :=
    fun _ _ _ _ => rfl
  exact ⟨⟨⟨φ, fun ι _ A => hk.fin_cast_injective (by rw [hφ, a.one]),
    fun g g' ι _ A => hk.fin_cast_injective (by rw [hφ, a.mul, hφ, hφ])⟩,
    fun g ι _ A => by rw [← hk ι ((φ g).app ι A), hφ, a.eta_100, hk]⟩, hφ⟩
end Gen
theorem exists_group_hom_of_mul_on_points {T : Type} (M N : Fin_101.{u} R) (U : Option T → M.Sub Unit)
    (V : Option T → N.Sub Unit) (hU : U none = ⊤) (hV : V none = ⊤)
    (hgen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) =
      eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toint_102.Hom N.toint_102, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), eta_100 (M := N) (φ.app ι A) = eta_100 A :=
  exists_lattice_intertwining_lift hU hV h hgen
theorem measure_preserving_ext_on_family {M N : Fin_101.{u} R} {𝒰 : Set (M.Sub Unit)}
    (hgen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData 𝒰 ι = Set.univ)
    {φ ψ : M.toint_102.Hom N.toint_102} (hφ : is_measure_preserving φ) (hψ : is_measure_preserving ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) : φ = ψ :=
  int_102.Hom.ext fun ι _ A => SubspaceDivisorData.app_eq_of_eq_on_unit hφ hψ h (by rw [hgen]; exact Set.mem_univ A)
theorem base_preserving_action_on_lattice {T G : Type} [Group G] [MulAction G T] (M : Fin_101.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) ((a i).elim ⊤ U)) =
      eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : AdmissibleSubobjectAction G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have h_loc_18392 : ∀ (ι : Type) [Fintype ι],
      M.SubspaceDivisorData (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.univ_subset_iff.1 <| hgen ι ▸
      SubspaceDivisorData.mono (by rintro _ ⟨j, rfl⟩; exact mem_divisor_data_of_generated (.gen ⟨some j, rfl⟩))
  choose φ h_loc_11616 h_loc_8339 using fun g : G =>
    exists_group_hom_of_mul_on_points M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j)) rfl rfl h_loc_18392
      (h g)
  have hU : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => h_loc_11616 g (some j)
  have e1 : φ 1 = int_102.Hom.analytic_at_matrix_of M.toint_102 := measure_preserving_ext_on_family hgen (h_loc_8339 1) (is_measure_preserving.analytic_at_matrix_of M)
    (by rintro _ ⟨j, rfl⟩; rw [hU, one_smul, int_102.Hom.identity_hom_apply])
  have em : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    measure_preserving_ext_on_family hgen (h_loc_8339 _) (is_measure_preserving.comp (h_loc_8339 g') (h_loc_8339 g))
      (by rintro _ ⟨j, rfl⟩; rw [hU, int_102.Hom.hom_comp_app, hU, hU, mul_smul])
  exact ⟨⟨⟨φ, fun ι _ A => by rw [e1, int_102.Hom.identity_hom_apply], fun g g' ι _ A => by
    rw [em, int_102.Hom.hom_comp_app]⟩, h_loc_8339⟩, hU⟩
end Fin_101

end Ari_102
