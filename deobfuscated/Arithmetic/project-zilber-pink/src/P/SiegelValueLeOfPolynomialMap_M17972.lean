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
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → Fin_101.{u} R}
  {N N' : Fin_101.{u} R}
  (U : UltraproductQuotient 𝒰 M N)
open MetricCone
abbrev uniform_bound_of_projective_generators (x : ∀ i, (M i).F) : N.F := (U.submodule_ultraproduct_quotient Unit).uniform_bound_of_projective_generators x
private def map_derivation_eq_derivation_map (U' : UltraproductQuotient 𝒰 M' N') (φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N'.Sub ι :=
  U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι ((U.surjective_quotient_comp_left A).choose i)
private theorem map_family_equiv (U' : UltraproductQuotient 𝒰 M' N') {φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) {ι : Type} [Fintype ι] (S : ∀ i, (M i).Sub ι) :
    U.map_derivation_eq_derivation_map U' φ ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (S i) :=
  FiniteTypeLimits.map_family_evaluation_eq U U' h (U.surjective_quotient_comp_left _).choose_spec
private def eventual_measure_preserving_hom (U' : UltraproductQuotient 𝒰 M' N') {φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) : N.toint_102.Hom N'.toint_102 where
  app ι _ :=
    { toFun := U.map_derivation_eq_derivation_map U' φ ι
      map_sup' := U.surjective_quotient_comp_left.forall₂.2 fun S T => by
        simp [← U.submodule_transfer_sup, U.map_family_equiv U' h, ← U'.submodule_transfer_sup, Pi.sup_def]
      map_inf' := U.surjective_quotient_comp_left.forall₂.2 fun S T => by
        simp [← U.class_inf, U.map_family_equiv U' h, ← U'.class_inf, Pi.inf_def]
      map_top' := by simp [← U.class_top, U.map_family_equiv U' h, ← U'.class_top, Pi.top_def]
      map_bot' := by simp [← U.closure_bot, U.map_family_equiv U' h, ← U'.closure_bot, Pi.bot_def] }
  map_polynomial_action t := U.surjective_quotient_comp_left.forall.2 fun S => by
    simp [← U.submodule_family_map, U.map_family_equiv U' h, ← U'.submodule_family_map, (φ _).map_polynomial_action]
  matrix_identity_2 t := U.surjective_quotient_comp_left.forall.2 fun S => by
    simp [← U.matrix_map_commutes_with_family, U.map_family_equiv U' h, ← U'.matrix_map_commutes_with_family, (φ _).matrix_identity_2]
theorem exists_group_hom_of_mul_on_points (U' : UltraproductQuotient 𝒰 M' N') (φ : ∀ i, (M i).toint_102.Hom (M' i).toint_102)
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) : ∃ Φ : N.toint_102.Hom N'.toint_102, is_measure_preserving Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι (S i) := by
  refine ⟨U.eventual_measure_preserving_hom U' h, fun ι _ => U.surjective_quotient_comp_left.forall.2 fun S => ?_,
    fun _ _ => U.map_family_equiv U' h⟩
  simpa [eventual_measure_preserving_hom, U.map_family_equiv U' h, U.submodule_transfer_invariant_eq, U'.submodule_transfer_invariant_eq] using
    ultrafilter_limit_congr (h.mono fun i hi => hi ι (S i))
private theorem finite_action_compatibility {G : Type} [Group G] (φ : G → ∀ i, (M i).toint_102.Hom (M i).toint_102)
    (hk : ∀ g i, is_measure_preserving (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : AdmissibleSubobjectAction G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => (φ g i).app ι (S i) := by
  choose Φ h_le_98 hΦ using fun g => U.exists_group_hom_of_mul_on_points U (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, eta_100 := h_le_98
           one := fun ι _ => U.surjective_quotient_comp_left.forall.2 fun S => by simp [hΦ, h1]
           mul := fun g g' ι _ => U.surjective_quotient_comp_left.forall.2 fun S => by simp [hΦ, hm] }, hΦ⟩
theorem base_preserving_action_on_lattice {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, AdmissibleSubobjectAction (G i) (M i)) :
    ∃ b : AdmissibleSubobjectAction (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((a i).hom (g i)).app ι (S i) :=
  U.finite_action_compatibility (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).action_measure_preserving (g i))
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul (g i) (g' i) ι A)
theorem group_action_commutes_with_family_map {G : Type} [Group G] (a : ∀ i, AdmissibleSubobjectAction G (M i)) : ∃ b : AdmissibleSubobjectAction G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((a i).hom g).app ι (S i) :=
  U.finite_action_compatibility (G := G) (fun g i => (a i).hom g) (fun g i => (a i).action_measure_preserving g)
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul g g' ι A)
theorem exists_ultraproduct_submodule_map (U' : UltraproductQuotient 𝒰 M' N') (d : ∀ i, MeasurePreservingSubmoduleMap (M i) (M' i)) : ∃ D : MeasurePreservingSubmoduleMap N N',
    ∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.submodule_ultraproduct_quotient ι).exists_hom_of_period_map (U'.submodule_ultraproduct_quotient ι)
    (fun i => (d i).transfer_invariant_valuation_predicate ι) 1 (.of_forall fun i => ⟨(d i).transfer_invariant_valuation_predicate ι |>.monotone, fun A B _ => by
      simp [val_eq_ratio_multiplier, MeasurePreservingSubmoduleMap.rank_transport_eq]⟩)
  simp only [submodule_quotient_class_eq_ultraproduct] at hF
  refine ⟨⟨F, fun ι _ => U.surjective_quotient_comp_left.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.surjective_quotient_comp_left.forall.2 fun S => ?_, fun t => U.surjective_quotient_comp_left.forall.2 fun S => ?_,
    U.surjective_quotient_comp_left.forall.2 fun S => U.surjective_quotient_comp_left.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.submodule_transfer_invariant_eq, U'.submodule_transfer_invariant_eq, MeasurePreservingSubmoduleMap.rank_transport_eq]
  · simp [← U.class_top, hF, ← U'.class_top, Pi.top_def, MeasurePreservingSubmoduleMap.top_valuation_decomposition]
  · simpa [hF, ← U.submodule_family_map, ← U'.submodule_family_map] using U'.witt_list_bound_mono fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.matrix_map_commutes_with_family, ← U'.matrix_map_commutes_with_family] using U'.witt_list_bound_mono fun i => (d i).le_comap t (S i)
  · simp [← U.ultralimit_sum_submodules, hF, ← U'.ultralimit_sum_submodules, MeasurePreservingSubmoduleMap.transfer_sum_index]
theorem valuation_rank_eq_measure {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    eta_100 (U.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι A) = eta_100 A := by simp [U.submodule_transfer_invariant_eq, MeasurePreservingSubmoduleMap.rank_transport_eq]
def siegel_value_le_of_polynomial_map {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) : MeasurePreservingSubmoduleMap M₀ N where
  transfer_invariant_valuation_predicate ι _ := ⟨fun A => U.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι A,
    fun _ _ h => U.witt_list_bound_mono fun i => ((d i).transfer_invariant_valuation_predicate ι).mono h⟩
  rank_transport_eq := U.valuation_rank_eq_measure d
  top_valuation_decomposition ι _ := (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (d i).top_valuation_decomposition ι)).trans U.class_top
  map_le t A := (U.submodule_family_map t _).symm.trans_le (U.witt_list_bound_mono fun i => (d i).map_le t A)
  le_comap t B := (U.witt_list_bound_mono fun i => (d i).le_comap t B).trans_eq (U.matrix_map_commutes_with_family t _)
  transfer_sum_index A B := (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => (d i).transfer_sum_index A B)).trans (U.ultralimit_sum_submodules _ _)
theorem transfer_product_apply {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.siegel_value_le_of_polynomial_map d).transfer_invariant_valuation_predicate ι A = U.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι A := rfl
theorem ultrafilter_family_apply {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (x : M₀.F) :
    Mri_100.ultrafilter_family_condition 𝒰 fun i => (d i).adjoint_sub_eq_smul_imaginary_unit x :=
  Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (Filter.Eventually.of_forall fun i => (d i).adjoint_preserves_theta_level x)
theorem induced_map_apply {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) (x : M₀.F) :
    (U.siegel_value_le_of_polynomial_map d).adjoint_sub_eq_smul_imaginary_unit x = U.uniform_bound_of_projective_generators fun i => (d i).adjoint_sub_eq_smul_imaginary_unit x :=
  (U.submodule_ultraproduct_quotient Unit).filtration_ultraproduct_transfer _ _ _ _ _ _ (fun _ => (U.submodule_quotient_class_eq_ultraproduct _).symm) x
theorem induced_action_equivariance {M₀ : Fin_101.{u} R} (d : ∀ i, MeasurePreservingSubmoduleMap M₀ (M i)) {G : Type} [Group G] {a₀ : AdmissibleSubobjectAction G M₀}
    {a : ∀ i, AdmissibleSubobjectAction G (M i)} (h : ∀ i, (d i).is_equivariant_submodule_map a₀ (a i)) {b : AdmissibleSubobjectAction G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => ((a i).hom g).app ι (S i)) :
    (U.siegel_value_le_of_polynomial_map d).is_equivariant_submodule_map a₀ b := fun g ι _ A =>
  (congrArg U.exists_multiple_of_eigenvalue_mem (funext fun i => h i g ι A)).trans (hb g ι _).symm
def induced_family_hom {M₀ : Fin_101.{u} R} (φ : ∀ i, M₀.toint_102.Hom (M i).toint_102) : M₀.toint_102.Hom N.toint_102 :=
  U.hom.comp (int_102.Hom.product_hom φ)
theorem family_map_app {M₀ : Fin_101.{u} R} (φ : ∀ i, M₀.toint_102.Hom (M i).toint_102) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.induced_family_hom φ).app ι A = U.exists_multiple_of_eigenvalue_mem fun i => (φ i).app ι A := rfl
theorem measure_preserving_of_eventually {M₀ : Fin_101.{u} R} {φ : ∀ i, M₀.toint_102.Hom (M i).toint_102}
    (h : ∀ᶠ i in (𝒰 : Filter I), is_measure_preserving (φ i)) : is_measure_preserving (U.induced_family_hom φ) := fun ι _ A => by
  rw [family_map_app, U.submodule_transfer_invariant_eq, ultrafilter_limit_congr (g := fun _ => eta_100 A) (h.mono fun i hi => hi ι A), ultrafilter_limit_const]
theorem ultraproduct_map_compatibility (U' : UltraproductQuotient 𝒰 M' N') (d : ∀ i, MeasurePreservingSubmoduleMap (M i) (M' i)) {D : MeasurePreservingSubmoduleMap N N'}
    (hD : ∀ ι [Fintype ι] S, D.transfer_invariant_valuation_predicate ι (U.exists_multiple_of_eigenvalue_mem S) = U'.exists_multiple_of_eigenvalue_mem fun i => (d i).transfer_invariant_valuation_predicate ι (S i)) {x : ∀ i, (M i).F}
    (hx : Mri_100.ultrafilter_family_condition 𝒰 x) : D.adjoint_sub_eq_smul_imaginary_unit (U.uniform_bound_of_projective_generators x) = U'.uniform_bound_of_projective_generators fun i => (d i).adjoint_sub_eq_smul_imaginary_unit (x i) :=
  (U.submodule_ultraproduct_quotient Unit).ultraproduct_valuation_compatibility (U'.submodule_ultraproduct_quotient Unit) _ _ _ _ _ _ (fun a => by simpa using hD Unit a) hx
theorem ultraproduct_action_eq_componentwise_map {G : Type} [Group G] {b : AdmissibleSubobjectAction G N} {g : G} {φ : ∀ i, (M i).toint_102.Hom (M i).toint_102}
    (h : ∀ i, is_measure_preserving (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.exists_multiple_of_eigenvalue_mem S) = U.exists_multiple_of_eigenvalue_mem fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : Mri_100.ultrafilter_family_condition 𝒰 x) :
    b.adjoint_sub_eq_smul_imaginary_unit g (U.uniform_bound_of_projective_generators x) = U.uniform_bound_of_projective_generators fun i => map_mem_cone_of_maps_generators (φ i) (h i Unit) (x i) :=
  (U.submodule_ultraproduct_quotient Unit).ultraproduct_valuation_compatibility (U.submodule_ultraproduct_quotient Unit) _ _ _ _ (b.eta_100 g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simpa using hb a) hx
end Fin_101.UltraproductQuotient

end Ari_102
