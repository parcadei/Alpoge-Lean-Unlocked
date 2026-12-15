module

public import P.EtaleSolutionProductRatio_M96269
public import P.UltraproductQuotient_M97898
import P.ExistsCompleteStrictRankQuotient_M24591
import P.ProductPowSubobject_M19928

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R]
structure UltraproductQuotient {I : Type} (𝒰 : Ultrafilter I) (M : I → Fin_101.{u} R) (N : Fin_101.{u} R) where
  hom : (int_102.wei_100 fun i => (M i).toint_102).Hom N.toint_102
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  app_preserves_bound : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (int_102.wei_100 fun i => (M i).toint_102).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → eta_100 (M := N) (hom.app ι A) = exists_pointwise_ultrafilter_limit 𝒰 fun i => eta_100 (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).paired_integrals_eq_diagonal ≤ C
theorem exists_complete_valued_lattice_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (M : I → Fin_101.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).paired_integrals_eq_diagonal ≤ C) : ∃ N, Nonempty (UltraproductQuotient 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := FiniteTypeLimits.exists_complete_strict_rank_quotient 𝒰 (fun i => (M i).toRelativeSubmoduleMeasure)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have h_loc_11092 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (int_102.product_subobject_1 S)) ⊥)) := fun ι _ S => by
    simpa only [int_102.product_subobject_bot_1, φ.app_bot, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toint_102.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.app_top, ← int_102.product_subobject_top_1]
    exact le_of_tendsto (h_loc_11092 Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = int_102.product_subobject_1 S := int_102.Sub.ext fun x => (hA x).trans int_102.mem_pi_submodule_iff.symm
  exact (filter_value_eq_of_corner_bounds ((ENNReal.tendsto_toReal (rel_ne_top_of_generic_fiberwise (M := ⟨N, fin⟩) _ _)).comp (h_loc_11092 ι S))).symm
theorem exists_complete_valued_lattice_ultraproduct_1 {I : Type} (𝒰 : Ultrafilter I) (M : I → Fin_101.{u} R) (C : ℝ) (h : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) :
    ∃ N, Nonempty (UltraproductQuotient 𝒰 M N) := exists_complete_valued_lattice_ultraproduct 𝒰 M C (.of_forall h)
theorem exists_ultraproduct_measure_hom {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeSubmoduleMeasure.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteStrictRank.{u} R) (φ : (int_102.wei_100 fun i => (M i).toint_102).Hom N.toint_102), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toint_102.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (int_102.product_subobject_1 S)) (φ.app ι (int_102.product_subobject_1 T)))) :=
  let ⟨s, hs, empty⟩ := hc
  FiniteTypeLimits.exists_complete_strict_rank_quotient 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem exists_complete_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeSubmoduleMeasure.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteStrictRank.{u} R) (φ : (int_102.wei_100 fun i => (M i).toint_102).Hom N.toint_102), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toint_102.Sub ι) (A B : (int_102.wei_100 fun i => (M i).toint_102).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := exists_ultraproduct_measure_hom 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = int_102.product_subobject_1 S from int_102.Sub.ext fun x => (hA x).trans int_102.mem_pi_submodule_iff.symm,
    show B = int_102.product_subobject_1 T from int_102.Sub.ext fun x => (hB x).trans int_102.mem_pi_submodule_iff.symm]
  exact h ι S T

namespace UltraproductQuotient
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{u} R} {N : Fin_101.{u} R} (U : UltraproductQuotient 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def exists_multiple_of_eigenvalue_mem (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (int_102.product_subobject_1 S)
theorem submodule_transfer_invariant_eq (S : ∀ i, (M i).Sub ι) : eta_100 (U.exists_multiple_of_eigenvalue_mem S) = exists_pointwise_ultrafilter_limit 𝒰 fun i => eta_100 (S i) :=
  U.app_preserves_bound ι S _ fun _ => int_102.mem_pi_submodule_iff
theorem surjective_quotient_comp_left : Function.Surjective (U.exists_multiple_of_eigenvalue_mem : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp int_102.product_submodule_bijective.2
theorem class_inf (S T : ∀ i, (M i).Sub ι) : U.exists_multiple_of_eigenvalue_mem (S ⊓ T) = U.exists_multiple_of_eigenvalue_mem S ⊓ U.exists_multiple_of_eigenvalue_mem T :=
  (congrArg _ (int_102.product_subobject_inf_1 S T)).trans (U.hom.app_inf _ _)
theorem submodule_transfer_sup (S T : ∀ i, (M i).Sub ι) : U.exists_multiple_of_eigenvalue_mem (S ⊔ T) = U.exists_multiple_of_eigenvalue_mem S ⊔ U.exists_multiple_of_eigenvalue_mem T :=
  (congrArg _ (int_102.product_subobject_sup S T)).trans (U.hom.app_sup _ _)
theorem class_top : U.exists_multiple_of_eigenvalue_mem (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ int_102.product_subobject_top_1).trans U.hom.app_top
theorem closure_bot : U.exists_multiple_of_eigenvalue_mem (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ int_102.product_subobject_bot_1).trans U.hom.app_bot
theorem submodule_family_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.exists_multiple_of_eigenvalue_mem (fun i => (S i).map t) = (U.exists_multiple_of_eigenvalue_mem S).map t :=
  (congrArg _ (int_102.product_subobject_commutes_with_map t S)).trans (U.hom.map_polynomial_action _ _)
theorem matrix_map_commutes_with_family (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.exists_multiple_of_eigenvalue_mem (fun i => (S i).exi_108 t) = (U.exists_multiple_of_eigenvalue_mem S).exi_108 t :=
  (congrArg _ (int_102.product_subobject_matrix_map t S)).trans (U.hom.matrix_identity_2 _ _)
theorem ultralimit_sum_submodules (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.exists_multiple_of_eigenvalue_mem (fun i => (S i).sum_index_submodule (T i)) = (U.exists_multiple_of_eigenvalue_mem S).sum_index_submodule (U.exists_multiple_of_eigenvalue_mem T) := by
  simp only [int_102.Sub.sum_index_submodule_eq_inf, ← matrix_map_commutes_with_family, ← class_inf]; rfl
theorem ultraproduct_commutes_with_power (S : ∀ i, (M i).Sub Unit) : U.exists_multiple_of_eigenvalue_mem (fun i => (S i).pow ι) = (U.exists_multiple_of_eigenvalue_mem S).pow ι :=
  (congrArg _ (FiniteTypeLimits.product_pow_subobject S)).trans (U.hom.map_submodule_pow _)
include U in
theorem bounded_sub_succ_2 (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), Ari_102.paired_integrals_eq_diagonal ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [paired_diagonal_sub_eq]; gcongr⟩
def submodule_ultraproduct_quotient (ι : Type) [Fintype ι] : CompleteValuedLattice.UltraproductQuotient 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.exists_multiple_of_eigenvalue_mem, map_sup' := U.submodule_transfer_sup, map_inf' := U.class_inf }
  surj := U.surjective_quotient_comp_left
  matrix_parameter_pos := U.submodule_transfer_invariant_eq
  bdd := U.bounded_sub_succ_2 ι
@[simp] theorem submodule_quotient_class_eq_ultraproduct (S : ∀ i, (M i).Sub ι) : (U.submodule_ultraproduct_quotient ι).cls S = U.exists_multiple_of_eigenvalue_mem S := rfl
theorem witt_list_bound_mono : Monotone (U.exists_multiple_of_eigenvalue_mem (ι := ι)) := OrderHomClass.mono (U.submodule_ultraproduct_quotient ι).cls
theorem cls_eq_of_eventually_eq {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.exists_multiple_of_eigenvalue_mem S = U.exists_multiple_of_eigenvalue_mem T :=
  (U.submodule_ultraproduct_quotient ι).cls_eq_of_eventually_eq h
include U in
theorem tendsto_scaled_residue_pairing : Tendsto (fun i => (M i).paired_integrals_eq_diagonal) 𝒰 (𝓝 N.paired_integrals_eq_diagonal) := (U.submodule_ultraproduct_quotient Unit).tendsto_scaled_residue_pairing
end UltraproductQuotient
end Fin_101

end Ari_102
