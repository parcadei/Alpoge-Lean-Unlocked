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
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      eta_100 (M := N) (hom.app ι A) = exists_pointwise_ultrafilter_limit 𝒰 fun i => eta_100 (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).paired_integrals_eq_diagonal ≤ C

private theorem eq_product_of_mem_iff {I ι : Type} {M : I → int_102.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (int_102.wei_100 M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = int_102.product_subobject_1 S :=
  int_102.Sub.ext fun x => by rw [h, int_102.mem_pi_submodule_iff]

theorem exists_complete_valued_lattice_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (M : I → Fin_101.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).paired_integrals_eq_diagonal ≤ C) : ∃ N, Nonempty (UltraproductQuotient 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := FiniteTypeLimits.exists_complete_strict_rank_quotient 𝒰 (fun i => (M i).toRelativeSubmoduleMeasure)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.toint_102.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [int_102.product_subobject_top_1, int_102.product_subobject_bot_1, int_102.Hom.app_top, int_102.Hom.app_bot] at key
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key ?_)
    exact h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal hi)
  let N' : Fin_101.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, app_preserves_bound := fun ι _ S A hA => ?_, bdd := ⟨C, h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [int_102.product_subobject_bot_1, int_102.Hom.app_bot, ← eq_product_of_mem_iff hA] at key
  exact (filter_value_eq_of_corner_bounds ((ENNReal.tendsto_toReal (rel_ne_top_of_generic_fiberwise (M := N') _ _)).comp key)).symm

theorem exists_complete_valued_lattice_ultraproduct_1 {I : Type} (𝒰 : Ultrafilter I) (M : I → Fin_101.{u} R) (C : ℝ)
    (h : ∀ i, (M i).paired_integrals_eq_diagonal ≤ C) :
    ∃ N, Nonempty (UltraproductQuotient 𝒰 M N) :=
  exists_complete_valued_lattice_ultraproduct 𝒰 M C (Filter.Eventually.of_forall h)

theorem exists_ultraproduct_measure_hom {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeSubmoduleMeasure.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteStrictRank.{u} R) (φ : (int_102.wei_100 fun i => (M i).toint_102).Hom N.toint_102),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toint_102.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (int_102.product_subobject_1 S)) (φ.app ι (int_102.product_subobject_1 T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact FiniteTypeLimits.exists_complete_strict_rank_quotient 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

theorem exists_complete_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeSubmoduleMeasure.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteStrictRank.{u} R) (φ : (int_102.wei_100 fun i => (M i).toint_102).Hom N.toint_102),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toint_102.Sub ι) (A B : (int_102.wei_100 fun i => (M i).toint_102).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := exists_ultraproduct_measure_hom 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => eq_product_of_mem_iff hA ▸ eq_product_of_mem_iff hB ▸ hlim ι S T⟩

namespace UltraproductQuotient
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → Fin_101.{u} R} {N : Fin_101.{u} R} (U : UltraproductQuotient 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def exists_multiple_of_eigenvalue_mem (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (int_102.product_subobject_1 S)
theorem submodule_transfer_invariant_eq (S : ∀ i, (M i).Sub ι) : eta_100 (U.exists_multiple_of_eigenvalue_mem S) = exists_pointwise_ultrafilter_limit 𝒰 fun i => eta_100 (S i) :=
  U.app_preserves_bound ι S _ fun _ => int_102.mem_pi_submodule_iff
theorem surjective_quotient_comp_left : Function.Surjective (U.exists_multiple_of_eigenvalue_mem : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨int_102.weighted_product_component A, by rw [exists_multiple_of_eigenvalue_mem, int_102.recover_submodule]⟩
theorem class_inf (S T : ∀ i, (M i).Sub ι) : U.exists_multiple_of_eigenvalue_mem (S ⊓ T) = U.exists_multiple_of_eigenvalue_mem S ⊓ U.exists_multiple_of_eigenvalue_mem T := by
  rw [exists_multiple_of_eigenvalue_mem, int_102.product_subobject_inf_1, int_102.Hom.app_inf]; rfl
theorem submodule_transfer_sup (S T : ∀ i, (M i).Sub ι) : U.exists_multiple_of_eigenvalue_mem (S ⊔ T) = U.exists_multiple_of_eigenvalue_mem S ⊔ U.exists_multiple_of_eigenvalue_mem T := by
  rw [exists_multiple_of_eigenvalue_mem, int_102.product_subobject_sup, int_102.Hom.app_sup]; rfl
theorem class_top : U.exists_multiple_of_eigenvalue_mem (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [exists_multiple_of_eigenvalue_mem, int_102.product_subobject_top_1, int_102.Hom.app_top]
theorem closure_bot : U.exists_multiple_of_eigenvalue_mem (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [exists_multiple_of_eigenvalue_mem, int_102.product_subobject_bot_1, int_102.Hom.app_bot]
theorem submodule_family_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.exists_multiple_of_eigenvalue_mem (fun i => (S i).map t) = (U.exists_multiple_of_eigenvalue_mem S).map t := by
  rw [exists_multiple_of_eigenvalue_mem, exists_multiple_of_eigenvalue_mem, int_102.product_subobject_commutes_with_map, U.hom.map_polynomial_action]
theorem matrix_map_commutes_with_family (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.exists_multiple_of_eigenvalue_mem (fun i => (S i).exi_108 t) = (U.exists_multiple_of_eigenvalue_mem S).exi_108 t := by
  rw [exists_multiple_of_eigenvalue_mem, exists_multiple_of_eigenvalue_mem, int_102.product_subobject_matrix_map, U.hom.matrix_identity_2]
theorem ultralimit_sum_submodules (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.exists_multiple_of_eigenvalue_mem (fun i => (S i).sum_index_submodule (T i)) = (U.exists_multiple_of_eigenvalue_mem S).sum_index_submodule (U.exists_multiple_of_eigenvalue_mem T) := by
  rw [exists_multiple_of_eigenvalue_mem, exists_multiple_of_eigenvalue_mem, exists_multiple_of_eigenvalue_mem, ← int_102.Hom.map_sum_index_submodule]
  exact congrArg _ (int_102.Sub.ext fun x => by simp only [int_102.mem_pi_submodule_iff, int_102.Sub.mem_sum_index_submodule_iff, forall_and])
theorem ultraproduct_commutes_with_power (S : ∀ i, (M i).Sub Unit) : U.exists_multiple_of_eigenvalue_mem (fun i => (S i).pow ι) = (U.exists_multiple_of_eigenvalue_mem S).pow ι := by
  rw [exists_multiple_of_eigenvalue_mem, exists_multiple_of_eigenvalue_mem, FiniteTypeLimits.product_pow_subobject, int_102.Hom.map_submodule_pow]
include U in
theorem bounded_sub_succ_2 (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), Ari_102.paired_integrals_eq_diagonal ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [paired_diagonal_sub_eq]; gcongr⟩
def submodule_ultraproduct_quotient (ι : Type) [Fintype ι] : CompleteValuedLattice.UltraproductQuotient 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.exists_multiple_of_eigenvalue_mem, map_sup' := U.submodule_transfer_sup, map_inf' := U.class_inf }
  surj := U.surjective_quotient_comp_left
  matrix_parameter_pos := fun a => (val_eq_ratio_multiplier _).trans (U.submodule_transfer_invariant_eq a)
  bdd := U.bounded_sub_succ_2 ι
@[simp] theorem submodule_quotient_class_eq_ultraproduct (S : ∀ i, (M i).Sub ι) : (U.submodule_ultraproduct_quotient ι).cls S = U.exists_multiple_of_eigenvalue_mem S := rfl
theorem witt_list_bound_mono : Monotone (U.exists_multiple_of_eigenvalue_mem (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (int_102.product_subobject_le_iff.2 h)
theorem cls_eq_of_eventually_eq {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.exists_multiple_of_eigenvalue_mem S = U.exists_multiple_of_eigenvalue_mem T :=
  (U.submodule_ultraproduct_quotient ι).cls_eq_of_eventually_eq h
include U in
theorem tendsto_scaled_residue_pairing : Tendsto (fun i => (M i).paired_integrals_eq_diagonal) 𝒰 (𝓝 N.paired_integrals_eq_diagonal) := by
  simpa only [weight_integral_eq_double_sum] using (U.submodule_ultraproduct_quotient Unit).tendsto_scaled_residue_pairing
end UltraproductQuotient
end Fin_101

end Ari_102
