module

public import P.WeightedChartCondition_M85788
public import P.ExistsAlgebraicallyClosedLift_M75839
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.CompareLocalMeasureProfiles_M75316
public import P.FlatConditionTranspose_M03472
public import P.UniformCriterionIffCongruent_M26108

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace exists_fixed_index_outside_finset

theorem exists_translate_dist_sq (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset prime_measure_index) :
    ∃ i ∉ L, signed_matrix_term p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => signed_matrix_term p m ι l) ⁻¹' (I : Set prime_measure_index)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (ResidueLinearAlgebra.factorial_exp_bound_inj.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem reindex_eq_self_of_depends_on_1 {Γ : Type} {h : residue_coordinate_space} {I J : Finset prime_measure_index} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : characteristic_locus → Γ} (int_109 : DependsOn Z (J : Set prime_measure_index)) : prime_power_lift_condition_reindex h Z = Z := by
  have symm := (FiniteSetMeasure.supported_action_iff.1 (FiniteCounting_2.renaming_symm hI)).1
  refine funext fun ω => int_109 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end exists_fixed_index_outside_finset

open exists_fixed_index_outside_finset in
theorem prime_congruence_condition_holds : exists_fixed_index_outside_finset := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, h_loc_23611, h_loc_22587⟩ := exists_translate_dist_sq p m ι L I
  have hd : Disjoint {signed_matrix_term p m ι i} I := Finset.disjoint_singleton_left.2 h_loc_22587
  refine ⟨i, h_loc_23611, reindex_eq_self_of_depends_on_1 hI hd (depends_on_of_index_mem (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
