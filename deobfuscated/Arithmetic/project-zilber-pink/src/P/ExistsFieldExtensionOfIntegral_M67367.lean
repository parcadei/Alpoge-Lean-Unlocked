module

public import P.TransferInvariantValuationPredicate_M24813
public import P.EvalSumElimEqAlgebraMapMul_M31633

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousMatrixOperators
open int_102 int_102.Sub FiniteMatrices_1
variable {M : CompleteStrictRank.{0} ℚ} {A B : M.toint_102.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def exists_field_extension_of_integral (T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) : M.toint_102.Sub ι := (up ι).symm (CompleteStrictRank.lift T)

def relative_differential_annulus_bound (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] :
    M.toint_102.Sub ι →o (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι where
  toFun S := CompleteStrictRank.exists_residue_specialization h hfin (up ι S)
  monotone' _ _ l := CompleteStrictRank.residue_specialization_mono ((up ι).monotone l)

theorem lift_extension_eq_rank_lift (T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) : up ι (exists_field_extension_of_integral T) = CompleteStrictRank.lift T :=
  (up ι).apply_symm_apply _

theorem submodule_extension_injective :
    Function.Injective (exists_field_extension_of_integral : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι → M.toint_102.Sub ι) :=
  (up ι).symm.injective.comp CompleteStrictRank.linear_disjointness_of_preserves_independence

theorem map_inf_of_injective (S T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) : exists_field_extension_of_integral (S ⊓ T) = exists_field_extension_of_integral S ⊓ exists_field_extension_of_integral T := by
  rw [exists_field_extension_of_integral, CompleteStrictRank.sum_infinite_places_comap, OrderIso.map_inf]; rfl

theorem transfer_sup_1 (S T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) : exists_field_extension_of_integral (S ⊔ T) = exists_field_extension_of_integral S ⊔ exists_field_extension_of_integral T := by
  rw [exists_field_extension_of_integral, CompleteStrictRank.lift_sup_1, OrderIso.map_sup]; rfl

theorem transfer_top : exists_field_extension_of_integral (⊤ : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CompleteStrictRank.exists_uniform_witt_bound, pow_le_next_growth])

theorem extension_eq_minor_family : exists_field_extension_of_integral (⊥ : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CompleteStrictRank.lift_bot_1, pow_le_next_growth])

theorem map_submodule_eq_sup_of_surjective (t : Matrix κ ι ℚ) (S : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) :
    exists_field_extension_of_integral (S.map t : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub κ) = (exists_field_extension_of_integral S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 (by rw [CompleteStrictRank.tensor_hom_ext_1, OrderIso.map_sup, map_matrix_up, lift_extension_eq_rank_lift, pow_le_next_growth])

theorem comap_inf_eq (t : Matrix κ ι ℚ) (S : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub κ) :
    exists_field_extension_of_integral (S.exi_108 t : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) = (exists_field_extension_of_integral S).exi_108 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CompleteStrictRank.kronecker_submodule_intersection, OrderIso.map_inf, lift_matrix_map_commutes, lift_extension_eq_rank_lift, pow_le_next_growth])

theorem power_le_extension_bound (T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) : B.pow ι ≤ exists_field_extension_of_integral T :=
  extension_eq_minor_family (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (CompleteStrictRank.power_growth_estimate.2 bot_le)

theorem extension_le_pow (T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) : exists_field_extension_of_integral T ≤ A.pow ι :=
  transfer_top (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (CompleteStrictRank.power_growth_estimate.2 le_top)

theorem relative_dimension_transport (S T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) :
    (M.sq_le_sum_norm_pow_sq A B h hfin).rel S T = M.rel (exists_field_extension_of_integral S) (exists_field_extension_of_integral T) := by
  rw [CompleteStrictRank.quotient_relation_eq_lift_relation, ← lift_extension_eq_rank_lift S, ← lift_extension_eq_rank_lift T, relative_measure_up]

theorem extension_annulus_roundtrip {S : M.toint_102.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) :
    exists_field_extension_of_integral (relative_differential_annulus_bound h hfin ι S) = S := by
  refine (up ι).symm_apply_eq.2 ?_
  change CompleteStrictRank.lift (CompleteStrictRank.exists_residue_specialization h hfin (up ι S)) = _
  rw [CompleteStrictRank.specialization_lift_eq, ← pow_le_next_growth, ← pow_le_next_growth, inf_eq_left.2 ((up ι).monotone h₂),
    sup_eq_left.2 ((up ι).monotone h₁)]

theorem restrict_extension_eq_self (T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι) : relative_differential_annulus_bound h hfin ι (exists_field_extension_of_integral T) = T :=
  submodule_extension_injective (extension_annulus_roundtrip (power_le_extension_bound T) (extension_le_pow T))

theorem relative_lift_eq {S : M.toint_102.Sub ι} {T : (M.sq_le_sum_norm_pow_sq A B h hfin).Sub ι} (e : exists_field_extension_of_integral T = S) :
    relative_differential_annulus_bound h hfin ι S = T :=
  e ▸ restrict_extension_eq_self T

end Ari_102.FiniteConfigurations.ContinuousMatrixOperators
