module

public import P.TransferInvariantValuationPredicate_M24813
public import P.CoordinateSubmoduleRelativeMeasure_M29268
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrices_1
universe u
open int_102 int_102.Sub Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section h_arg_1136
variable {b a : M.Sub Unit} {h : b ≤ a}

def exists_field_extension_of_integral (T : (M.interval_rank_measure b a h).Sub ι) : M.Sub ι := (up ι).symm (CompleteStrictRank.lift T)

theorem lift_extension_eq_rank_lift (T : (M.interval_rank_measure b a h).Sub ι) : up ι (exists_field_extension_of_integral T) = CompleteStrictRank.lift T :=
  (up ι).apply_symm_apply _

theorem valuation_algebra_map_le_one_of_mem {S T : (M.interval_rank_measure b a h).Sub ι} : exists_field_extension_of_integral S ≤ exists_field_extension_of_integral T ↔ S ≤ T :=
  (up ι).symm.le_iff_le.trans CompleteStrictRank.power_growth_estimate

theorem submodule_extension_injective : Function.Injective (exists_field_extension_of_integral : (M.interval_rank_measure b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (valuation_algebra_map_le_one_of_mem.1 e.le) (valuation_algebra_map_le_one_of_mem.1 e.ge)

theorem lift_quotient_eq_inf_sup (S : M.Sub ι) : exists_field_extension_of_integral (interval_subspace_map h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show (up ι).symm (product_index_submodule (induced_submodule_of_product h (up ι S))) = _
  rw [product_index_induced_up, OrderIso.symm_apply_apply]

theorem map_inf_of_injective (S T : (M.interval_rank_measure b a h).Sub ι) : exists_field_extension_of_integral (S ⊓ T) = exists_field_extension_of_integral S ⊓ exists_field_extension_of_integral T := by
  show (up ι).symm (CompleteStrictRank.lift (S ⊓ T)) = _
  exact (congrArg _ (CompleteStrictRank.sum_infinite_places_comap S T)).trans (OrderIso.map_inf _ _ _)

theorem transfer_sup_1 (S T : (M.interval_rank_measure b a h).Sub ι) : exists_field_extension_of_integral (S ⊔ T) = exists_field_extension_of_integral S ⊔ exists_field_extension_of_integral T := by
  show (up ι).symm (CompleteStrictRank.lift (S ⊔ T)) = _
  exact (congrArg _ (CompleteStrictRank.lift_sup_1 S T)).trans (OrderIso.map_sup _ _ _)

theorem map_submodule_eq_sup_of_surjective (t : Matrix κ ι R) (S : (M.interval_rank_measure b a h).Sub ι) :
    exists_field_extension_of_integral (S.map t : (M.interval_rank_measure b a h).Sub κ) = (exists_field_extension_of_integral S).map t ⊔ b.pow κ := by
  rw [exists_field_extension_of_integral, OrderIso.symm_apply_eq, OrderIso.map_sup, map_matrix_up, lift_extension_eq_rank_lift, pow_le_next_growth]
  exact CompleteStrictRank.tensor_hom_ext_1 t S

theorem integral_iff_prime_contraction_eq {T : (M.interval_rank_measure b a h).Sub ι} {x} :
    x ∈ (exists_field_extension_of_integral T).1 ↔ (fun p => x p.1) ∈ (CompleteStrictRank.lift T).1 :=
  mem_reindex_symm_iff

theorem power_le_extension_bound (T : (M.interval_rank_measure b a h).Sub ι) : b.pow ι ≤ exists_field_extension_of_integral T := by
  rw [exists_field_extension_of_integral, OrderIso.le_symm_apply, pow_le_next_growth]; exact rank_minor_le_product_submodule T

theorem extension_le_pow (T : (M.interval_rank_measure b a h).Sub ι) : exists_field_extension_of_integral T ≤ a.pow ι := by
  rw [exists_field_extension_of_integral, OrderIso.symm_apply_le, pow_le_next_growth]; exact product_submodule_le_complement T

theorem interval_subspace_inverse {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    exists_field_extension_of_integral (interval_subspace_map h ι S) = S := by
  rw [lift_quotient_eq_inf_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]

theorem interval_subspace_map_lift (T : (M.interval_rank_measure b a h).Sub ι) : interval_subspace_map h ι (exists_field_extension_of_integral T) = T :=
  submodule_extension_injective (interval_subspace_inverse (power_le_extension_bound T) (extension_le_pow T))

theorem interval_subspace_retraction (c : Set.Icc b a) : exists_field_extension_of_integral (interval_subspace_map h Unit c.1) = c.1 :=
  interval_subspace_inverse ((pow_unit_1 b).le.trans c.2.1) (c.2.2.trans (pow_unit_1 a).ge)

theorem interval_subspace_map_le_iff {c d : Set.Icc b a} : interval_subspace_map h Unit c.1 ≤ interval_subspace_map h Unit d.1 ↔ c ≤ d := by
  rw [← valuation_algebra_map_le_one_of_mem, interval_subspace_retraction, interval_subspace_retraction]; rfl

def interval_subobject_order_iso (h : b ≤ a) : Set.Icc b a ≃o (M.interval_rank_measure b a h).Sub Unit where
  toFun c := interval_subspace_map h Unit c.1
  invFun T := ⟨exists_field_extension_of_integral T, (pow_unit_1 b).ge.trans (power_le_extension_bound T),
    (extension_le_pow T).trans (pow_unit_1 a).le⟩
  left_inv c := Subtype.ext (interval_subspace_retraction c)
  right_inv := interval_subspace_map_lift
  map_rel_iff' := interval_subspace_map_le_iff

theorem val_interval_embedding [Fact (b ≤ a)] (c : Set.Icc b a) : val (interval_subobject_order_iso h c) = val c := by
  show val (interval_subspace_map h Unit c.1) = _
  rw [val_eq_ratio_multiplier, measure_inf_pow_difference, pow_unit_1, pow_unit_1, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1,
    CompleteValuedLattice.interval_value_formula, val_eq_ratio_multiplier, val_eq_ratio_multiplier]

theorem interval_embedding_valuation_model [Fact (b ≤ a)] (S : M.Sub Unit) :
    interval_subobject_order_iso h (Mri_100.valuation_model_of_spanning_family b a S) = interval_subspace_map h Unit S := by
  apply submodule_extension_injective
  show exists_field_extension_of_integral (interval_subspace_map h Unit (S ⊓ a ⊔ b)) = _
  rw [lift_quotient_eq_inf_sup, lift_quotient_eq_inf_sup, pow_unit_1, pow_unit_1, 
    inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem induced_map_eq_ultraproduct_map [Fact (b ≤ a)] (x : M.F) : interval_rank_projection h x =
    Mri_100.ultraproduct_order_hom_transfer ⟨interval_subobject_order_iso h, (interval_subobject_order_iso h).monotone⟩ val_interval_embedding (interval_subobject_order_iso h).map_top (Mri_100.exists_residue_specialization b a x) :=
  Mri_100.filtration_ext_of_dense dense_univ fun c _ => by
    simp only [interval_rank_projection, Mri_100.exists_residue_specialization, Mri_100.map_filtration_step, Mri_100.map_filtration_step_1]
    exact (interval_embedding_valuation_model _).symm
end h_arg_1136

end Ari_102.FiniteMatrices_1
