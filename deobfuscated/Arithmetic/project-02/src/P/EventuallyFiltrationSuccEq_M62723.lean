module

public import P.LocalSqErrorCutoffEstimate_M96896

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MeasuredSubspaces_1
open int_102 int_102.Sub Fin_101 MetricCone
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.DescendingFiltration)

def eventually_filtration_succ_eq (Y : Fin C.n → M.Sub ι) : C.transfer_invariant_valuation_predicate.Sub ι := CompleteStrictRank.exists_residue_specialization C.weighted_product_cast_succ (rel_ne_top_of_generic_fiberwise _ _) (eval_sum_elim_eq_algebra_map_mul Y)

theorem lift_filtration_eq {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (eventually_filtration_succ_eq C Y) = eval_sum_elim_eq_algebra_map_mul Y :=
  (CompleteStrictRank.specialization_lift_eq _).trans (by
    rw [minor_power_identity, minor_power_identity, inf_eq_left.2 (block_det_bound_mono ha), sup_eq_left.2 (block_det_bound_mono hb)])

theorem lift_sup_tail (t : Matrix κ ι R) (X : C.transfer_invariant_valuation_predicate.Sub ι) : lift C (X.map t) =
    (lift C X).map (exists_pos_of_local_eval_bounds _ t) ⊔ eval_sum_elim_eq_algebra_map_mul fun j : Fin C.n => (C.c j.succ).pow κ :=
  (tensor_hom_ext_1 t X).trans (congrArg _ (minor_power_identity _))

theorem lift_inf_init (t : Matrix κ ι R) (X : C.transfer_invariant_valuation_predicate.Sub κ) : lift C (X.exi_108 t) =
    (lift C X).exi_108 (exists_pos_of_local_eval_bounds _ t) ⊓ eval_sum_elim_eq_algebra_map_mul fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (kronecker_submodule_intersection t X).trans (congrArg _ (minor_power_identity _))

abbrev exists_denominator_dual_derivation_basis (j : Fin C.n) : Fin_101.{u} R := M.interval_rank_measure _ _ (witt_level_representation_bound C j)

def assemble_subfamily (S : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) : C.transfer_invariant_valuation_predicate.Sub ι := eventually_filtration_succ_eq C fun j => exists_field_extension_of_integral (S j)

theorem determinant_family_eq (S : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) : lift C (assemble_subfamily C S) = eval_sum_elim_eq_algebra_map_mul fun j => exists_field_extension_of_integral (S j) :=
  lift_filtration_eq C (fun j => power_le_extension_bound (S j)) fun j => extension_le_pow (S j)

theorem assemble_subfamily_inf (S T : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) : assemble_subfamily C (S ⊓ T) = assemble_subfamily C S ⊓ assemble_subfamily C T :=
  scheme_lift_unique (by simp only [sum_infinite_places_comap, determinant_family_eq, Pi.inf_apply, map_inf_of_injective, family_transform_inf])

theorem assemble_subfamily_sup (S T : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) : assemble_subfamily C (S ⊔ T) = assemble_subfamily C S ⊔ assemble_subfamily C T :=
  scheme_lift_unique (by simp only [lift_sup_1, determinant_family_eq, Pi.sup_apply, transfer_sup_1, block_minor_sup])

theorem assemble_subfamily_top : assemble_subfamily C (⊤ : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) = ⊤ :=
  scheme_lift_unique (by simp only [exists_uniform_witt_bound, determinant_family_eq, Pi.top_apply, transfer_top])

theorem assemble_subfamily_bot : assemble_subfamily C (⊥ : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) = ⊥ :=
  scheme_lift_unique (by simp only [lift_bot_1, determinant_family_eq, Pi.bot_apply, extension_eq_minor_family])

theorem assemble_subfamily_map (t : Matrix κ ι R) (S : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) :
    assemble_subfamily C (fun j => (S j).map t) = (assemble_subfamily C S).map t :=
  scheme_lift_unique (by simp only [lift_sup_tail, determinant_family_eq, map_submodule_eq_sup_of_surjective, block_minor_sup, map_block_minor_matrix])

theorem assemble_subfamily_matrix_map (t : Matrix κ ι R) (S : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub κ) :
    assemble_subfamily C (fun j => (S j).exi_108 t) = (assemble_subfamily C S).exi_108 t :=
  scheme_lift_unique (by simp only [lift_inf_init, determinant_family_eq, comap_inf_eq, family_transform_inf, assemble_subfamily_product_map])

theorem measure_assemble_subfamily_eq_sum (S : ∀ j, (exists_denominator_dual_derivation_basis C j).Sub ι) : eta_100 (assemble_subfamily C S) = ∑ j, eta_100 (S j) := by
  simp only [lift_measure_difference_eq C (determinant_family_eq C S), ratio_multiplier_sub_bound]

theorem assemble_level_maps_eq_filtration_map (S : M.Sub ι) : assemble_subfamily C (fun j => interval_subspace_map (witt_level_representation_bound C j) ι S) = C.filtration_subspace_map ι S :=
  scheme_lift_unique (by simp only [determinant_family_eq, lift_quotient_eq_inf_sup, lift_rank_filtration]; rfl)

theorem lattice_map_preserves_operations {J : Type} {P : J → int_102.{u} R} {N : int_102.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.exi_108 t (S j)) = (ψ κ S).exi_108 t) :
    ∃ φ : (int_102.wei_100 P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (product_subobject_1 S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (weighted_product_component A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (components_of_assembled_submodule S)⟩
  · rw [← sup, ← recover_submodule A, ← recover_submodule B, ← product_subobject_sup]; simp only [components_of_assembled_submodule]
  · dsimp only
    rw [← inf, ← recover_submodule A, ← recover_submodule B, ← product_subobject_inf_1]; simp only [components_of_assembled_submodule]
  · dsimp only
    rw [← product_subobject_top_1, components_of_assembled_submodule, top]
  · dsimp only
    rw [← product_subobject_bot_1, components_of_assembled_submodule, bot]
  · change ψ _ (weighted_product_component (A.map t)) = (ψ _ (weighted_product_component A)).map t
    rw [← map, ← recover_submodule A, ← product_subobject_commutes_with_map]; simp only [components_of_assembled_submodule]
  · change ψ _ (weighted_product_component (A.exi_108 t)) = (ψ _ (weighted_product_component A)).exi_108 t
    rw [← comap, ← recover_submodule A, ← product_subobject_matrix_map]; simp only [components_of_assembled_submodule]

theorem measure_eq_sum_components {J : Type} [Fintype J] {P : J → Fin_101.{u} R} (A : (Fin_101.wei_100 P).Sub ι) :
    eta_100 A = ∑ j, eta_100 (M := P j) (weighted_product_component A j) := by
  have bot : weighted_product_component (N := fun j => (P j).toint_102) (⊥ : (Fin_101.wei_100 P).Sub ι) = ⊥ :=
    (congrArg weighted_product_component product_subobject_bot_1.symm).trans (components_of_assembled_submodule _)
  refine (ENNReal.toReal_sum fun j _ => rel_ne_top_of_generic_fiberwise _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (weighted_product_component A j) B).toReal) (congrFun bot j)

theorem interval_product_eq_filtration : ∃ φ : (Fin_101.wei_100 fun j => M.interval_rank_measure _ _ (witt_level_representation_bound C j)).toint_102.Hom C.transfer_invariant_valuation_predicate.toint_102, is_measure_preserving φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (product_subobject_1 fun j => interval_subspace_map (witt_level_representation_bound C j) ι S) = C.filtration_subspace_map ι S := by
  obtain ⟨φ, hφ⟩ := lattice_map_preserves_operations (P := fun j => (exists_denominator_dual_derivation_basis C j).toint_102) (N := C.transfer_invariant_valuation_predicate.toint_102) (fun ι _ => assemble_subfamily C)
    (fun _ _ => assemble_subfamily_inf C) (fun _ _ => assemble_subfamily_sup C) (fun _ _ => assemble_subfamily_top C) (fun _ _ => assemble_subfamily_bot C)
    (fun _ _ _ _ => assemble_subfamily_map C) fun _ _ _ _ => assemble_subfamily_matrix_map C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (assemble_level_maps_eq_filtration_map C S)⟩
  have e : φ.app ι A = assemble_subfamily C (weighted_product_component A) := (congrArg _ (recover_submodule A).symm).trans (hφ ι _)
  exact (congrArg eta_100 e).trans ((measure_assemble_subfamily_eq_sum C _).trans (measure_eq_sum_components A).symm)
end MeasuredSubspaces_1

end Ari_102
